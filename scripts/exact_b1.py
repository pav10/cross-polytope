"""Replay exact B1 on the reduced Stage-A lists. See docs/EXACT_B1.md."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path
import pickle
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.contact_reduction import PAPER_SKIP, reduce_sets
from cp4.exact_b1 import filter_masks, leaf
from cp4.faces import _frame_order

STRATA = json.loads((ROOT / 'data/strata.json').read_text())
OPEN = (1, 2, 3, 4, 5, 11)


def inputs(ids, skip=frozenset(), exclude=()):
    for sid in ids:
        st = STRATA[sid]
        sets = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())['contact_sets']
        kept, _ = reduce_sets(st, sets, global_search=True, skip=skip)
        for k in kept:
            if (sid, k) in exclude:
                continue
            yield sid, k, list(map(tuple, sets[k]))


def payload(S, p):
    lines = [f'{len(S)} {p}']
    lines.extend(' '.join(map(str, S[i])) for i in _frame_order(S, p))
    return '\n'.join(lines) + '\n'


def parse_output(S, stdout, stderr):
    label, *values = stderr.strip().splitlines()[-1].split()
    if label != 'done' or len(values) != 7:
        raise ValueError('incomplete exact search')
    stats = dict(zip(('raw', 'limited', 'nodes', 'masks', 'pivots', 'calls'),
                     map(int, values[:-1])))
    stats['search_cpu'] = float(values[-1])
    rows = [tuple(map(int, row.split())) for row in stdout.splitlines()]
    if (len(rows) != stats['masks'] or len(set(rows)) != len(rows)
            or any(len(m) != len(S) or min(m) < 0 or max(m) > 15 for m in rows)):
        raise ValueError('invalid mask stream')
    return rows, stats


def execute(binary, S, p, timeout):
    r = subprocess.run([binary], input=payload(S, p), check=True, text=True,
                       capture_output=True, timeout=timeout)
    return parse_output(S, r.stdout, r.stderr)


def build(binary, audit=False, fault=0):
    flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all', '-DB1_AUDIT'] if audit else []
    if fault:  # deliberately unsound builds, only for the negative controls
        flags.append(f'-DB1_FAULT={fault}')
    subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', *flags,
                    ROOT / 'verify/exact_b1.cpp', '-o', binary], check=True)


def record(sid, k, S, stats, kept):
    return dict(sid=sid, index=k, S=S, **stats, kept=kept)


def run_one(job):
    binary, timeout, sid, k, S = job
    st = STRATA[sid]
    masks, stats = execute(binary, S, st['p'], timeout)
    start = time.process_time()
    kept, checks = filter_masks(S, st, masks)
    stats.update(checks, filter_cpu=time.process_time() - start)
    return record(sid, k, S, stats, kept)


def trace_check(binary, S, p, timeout):
    """Run the C++ search with B1_TRACE on a FIFO and replay it independently.

    Returns the C++ masks, its statistics and the checker's line counts. Raises
    unless the checker accepts every certificate and derives the same masks.
    """
    sys.path.insert(0, str(ROOT / 'verify'))
    from check_b1_trace import check
    text = payload(S, p)
    rows = [list(map(int, l.split())) for l in text.splitlines()[1:]]
    with tempfile.TemporaryDirectory() as d:
        fifo, out, err = Path(d) / 'trace', Path(d) / 'out', Path(d) / 'err'
        os.mkfifo(fifo)
        with out.open('w') as fo, err.open('w') as fe:
            proc = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=fo, stderr=fe,
                                    text=True, env=dict(os.environ, B1_TRACE=str(fifo)))
            proc.stdin.write(text)
            proc.stdin.close()
            try:
                with fifo.open() as trace:
                    start = time.process_time()
                    leaves, count = check(rows, p, trace)
                    check_cpu = time.process_time() - start
                proc.wait(timeout=timeout)
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        if proc.returncode:
            raise RuntimeError(f'exact_b1 exited with {proc.returncode}')
        masks, stats = parse_output(S, out.read_text(), err.read_text())
    if leaves != masks:
        raise ValueError('checker and search disagree on the retained masks')
    if sum(count[k] for k in ('F', 'I1', 'I2')) != stats['calls']:
        raise ValueError('trace does not account for every LP call')
    return masks, stats, dict(count, check_cpu=check_cpu)


def run_trace(job):
    binary, timeout, sid, k, S, archive = job
    st = STRATA[sid]
    masks, stats, count = trace_check(binary, S, st['p'], timeout)
    kept, _ = filter_masks(S, st, masks)
    old = archive.get((sid, k))
    same = (old is not None and old['masks'] == stats['masks'] and old['nodes'] == stats['nodes']
            and old['kept'] == [list(m) for m in kept])
    return dict(sid=sid, index=k, masks=stats['masks'], nodes=stats['nodes'],
                calls=stats['calls'], kept=len(kept), archive_match=same, **count)


def export(row, folder):
    """Export a replayed set to its own B2 directory, preserving old checkpoints."""
    sid, k = row['sid'], row['index']
    S = list(map(tuple, row['S']))
    p = STRATA[sid]['p']
    leaves = [leaf(S, p, m) for m in row['kept']]
    data = dict(S=S, p=p, set=k, leaves=leaves,
                stats={'complete': True, 'leaves': len(leaves), 'nodes': row['nodes']})
    path = folder / str(sid) / f'set_{k:05d}.pkl'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.with_suffix('.tmp').write_bytes(pickle.dumps(data))
    path.with_suffix('.tmp').replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sid', type=int, choices=OPEN)
    parser.add_argument('--only', type=int, help='one retained ID within --sid')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--timeout', type=int, default=600, help='seconds per C++ search')
    parser.add_argument('--out', type=Path, help='write JSON lines, one completed set per line')
    parser.add_argument('--export', type=Path, help='write B2 pickles in fresh SID subdirectories')
    parser.add_argument('--trace-check', action='store_true',
                        help='check every pruned cell by its Farkas certificate '
                             '(verify/check_b1_trace.py) and compare with results/exact_b1.jsonl')
    parser.add_argument('--paper-skip', action='store_true',
                        help='reduce without R1, R4, R8 (cp4.contact_reduction.PAPER_SKIP, paper v1m)')
    parser.add_argument('--new-only', action='store_true',
                        help='with --paper-skip: only the sets not in results/exact_b1.jsonl')
    parser.add_argument('--resume', action='store_true', help='skip the sets already in --out and append to it')
    parser.add_argument('--archive', type=Path, default=ROOT / 'results/exact_b1.jsonl',
                        help='records that --trace-check compares with')
    args = parser.parse_args()
    if args.new_only and not args.paper_skip:
        parser.error('--new-only needs --paper-skip')
    old = set()
    if args.new_only:
        for line in (ROOT / 'results/exact_b1.jsonl').read_text().splitlines():
            r = json.loads(line)
            old.add((r['sid'], r['index']))
    if args.resume:
        if not args.out or not args.out.exists():
            parser.error('--resume needs an existing --out file')
        for line in args.out.read_text().splitlines():
            r = json.loads(line)
            old.add((r['sid'], r['index']))
    if args.only is not None and not args.sid:
        parser.error('--only needs --sid')
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    tasks = [(sid, k, S) for sid, k, S in inputs([args.sid] if args.sid else OPEN,
                                                 PAPER_SKIP if args.paper_skip else frozenset(), old)
             if args.only is None or k == args.only]
    if not tasks:
        parser.error('no retained sets requested')
    if args.trace_check:
        archive = {}
        for line in args.archive.read_text().splitlines():
            r = json.loads(line)
            archive[r['sid'], r['index']] = r
        with tempfile.TemporaryDirectory() as d:
            binary = Path(d) / 'exact_b1'
            build(binary)
            jobs = [(binary, args.timeout, *task, archive) for task in tasks]
            total, bad = {}, 0
            with (args.out or Path(os.devnull)).open('a' if args.resume else 'w') as f, \
                    ProcessPoolExecutor(args.jobs) as pool:
                for i, row in enumerate(pool.map(run_trace, jobs), 1):
                    print(json.dumps(row, separators=(',', ':')), file=f, flush=True)
                    bad += not row['archive_match']
                    for key in ('I1', 'I2', 'P', 'masks', 'kept'):
                        total[key] = total.get(key, 0) + row[key]
                    print(f"{i}/{len(tasks)} stratum {row['sid']} set {row['index']} "
                          f"certificates {row['I1'] + row['I2']} masks {row['masks']} "
                          f"kept {row['kept']} archive {'ok' if row['archive_match'] else 'DIFFERS'} "
                          f"check {row['check_cpu']:.0f}s", flush=True)
        if bad:
            sys.exit(f'B1 TRACE CHECK FAILED: {bad} sets differ from the archive')
        print(f'B1 TRACE CHECK PASS {len(tasks)} sets, {total["I1"] + total["I2"]} certificates, '
              f'{total["P"]} pair-sum tests, {total["masks"]} masks, {total["kept"]} families')
        return
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        jobs = [(binary, args.timeout, *task) for task in tasks]
        count = 0
        with (args.out or Path(os.devnull)).open('a' if args.resume else 'w') as f, ProcessPoolExecutor(args.jobs) as pool:
            for i, row in enumerate(pool.map(run_one, jobs), 1):
                if args.export:
                    export(row, args.export)
                print(json.dumps(row, separators=(',', ':')), file=f, flush=True)
                count += len(row['kept'])
                print(f"{i}/{len(tasks)} stratum {row['sid']} set {row['index']} "
                      f"{row['masks']} masks, {len(row['kept'])} retained", flush=True)
        print(f'EXACT B1 COMPLETE {len(tasks)} sets, {count} families')


if __name__ == '__main__':
    main()
