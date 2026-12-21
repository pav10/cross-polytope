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
from cp4.contact_reduction import reduce_sets
from cp4.exact_b1 import filter_masks, leaf
from cp4.faces import _frame_order

STRATA = json.loads((ROOT / 'data/strata.json').read_text())
OPEN = (1, 2, 3, 4, 5, 11)


def inputs(ids):
    for sid in ids:
        st = STRATA[sid]
        sets = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())['contact_sets']
        kept, _ = reduce_sets(st, sets, global_search=True)
        for k in kept:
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


def build(binary, audit=False):
    flags = ['-fsanitize=undefined', '-fno-sanitize-recover=all', '-DB1_AUDIT'] if audit else []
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
    args = parser.parse_args()
    if args.only is not None and not args.sid:
        parser.error('--only needs --sid')
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    tasks = [(sid, k, S) for sid, k, S in inputs([args.sid] if args.sid else OPEN)
             if args.only is None or k == args.only]
    if not tasks:
        parser.error('no retained sets requested')
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_b1'
        build(binary)
        jobs = [(binary, args.timeout, *task) for task in tasks]
        count = 0
        with (args.out or Path(os.devnull)).open('w') as f, ProcessPoolExecutor(args.jobs) as pool:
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
