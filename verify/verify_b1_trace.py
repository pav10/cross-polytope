"""Gate for the certified B1 replay (docs/EXACT_B1.md §3a).

* Strata 1 and 4 (13 sets) and zeta's stratum-11 set 200: every pruned cell of the C++
  search carries a Farkas certificate accepted by verify/check_b1_trace.py, the checker's
  own replay of the §2 branching retains exactly the C++ masks, and the reduced families
  equal results/exact_b1.jsonl.
* Negative controls: two deliberately unsound builds (B1_FAULT=1 breaks the ratio test,
  B1_FAULT=2 adds an illegitimate strict row) empty the cover of a stratum-1 set and are
  rejected; so are a trace with one line dropped and one with a multiplier changed by one.
"""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
sys.path.insert(0, str(ROOT / 'verify'))
from exact_b1 import STRATA, build, inputs, payload, run_trace, trace_check
from check_b1_trace import TraceError, check, read_payload
import json


def rejected(fn):
    try:
        fn()
    except (TraceError, ValueError):
        return True
    return False


def main():
    t0 = time.time()
    archive = {}
    for line in (ROOT / 'results/exact_b1.jsonl').read_text().splitlines():
        r = json.loads(line)
        archive[r['sid'], r['index']] = r
    tasks = [t for t in inputs([1, 4])] + [t for t in inputs([11]) if t[1] == 200]
    assert len(tasks) == 14, len(tasks)
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        binary = d / 'exact_b1'
        build(binary)
        certs = 0
        for sid, k, S in tasks:
            row = run_trace((binary, 600, sid, k, S, archive))
            assert row['archive_match'], (sid, k)
            certs += row['I1'] + row['I2']
        print(f'14 sets: {certs} certificates accepted, masks and families match the archive')

        sid, k, S = tasks[0]
        p = STRATA[sid]['p']
        for fault in (1, 2):
            bad = d / f'fault{fault}'
            build(bad, fault=fault)
            assert rejected(lambda: trace_check(bad, S, p, 600)), fault
        print('unsound builds B1_FAULT=1, 2: rejected')

        text = payload(S, p)
        trace = d / 'trace'
        r = subprocess.run([binary], input=text, text=True, capture_output=True,
                           env=dict(os.environ, B1_TRACE=str(trace)), check=True)
        lines = trace.read_text().splitlines()
        C, p = read_payload(text)
        masks = [tuple(map(int, l.split())) for l in r.stdout.splitlines()]
        assert check(C, p, lines)[0] == masks
        i = next(j for j, l in enumerate(lines) if l.startswith('I1'))
        assert rejected(lambda: check(C, p, lines[:i] + lines[i + 1:]))
        tok = lines[i].split()
        j = next(j for j in range(18, 35) if tok[j] != '0')
        tok[j] = str(int(tok[j]) + 1)
        assert rejected(lambda: check(C, p, lines[:i] + [' '.join(tok)] + lines[i + 1:]))
        print('tampered traces (line dropped, multiplier changed): rejected')
    print(f'B1 TRACE GATE PASS ({time.time() - t0:.0f}s)')


if __name__ == '__main__':
    main()
