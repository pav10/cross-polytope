"""Check coverage independently of all floating-point Stage A hull tests."""
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from cp4.strata import OPEN_STRATA, stabilizer


def replay(binary, st):
    sid, p = st['id'], st['p']
    rows = list(map(tuple, st['candidates']))
    residues = set(map(tuple, st['residues']))
    assert len(set(rows)) == len(rows)
    assert set(rows) == {x for x in product(range(-p, p+1), repeat=4)
                         if x > tuple(-a for a in x) and sum(map(abs, x)) >= p
                         and tuple(a % p for a in x) in residues}
    ids = {x: i for i, x in enumerate(rows)}
    perms = set()
    for pm, sg in stabilizer(list(residues), p):
        def image(x):
            v = tuple(x[j]*e for j, e in zip(pm, sg))
            return ids[max(v, tuple(-a for a in v))]
        perms.add(tuple(map(image, rows)))
    stored = json.loads((ROOT / f'results/stageA_{sid}.json').read_text())['contact_sets']
    expected = set()
    for S in stored:
        idx = [ids[tuple(x)] for x in S]
        expected.update(tuple(sorted(g[i] for i in idx)) for g in perms)
    payload = f'{sid} {p} {len(rows)}\n' + ''.join(' '.join(map(str, x))+'\n' for x in rows)
    run = subprocess.run([binary], input=payload, text=True, capture_output=True,
                         check=True, timeout=120)
    actual = {tuple(map(int, line.split())) for line in run.stdout.splitlines()}
    print(sid, run.stderr.strip(), 'expanded', len(actual), 'saved', len(stored),
          'extra', len(actual-expected), 'missing', len(expected-actual), flush=True)
    assert actual == expected


if __name__ == '__main__':
    strata = json.loads((ROOT / 'data/strata.json').read_text())
    assert OPEN_STRATA == [1, 2, 3, 4, 5, 11]
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / 'exact_a'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra',
                        ROOT / 'verify/exact_stage_a.cpp', '-o', binary], check=True)
        for sid in OPEN_STRATA:
            replay(binary, strata[sid])
    print('EXACT STAGE A PASS')
