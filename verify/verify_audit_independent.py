"""Gate for the second implementations of strata 9, 10, 14, 17 (mass bounds) and exact Stage A.

* Rust engine (verify/mass_bounds_rs): all inputs and negative controls of
  verify/audit_mass_bounds.py; stratum 17 (default, 6 cases) with node counts equal to the
  archive; the singleton cases of stratum 14 (2,176, with the affine bound of STRATUM14_SIGNS
  §5) with the archived total; a deliberately unsound build must wrongly close the box around
  the admissible L14 frame at 87/100, which the sound build leaves open.
* Python Stage A (verify/audit_stage_a.py): strata 2 and 3 in full, equal to the stored lists;
  dropping the residue rule must change stratum 3.
Prints MASS BOUNDS AND STAGE A AUDIT GATE PASS (about 1-2 minutes).
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'verify'))
import audit_mass_bounds as M  # noqa: E402
import audit_stage_a as S  # noqa: E402


def main():
    binary = M.build()
    M.controls(binary)
    arch, groups = M.archived()
    with ThreadPoolExecutor(4) as pool:
        jobs = {m: pool.submit(M.run, binary, M.payload17(m, 1, 81)) for m in M.masks17(1)}
        single = [pool.submit(M.run, binary, M.payload14(k, 1)) for k in M.singleton14()]
        for m, f in jobs.items():
            status, nodes = f.result()
            assert status == 'closed' and nodes == arch[('s17', m, 1, 81)], (m, status, nodes)
        results = [f.result() for f in single]
    assert all(s == 'closed' for s, _ in results)
    total = sum(n for _, n in results)
    assert total == groups[('singleton', 2176)], total
    print('stratum 17: 6 cases, node counts as archived; stratum 14 singleton: 2176 cases,',
          total, 'nodes as archived', flush=True)
    M.balanced14()          # 501 representatives with a full coverage check
    for sid in (9, 10):
        M.pair_cases(sid)   # 18 and 26 representatives with a coverage check
    fault = M.build(fault=True)
    masks, bounds = M.control14()
    assert M.run(binary, M.payload14(masks, 2, 87, bounds))[0] == 'unresolved'
    assert M.run(fault, M.payload14(masks, 2, 87, bounds))[0] == 'closed'
    print('unsound build caught: it closes the admissible L14 box at 87/100', flush=True)

    for sid in (2, 3):
        row = S.audit((sid, False))
        assert row['ok'] and row['found'] == {2: 2372, 3: 37}[sid], row
    bad = S.audit((3, True))
    assert not bad['ok'] and bad['extra'] > 0, bad
    print('Stage A: strata 2, 3 equal to the stored lists; the residue-free control differs',
          flush=True)
    print('MASS BOUNDS AND STAGE A AUDIT GATE PASS')


if __name__ == '__main__':
    main()
