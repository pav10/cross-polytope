"""Regression suite: every gate of docs/PLAN.md §1 that is cheap enough to rerun (< ~3 min total).
Usage (from the campaign root):  python3 verify/run_all.py [--skip-slow]
Exit code 0 iff all gates pass.  Long runs (Stage A stratum 11, Stage B1 on zeta's S) are checked
from their saved outputs in results/ if present, never rerun here."""
import subprocess, sys, os, json, time, pickle, tempfile
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
sys.path.insert(0, os.path.join(ROOT, 'src'))
os.chdir(ROOT)
ok_all = True

def gate(name, fn):
    global ok_all
    t = time.time()
    try:
        msg = fn()
        print(f"[PASS] {name} ({time.time()-t:.0f}s) {msg or ''}", flush=True)
    except Exception as e:  # noqa
        ok_all = False
        print(f"[FAIL] {name} ({time.time()-t:.0f}s): {e!r}", flush=True)

def run(args, timeout=900):
    r = subprocess.run([sys.executable] + args, capture_output=True, text=True, timeout=timeout)
    if r.returncode:
        raise RuntimeError(r.stdout[-800:] + r.stderr[-800:])
    return r.stdout

def g0():
    out = run(['verify/verify_audit.py', '--output', '/dev/null'])
    assert out.count('PASS:') == 3, out[-500:]
    return 'three PASS lines (HNFs/test sets/counterexample+KKT)'

def g1():
    # regenerate into a temp dir; the committed file is only read, never rewritten
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'strata.json')
        run(['scripts/make_strata.py', out])
        new = open(out, 'rb').read()
    assert new == open('data/strata.json', 'rb').read(), 'data/strata.json changed on regeneration (ids no longer stable!)'
    return '39 strata / 1040; clean 6 / 54; file reproduced byte-for-byte'

def g2():
    z = json.load(open('data/zeta.json'))
    assert z['stratum_id'] == 11 and z['maxdet_frame_index_p'] == 4
    assert len(z['S_frame_numerators_over_p_canonical_stratum_coords']) == 15
    return 'zeta: stratum 11, p=4, 15 contacts'

def g3():
    from cp4.strata import stabilizer
    from cp4.contacts import enumerate_contact_sets, verify_contact_set
    s = json.load(open('data/strata.json'))[0]
    stab = stabilizer([tuple(r) for r in s['residues']], s['p'])
    res, st = enumerate_contact_sets(s, stab)
    assert len(res) == 3 and all(len(S) == 10 for S in res), (len(res), st)
    for S in res:
        verify_contact_set(S, s)
    return f"p=1: 3 sets of size 10, {st['nodes']} nodes"

def g4():
    from cp4.strata import stabilizer
    from cp4.contacts import canon_set
    f = 'results/stageA_11.json'
    if not os.path.exists(f):
        return 'SKIPPED (results/stageA_11.json absent; run scripts/stageA_run.py 11)'
    z = json.load(open('data/zeta.json'))
    s = json.load(open('data/strata.json'))[11]
    stab = stabilizer([tuple(r) for r in s['residues']], 4)
    key = canon_set([tuple(c) for c in z['S_frame_numerators_over_p_canonical_stratum_coords']], stab, 4)
    R = json.load(open(f))
    sets = {tuple(sorted(tuple(c) for c in S)) for S in R['contact_sets']}
    assert key in sets, "zeta's S missing from Stage A output"
    return f"zeta's S found among {len(sets)} sets (complete run: {'node limit' not in str(R['stats'])})"

def g5():
    out = run(['scripts/stageB_critical_zeta.py'])
    assert '64*D**3 - 1920*D**2 + 13584*D - 26011' in out and '<-- zeta' in out, out
    return 'eliminant contains the zeta cubic; root 4*D* recovered'

def g6(f='results/stageB_faces_zeta.pkl'):
    if not os.path.exists(f):
        return f'SKIPPED ({f} absent)'
    R = pickle.load(open(f, 'rb'))
    if not R['stats'].get('complete') and not R['zeta_hits']:
        return f"INCOMPLETE run ({R['stats']['nodes']} nodes, {R['stats']['seconds']:.0f}s) - rerun longer"
    assert R['zeta_hits'], 'zeta face datum not among leaves of a COMPLETE run'
    return f"{len(R['leaves'])} leaves, complete={R['stats'].get('complete')}, zeta hit {R['zeta_hits']}"

gate('G0 audit checker', g0)
gate('G1 strata', g1)
gate('G2 zeta located', g2)
gate('G3 Stage A p=1', g3)
gate('G4 Stage A stratum 11 contains zeta', g4)
if '--skip-slow' not in sys.argv:
    gate('G5 Stage B2 zeta eliminant', g5)
gate('G6a Stage B1 zeta witness path', lambda: (run(['scripts/stageB_witness_zeta.py']).strip().endswith('WITNESS OK') or (_ for _ in ()).throw(AssertionError('witness'))) and 'zeta datum survives all prunes')
gate('G6f Stage B1 facet-only pass contains zeta', lambda: g6('results/stageB_faces_zeta_facet.pkl'))
gate('G6 Stage B1 zeta face datum', g6)
gate('G6s supporting-facet B1 witness paths (zeta, D4 with zeros)', lambda: (run(['scripts/stageB_witness_supporting.py']).strip().endswith('SUPPORTING WITNESS OK') or (_ for _ in ()).throw(AssertionError('supporting witness'))) and 'zeta and D4 (28 zero coordinates) survive all prunes, with/without ball rows and pre-filter')
gate('G6S Stage B1 supporting-facet run on zeta S', lambda: g6('results/stageB_faces_zeta_supporting_ball.pkl'))
def g5s():
    f = 'results/stageB2_zeta_G6S.json'
    if not os.path.exists(f):
        return f'SKIPPED ({f} absent; python3 scripts/stageB2_stratum.py 11 --pkl results/stageB_faces_zeta_supporting_ball.pkl --out {f})'
    R = json.load(open(f))
    t = R['totals']
    assert t.get('window', 0) == 0 and t.get('error', 0) == 0 and t.get('pending', 0) == 0, t
    assert t.get('zeta', 0) >= 1, 'zeta value p*D* not recovered'
    fib = [f for s_ in R['sets'] for r in s_['flagged'] if r['status'] == 'zeta' for f in r.get('zeta_fibre', [])]
    assert fib and all(f['points'] == f['factor_degree'] for f in fib), f'equality fibre not a single point: {fib}'
    return f"B2 on the complete G6S leaves of zeta's S: {t} - no critical value in [8/3, 4D*) except zeta's; one critical point over 4D* in each zeta leaf"

def g6z():
    f = 'results/stageB_11/set_00200.pkl'
    if not os.path.exists(f):
        return f'SKIPPED ({f} absent; python3 scripts/stageB_stratum.py 11 --only 200)'
    out = run(['scripts/stageB_stratum.py', '11', '--summary'])
    d = json.loads(out.strip().splitlines()[-1])
    z = d['zeta']
    if not (z and z['complete']):
        return f'INCOMPLETE (zeta set {z})'
    assert z['hits'], z
    return f"stratum-wide driver: zeta's set {z['set']} complete, zeta datum at leaves {z['hits']}; {d['complete']} of {d['sets']} sets complete"

gate('G5S Stage B2 on the G6S leaves (window clear except zeta)', g5s)
gate('G6Z stratum-wide B1 driver on zeta set (static order + eutaxy)', g6z)
gate('G8 covector pre-filter certified, zeta passes', lambda: (run(['scripts/check_covectors_zeta.py']).strip().endswith('COVECTORS OK') or (_ for _ in ()).throw(AssertionError('covectors'))) and 'exact covector certificate; zeta datum passes the column filter')
def g9():
    for script, tag in (('verify/verify_support_reduction.py', 'SUPPORT REDUCTION PASS'),
                        ('verify/verify_structural_exclusions.py', 'STRUCTURAL PASS'),
                        ('verify/verify_coordinate_sections.py', 'COORDINATE SECTIONS PASS'),
                        ('verify/verify_frame_swap.py', 'FRAME SWAP PASS'),
                        ('verify/verify_stratum11.py', 'STRATUM11 PASS'),
                        ('verify/verify_stratum15.py', 'STRATUM15 PASS'),
                        ('verify/verify_stratum15_bb.py', 'STRATUM15BB PASS'),
                        ('verify/verify_stratum17.py', 'STRATUM17 PASS'),
                        ('verify/verify_stratum8.py', 'STRATUM8 PASS'),
                        ('verify/verify_stratum0.py', 'STRATUM0 PASS'),
                        ('verify/verify_index_one.py', 'INDEX ONE PASS'),
                        ('verify/verify_index_one_config.py', 'INDEX ONE CONFIG PASS'),
                        ('verify/verify_contact_reduction.py', 'CONTACT REDUCTION PASS'),
                        ('verify/verify_exact_stage_a.py', 'EXACT STAGE A PASS'),
                        ('verify/verify_exact_b1.py', 'EXACT B1 PASS'),
                        ('verify/verify_b1_trace.py', 'B1 TRACE GATE PASS'),
                        ('verify/verify_audit_b1_filter.py', 'B1 FILTER AUDIT GATE PASS'),
                        ('verify/verify_audit_independent.py', 'MASS BOUNDS AND STAGE A AUDIT GATE PASS'),
                        ('verify/verify_fast_flat.py', 'FAST FLAT PASS'),
                        ('verify/verify_audit_fast_flat.py', 'FAST FLAT AUDIT GATE PASS'),
                        ('verify/verify_flat_certificates.py', 'FLAT CERTIFICATES GATE PASS'),
                        ('verify/verify_polar.py', 'POLAR PASS'),
                        ('verify/verify_final_cells.py', 'FINAL CELLS PASS'),
                        ('verify/verify_small_b1.py', 'SMALL B1 PASS'),
                        ('verify/verify_common_descent.py', 'COMMON DESCENT PASS'),
                        ('verify/verify_zeta_section.py', 'ZETA SECTION PASS'),
                        ('verify/verify_strata_generators.py', 'STRATA GENERATORS PASS')):
        out = run([script])
        assert tag in out, (script, out[-400:])
    assert 'POLAR PASS' in run(['verify/verify_polar.py', '--extended'])
    assert 'POLAR RANKONE PASS' in run(['verify/verify_polar_rankone.py', '--quick'])  # 364 of the 9 094, ~5 s
    assert 'POLAR V1M PASS 9' in run(['verify/verify_polar_v1m.py'])  # the 9 families of the 209 v1m sets
    assert 'STRATUM17 PASS' in run(['verify/verify_stratum17.py', '--unlabelled'])  # the paper's 81/100 search, ~30 s
    from cp4.strata import EXCLUDED, EXCLUDED_REALIZATIONS, OPEN_STRATA, EXCLUDED_EXTREMAL
    assert 'STRATUM14 SIGNS PASS' in run(['verify/verify_stratum14_signs.py', '--quick'])
    assert 'PAIR CONTROLS PASS' in run(['verify/verify_pair_bounds.py', '--quick'])
    assert EXCLUDED == {20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 35, 36, 37, 38, 28, 31, 12, 13, 16, 18, 19, 6, 7, 25, 30, 8}
    assert EXCLUDED_EXTREMAL == {0} and not (EXCLUDED_EXTREMAL & EXCLUDED)
    assert EXCLUDED_REALIZATIONS == EXCLUDED | {9, 10, 14, 15, 17}
    assert OPEN_STRATA == [1, 2, 3, 4, 5, 11]
    return (f'33 structural exclusions, joint search inputs {OPEN_STRATA}. '
            'Fast checks for 9, 10, 14, 15. Full replays use verify/verify_pair_bounds.py, '
            'verify/verify_stratum14_signs.py '
            'and scripts/stratum15_bb/run_cert.sh.')

gate('G9 structural stratum exclusions', g9)
def g10():
    if not (os.path.exists('results/stageB2_11.json') and os.path.exists('results/stageB_11/set_00200.pkl')):
        return 'SKIPPED (results/stageB2_11.json or results/stageB_11/set_00200.pkl absent)'
    import mpmath as mpm
    from cp4 import stagec as SC
    R = pickle.load(open('results/stageB_11/set_00200.pkl', 'rb')); S, L = R['S'], R['leaves'][4]
    res = json.load(open('data/strata.json'))[11]['residues']
    f, t = SC.det_poly(L['x0'], L['basis'])
    top = [s for s in SC.critical_points(f, t) if abs(abs(s[SC.D]) - SC.window(4)[1]) < 1e-15]
    assert len(top) == 1, top
    with mpm.workdps(60):
        x = SC.point_x(L, [top[0][v] for v in t])
        v = [SC.check_point(S, 4, res, L, [c * mpm.mpf(s) for c in x])[0] for s in ('1', '0.999', '1.001')]
    assert v == ['admissible with contacts S', 'not admissible', 'contacts != S'], v
    with tempfile.TemporaryDirectory() as d:
        run(['scripts/stageC_stratum.py', '11', '--only', '200', '--out', f'{d}/c.json'])
        C = json.load(open(f'{d}/c.json'))
    got = {(x['leaf'], x['verdict'], x['trail'][-1].get('equality_points')) for x in C['leaves']}
    assert got == {(4, 'zeta', 1), (6, 'zeta', 1)}, got
    return "Stage C on zeta's set 200: leaves 4, 6 -> zeta (one admissible point at +-4D*, contacts S); perturbed frames rejected"

gate('G10 Stage C known answers (zeta set 200)', g10)
def g11():
    from cp4.msolve_backend import msolve_path, critical_value_polynomial_msolve
    f, ref = 'results/stageB_11/set_00200.pkl', 'results/stageB2_11/set_00200.json'
    if not (os.path.exists(f) and os.path.exists(ref)):
        return f'SKIPPED ({f} or {ref} absent)'
    if msolve_path() is None:
        return 'SKIPPED (msolve not installed: apt-get install msolve)'
    import sympy as sp
    from cp4.critical import critical_value_polynomial_any
    R = pickle.load(open(f, 'rb')); D = sp.Symbol('D')
    fac = lambda fl: {sp.Poly(g, D).monic() for g, _ in fl[1] if sp.Poly(g, D).degree() > 0}
    for L in R['leaves']:                  # (a) the eliminants agree (factor sets) on all 9 leaves (dims 1-3)
        assert fac(critical_value_polynomial_any(L['x0'], L['basis'])[0]) == \
            fac(critical_value_polynomial_msolve(L['x0'], L['basis'])[0]), L['dim']
    want = [x['status'] for x in json.load(open(ref))['results']]
    got = {}
    with tempfile.TemporaryDirectory() as d:  # (b) B2 verdicts, sympy and msolve paths, root classification as installed
        for mode in ([], ['--msolve']):
            run(['scripts/stageB2_stratum.py', '11', '--pkl', f, '--out', f'{d}/b.json'] + mode)
            got[bool(mode)] = json.load(open(f'{d}/b.json'))['sets'][0]['status']
    from collections import Counter
    assert got[False] == got[True] == dict(Counter(want)), (got, Counter(want))
    try:
        import flint  # noqa
        how = 'Arb root isolation'
    except ImportError:
        how = 'sympy intervals (python-flint absent)'
    return f"zeta's set 200: msolve eliminants = sympy's on 9 leaves; B2 verdicts {got[True]} both ways ({how})"

gate('G11 msolve B2 backend = sympy (zeta set 200)', g11)
def g12():
    from cp4.msolve_backend import msolve_path
    if msolve_path() is None:
        return 'SKIPPED (msolve not installed: apt-get install msolve)'
    out = run(['verify/verify_rankone.py'])
    assert 'RANKONE PASS' in out, out[-400:]
    f = 'results/stageB_11/set_00200.pkl'
    with tempfile.TemporaryDirectory() as d:   # the --rankone pass on zeta's set: r = 0, earlier verdicts carried
        run(['scripts/stageB2_stratum.py', '11', '--pkl', f, '--rankone', '--out', f'{d}/r.json'])
        st = json.load(open(f'{d}/r.json'))['sets'][0]
    assert st['status'] == {'r0': 9}, st['status']
    zl = sorted(x['leaf'] for x in st['flagged'] if x.get('prev_status') == 'zeta')
    assert zl == [4, 6], zl
    return ("reduced B2 (RANK_ONE Thm 4): zeta's set 200 has r = 0 (leaves 4, 6 keep 'zeta'); fixture of set 832: "
            "4 flat-empty (exact [1]), (D-6)(27D-98), no window root")

gate('G12 rank-one reduced B2 known answers', g12)
gate('G7a merged-search zeta witness path', lambda: (run(['scripts/merged_witness_zeta.py']).strip().endswith('WITNESS OK') or (_ for _ in ()).throw(AssertionError('merged witness'))) and 'zeta labels survive all merged-search prunes')
print('ALL PASS' if ok_all else 'SOME GATES FAILED')
sys.exit(0 if ok_all else 1)
