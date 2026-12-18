#!/usr/bin/env python3
"""Stage C over the leaves that B2 flags ('window' or 'zeta') in results/stageB2_<sid>.json.  [Num]

For each flagged leaf (B1 pickle in --pkl-dir), in this order, until one step decides it:
  1. 'zeta' leaves: all real critical points with |det| in [2p/3, p D*], each checked (cell, admissibility,
     contact set); verdict 'zeta' if exactly the points at p D* are admissible with contacts S.
  2. cover (cp4.stagec.cover) with the gradient and window interval tests, budget --budget;
  3. zero-dimensional ideal: the critical points in the window, each checked;
  4. positive-dimensional ideal: for each rational flagged value v and sign, the fibre V(grad f, f - v):
     its points (zero-dimensional) or a cover restricted to the fibre's generators;
  5. cover again with --big-budget.
--b2 may also be the reduced-B2 file results/stageB2r_<sid>.json (--rankone pass, docs/RANK_ONE.md): its 'r0' rows
are decided with their earlier B2 verdict (prev_status/prev_values); its window/zeta rows carry roots of the reduced
eliminant, which are critical values of det on the full family, so the same steps apply.
Leaves B2 left 'deferred' (its elimination exceeded the memory/time cap) can be decided with --status deferred:
steps 2 and 5 only; the cover does not need B2's eliminant (gradient and window tests are interval evaluations).
Each step runs in a child process with --step-seconds and an address-space cap --mem-gb.  Verdicts per leaf:
  closed      no admissible lattice with contacts S at a window critical point (which step, with data);
  zeta        the equality case (set 200 for stratum 11);
  SURVIVES    a checked point is admissible with contacts S and |det| in the window (alarm: a counterexample);
  open        undecided (manual).
Usage: stageC_stratum.py SID [--b2 F] [--pkl-dir DIR] [--out F] [--only SET[/LEAF]] [--jobs N] [--resume]
       [--status window,zeta|deferred] [--mem-gb G] [--task I --ntasks N] [--merge DIR]
Job array (scripts/slurm_stageC_stratum.sbatch): --task I --ntasks N takes the leaves j = I (mod N) of the todo list
sorted by (set, leaf); --merge DIR combines DIR/task_*.json (and the existing --out, if any) into --out, keeping a
decided verdict (closed / zeta / SURVIVES) over 'open' for the same leaf.
"""
import sys, os, json, pickle, time, argparse, multiprocessing as mp
from concurrent.futures import ThreadPoolExecutor, as_completed
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..'))
sys.path.insert(0, os.path.join(ROOT, 'src'))
import sympy as sp
import mpmath as mpm
from cp4 import stagec as SC
from cp4.critical import det_poly

ap = argparse.ArgumentParser()
ap.add_argument('sid', type=int)
ap.add_argument('--b2'); ap.add_argument('--pkl-dir'); ap.add_argument('--out')
ap.add_argument('--only'); ap.add_argument('--jobs', type=int, default=3); ap.add_argument('--resume', action='store_true')
ap.add_argument('--budget', type=int, default=20000); ap.add_argument('--big-budget', type=int, default=400000)
ap.add_argument('--mem-gb', type=float, default=4.0)
ap.add_argument('--status', default='window,zeta', help="B2 statuses to decide; 'deferred' leaves get the cover only")
ap.add_argument('--step-seconds', type=float, default=1800); ap.add_argument('--big-seconds', type=float, default=14400)
ap.add_argument('--task', type=int); ap.add_argument('--ntasks', type=int)
ap.add_argument('--merge', help='directory of per-task json files to merge into --out')
ap.add_argument('--skip', help='a Stage C json (e.g. a merge of an earlier round): its decided leaves are left out '
                               'before the task split')
a = ap.parse_args()
B2F = a.b2 or f'{ROOT}/results/stageB2_{a.sid}.json'
PKL = a.pkl_dir or f'{ROOT}/results/stageB_{a.sid}'
OUT = a.out or f'{ROOT}/results/stageC_{a.sid}.json'
ST = json.load(open(f'{ROOT}/data/strata.json'))[a.sid]
P, RES = ST['p'] if 'p' in ST else 4, ST['residues']


def load(k, li):
    R = pickle.load(open(f'{PKL}/set_{k:05d}.pkl', 'rb'))
    return R['S'], R['leaves'][li]


def step_zeta(k, li, row):
    S, L = load(k, li)
    pts = SC.points_in_window(S, P, RES, L, include_top=True)
    hi = SC.window(P)[1]
    top = [q for q in pts if abs(abs(mpm.mpf(q[0])) - hi) < mpm.mpf(10) ** -15]
    low = [q for q in pts if q not in top]
    if any(q[1] == 'admissible with contacts S' for q in low):
        return {'verdict': 'SURVIVES', 'step': 'points', 'points': pts}
    eq = [q for q in top if q[1] == 'admissible with contacts S']
    return {'verdict': 'zeta' if eq else 'closed', 'step': 'points', 'points': pts, 'equality_points': len(eq)}


def step_cover(k, li, row, budget):
    S, L = load(k, li); lf = SC.Leaf(S, P, RES, L)
    box = SC.bbox(lf)
    if box is None:
        return {'verdict': 'closed', 'step': 'cover', 'note': 'family misses the cell'}
    f, t = det_poly(L['x0'], L['basis'])
    grad, fdet = SC.interval_fns(f, t)
    c, o, s_, n = SC.cover(lf, box, grad=grad, fdet=fdet, budget=budget)
    v = 'closed' if not o and not s_ else 'open'
    return {'verdict': v, 'step': f'cover({budget})', 'pieces': n, 'closed_pieces': c, 'open': len(o),
            'unexplored': len(s_), 'open_min_norms': sorted(round(x['min_norm_nonS'], 6) for x in o)[:5]}


def step_points(k, li, row):
    S, L = load(k, li)
    pts = SC.points_in_window(S, P, RES, L, include_top=False)
    if pts is None:
        return {'verdict': 'open', 'step': 'points', 'note': 'positive-dimensional'}
    bad = [q for q in pts if q[1] in ('admissible with contacts S', 'manual')]
    v = 'SURVIVES' if any(q[1] == 'admissible with contacts S' for q in bad) else 'open' if bad else 'closed'
    return {'verdict': v, 'step': 'points', 'points': pts}


def step_fibres(k, li, row):
    S, L = load(k, li)
    f, t = det_poly(L['x0'], L['basis'])
    grad = [sp.diff(f, v) for v in t]
    lf = SC.Leaf(S, P, RES, L); box = SC.bbox(lf)
    if box is None:
        return {'verdict': 'closed', 'step': 'fibres', 'note': 'family misses the cell'}
    lo, hi = SC.window(P); fib = []
    for val in row['values']:
        fac = sp.sympify(val[val.index('(') + 1: val.rindex(')')], locals={'D': SC.D})
        if sp.Poly(fac, SC.D).degree() != 1:
            return {'verdict': 'open', 'step': 'fibres', 'note': f'algebraic value on a positive-dimensional ideal: {val[:40]}'}
        v0 = sp.solve(fac, SC.D)[0]
        for sg in (1, -1):
            if not (lo <= abs(v0) < hi):
                continue
            G = sp.groebner(grad + [f - sg * v0], *t, order='lex')
            if list(G.exprs) == [1]:
                continue
            if G.is_zero_dimensional:
                sols = sp.solve_poly_system(list(G.exprs), *t)
                for s in sols:
                    if not all(x.is_real for x in s):
                        continue
                    with mpm.workdps(60):
                        x = SC.point_x(L, [mpm.mpf(sp.N(x, 70)) for x in s])
                        vd, det_ = SC.check_point(S, P, RES, L, x)
                    fib.append({'det': str(sg * v0), 'point': [str(x) for x in s], 'verdict': vd, 'detail': det_})
            else:
                comp = [sp.lambdify(t, g, modules=[{'mpf': mpm.iv.mpf}, 'mpmath']) for g in G.exprs]
                c, o, s_, n = SC.cover(lf, box, grad=comp, budget=a.budget)
                fib.append({'det': str(sg * v0), 'fibre': [str(g) for g in G.exprs][:4], 'cover_pieces': n,
                            'verdict': 'closed' if not o and not s_ else 'open'})
    bad = [x for x in fib if x['verdict'] in ('admissible with contacts S', 'manual', 'open')]
    v = ('SURVIVES' if any(x['verdict'] == 'admissible with contacts S' for x in bad) else 'open' if bad else 'closed')
    return {'verdict': v, 'step': 'fibres', 'fibres': fib}


def _child(q, fn, args):
    import resource
    cap = int(a.mem_gb * 2 ** 30)
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
    try:
        q.put(fn(*args))
    except Exception as e:  # noqa
        q.put({'verdict': 'open', 'error': repr(e)[:300]})


def isolated(fn, args, secs):
    q = mp.Queue(); pr = mp.Process(target=_child, args=(q, fn, args)); pr.start(); pr.join(secs)
    if pr.is_alive():
        pr.kill(); pr.join()
        return {'verdict': 'open', 'step': fn.__name__, 'note': f'timeout {secs:.0f}s'}
    return q.get()


def decide(item):
    k, row = item; li = row['leaf']; t0 = time.time(); trail = []
    if row['status'] == 'zeta':
        steps = [(step_zeta, (k, li, row), a.step_seconds)]
    else:
        steps = [(step_cover, (k, li, row, a.budget), a.step_seconds)]
        if row['status'] != 'deferred':          # deferred: B2's elimination blew up, so cover only
            steps.append((step_points if row.get('zero_dimensional') else step_fibres, (k, li, row), a.step_seconds))
        steps.append((step_cover, (k, li, row, a.big_budget), a.big_seconds))
    for fn, args, secs in steps:
        print(f"  {k}/{li}: {fn.__name__}{'' if len(args) < 4 else f'({args[3]})'} ...", flush=True)
        r = isolated(fn, args, secs); trail.append(r)
        if r['verdict'] in ('closed', 'zeta', 'SURVIVES'):
            break
    return {'set': k, 'leaf': li, 'dim': row['dim'], 'status': row['status'], 'values': row.get('values', []),
            'verdict': trail[-1]['verdict'], 'trail': trail, 'seconds': round(time.time() - t0)}


RANK = {'SURVIVES': 3, 'zeta': 2, 'closed': 2, 'open': 0}


def merge(d):
    files = sorted(f'{d}/{f}' for f in os.listdir(d) if f.startswith('task_') and f.endswith('.json'))
    if os.path.exists(OUT):
        files.insert(0, OUT)
    res = {}
    for f in files:
        for x in json.load(open(f))['leaves']:
            key = (x['set'], x['leaf']); old = res.get(key)
            if old is None or RANK.get(x['verdict'], 1) > RANK.get(old['verdict'], 1) or \
                    (x['verdict'] == old['verdict'] == 'open' and x['seconds'] > old['seconds']):
                res[key] = x
    return res, len(files)


def todo_list(B2):
    def eff(r):        # --rankone rows: an 'r0' leaf (no rank-one direction) keeps its earlier B2 verdict
        if r['status'] == 'r0':
            return dict(r, status=r.get('prev_status'), values=r.get('prev_values', []))
        return r
    todo = [(s['set'], eff(r)) for s in B2['sets'] for r in s.get('flagged', []) if eff(r)['status'] in a.status.split(',')]
    return sorted(todo, key=lambda it: (it[0], it[1]['leaf']))


if __name__ == '__main__':
    B2 = json.load(open(B2F))
    todo = todo_list(B2)
    if a.merge:
        res, nf = merge(a.merge)
        want = {(k, r['leaf']) for k, r in todo}
        missing = sorted(want - set(res))
        rows = sorted(res.values(), key=lambda x: (x['set'], x['leaf']))
        tot = {}
        for x in rows:
            tot[x['verdict']] = tot.get(x['verdict'], 0) + 1
        json.dump({'stratum': a.sid, 'b2': os.path.relpath(B2F, ROOT), 'totals': tot, 'leaves': rows},
                  open(OUT, 'w'), indent=1, default=str)
        print(f'merged {nf} files -> {OUT}: {len(rows)} leaves, totals {tot}; '
              f'{len(missing)} of {len(want)} {a.status} leaves missing {missing[:20]}', flush=True)
        sys.exit(0)
    if a.skip:
        dec = {(x['set'], x['leaf']) for x in json.load(open(a.skip))['leaves'] if x['verdict'] in ('closed', 'zeta')}
        todo = [it for it in todo if (it[0], it[1]['leaf']) not in dec]
    if a.task is not None:
        todo = todo[a.task::a.ntasks]
    if a.only:
        ks = a.only.split('/')
        todo = [(k, r) for k, r in todo if k == int(ks[0]) and (len(ks) == 1 or r['leaf'] == int(ks[1]))]
    done = {}
    if a.resume and os.path.exists(OUT):
        done = {(x['set'], x['leaf']): x for x in json.load(open(OUT))['leaves'] if x['verdict'] in ('closed', 'zeta')}
    todo = [it for it in todo if (it[0], it[1]['leaf']) not in done]
    print(f'stage C, stratum {a.sid}: {len(todo)} flagged leaves to decide ({len(done)} done)', flush=True)
    res = dict(done)

    def save():
        rows = sorted(res.values(), key=lambda x: (x['set'], x['leaf']))
        tot = {}
        for x in rows:
            tot[x['verdict']] = tot.get(x['verdict'], 0) + 1
        json.dump({'stratum': a.sid, 'b2': os.path.relpath(B2F, ROOT), 'totals': tot, 'leaves': rows},
                  open(OUT, 'w'), indent=1, default=str)
        return tot
    with ThreadPoolExecutor(a.jobs) as pool:
        for fut in as_completed([pool.submit(decide, it) for it in todo]):
            o = fut.result(); res[(o['set'], o['leaf'])] = o; tot = save()
            print(f"{o['set']}/{o['leaf']} dim {o['dim']} {o['status']}: {o['verdict']} via "
                  f"{o['trail'][-1].get('step')} [{o['seconds']}s]  totals {tot}", flush=True)
    print('STAGE C TOTALS', json.dumps(save()), flush=True)
