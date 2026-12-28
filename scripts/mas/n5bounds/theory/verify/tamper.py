"""Tamper tests of check_blocklp.py (verify track).  Writes modified certificates to a scratch dir and runs the checker.
  t1: T raised above the sharp n=4 value 9/8 (stratum 28) -> must FAIL
  t2: every LP multiplier zeroed -> must FAIL
  t3: a floor inflated -> must FAIL
  t4: ZERO-CONSTRAINT probe: append the row c_B = 0, rhs = 2p, and make every leaf an I leaf on it.  The block part 0
      lifts the zero residue, c = 0 is not a lattice vector, so the 'constraint' 0 >= 2 is invalid.  A PASS here
      exposes a latent checker hole (no shipped certificate contains such a row; checked separately).
  t5: the root list truncated -> must FAIL"""
import json, gzip, sys, subprocess, copy, os
SC = sys.argv[1]
SRC = '/home/user/cross-polytope/scripts/mas/n5bounds/theory/certs/n4lp_28.json.gz'
CHK = '/home/user/cross-polytope/scripts/mas/n5bounds/theory/check_blocklp.py'
base = json.load(gzip.open(SRC, 'rt'))

def run(name, c):
    f = os.path.join(SC, name + '.json.gz')
    json.dump(c, gzip.open(f, 'wt'))
    r = subprocess.run(['python3', CHK, f], capture_output=True, text=True, timeout=600)
    out = (r.stdout + r.stderr).strip().splitlines()
    print(name, '->', 'PASS' if any(l.startswith('CHECK PASS') for l in out) else 'FAIL', '|', out[-1][:150] if out else '')

def leaves(toks):
    """split token string into (structural tokens, leaf positions)."""
    out = []; i = 0
    while i < len(toks):
        t = toks[i]
        if t == 'S':
            out.append(toks[i:i + 4]); i += 4
        elif t == 'P':
            e = toks.index(',', i + 5); out.append(toks[i:e + 1]); i = e + 1
        elif t in 'LED':
            out.append(('LEAF', t)); i += 1
        elif t == 'I':
            e = toks.index(',', i); out.append(('LEAF', toks[i:e + 1])); i = e + 1
        else:
            raise SystemExit('tok ' + t)
    return out

c = copy.deepcopy(base); c['T'] = '6/5'; run('t1_T_raised', c)
c = copy.deepcopy(base); c['lp'] = [[[j, '0'] for j, m in L] for L in c['lp']]; run('t2_zero_mult', c)
c = copy.deepcopy(base); c['floors'] = [str(float(x) + 1) if x else '1' for x in c['floors']]; run('t3_floor', c)
c = copy.deepcopy(base); c['roots'] = c['roots'][1:]; run('t5_roots', c)
c = copy.deepcopy(base)
nb = len(c['cols']); z = len(c['cons']); c['cons'].append([0] * nb + [2 * c['p']])
parts = leaves(c['tokens'])
c['tokens'] = ''.join(('I%d,' % z) if isinstance(x, tuple) else x for x in parts); c['lp'] = []
run('t4_zero_constraint', c)

# t6: one multiplier made negative -> must FAIL;  t7: the first P cut moved outside its box -> must FAIL
c = copy.deepcopy(base); L = c['lp'][0]; L[0] = [L[0][0], '-' + str(L[0][1]).lstrip('-')]; run('t6_neg_mult', c)
c = copy.deepcopy(base); tk = c['tokens']; i = tk.index('P'); e1 = tk.index(',', i + 5)
c['tokens'] = tk[:i + 5] + str(10 ** 12) + tk[e1:]; run('t7_cut_outside', c)
