"""Driver: rule R4 (blockbb) over the n = 5 block strata with p >= 5 not excluded by R1.
Usage: python3 -u run_blocks.py PATTERN TLIM OUT.jsonl     (PATTERN e.g. 1,1,3 ; resumes from OUT)"""
import sys, json, os, time
from fractions import Fraction as F
import blockbb
from n5common import load, T

pat = sorted(int(x) for x in sys.argv[1].split(','))
tlim = float(sys.argv[2]); out = sys.argv[3]
done = set()
if os.path.exists(out):
    done = {json.loads(l)['sid'] for l in open(out)}
R = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'r_blocks.json')))
S = load()
todo = [r['id'] for r in R if r['p'] >= 5 and not r['ex_u'] and r['pattern'] == pat and r['id'] not in done]
print('pattern', pat, 'todo', len(todo), flush=True)
for sid in todo:
    s = S[sid]
    t0 = time.time()
    P, st = blockbb.run(5, s['G'], s['p'], T, K=22, maxbox=10 ** 8, normmax=F(3), log=sys.stdout, tlim=tlim)
    rec = dict(sid=sid, p=s['p'], R=P.R, blocks=P.Bs, ncons=len(P.C), **st)
    print(json.dumps(rec), flush=True)
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
print('done', flush=True)
