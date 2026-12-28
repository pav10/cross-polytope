"""python3 merge.py base.pkl part.pkl [part2.pkl ...] -> base.pkl with the cases of the parts replaced (same
stratum, threshold, N, B checked)."""
import pickle, sys
B = pickle.load(open(sys.argv[1], 'rb'))
for f in sys.argv[2:]:
    P = pickle.load(open(f, 'rb'))
    for k in ('n', 'sid', 'p', 'TH', 'N', 'ncases'):
        assert P['meta'][k] == B['meta'][k], k
    rep = {r['case']: r for r in P['res']}
    B['res'] = [rep.get(r['case'], r) for r in B['res']]
pickle.dump(B, open(sys.argv[1], 'wb'))
print('merged; closed', sum(r['status'] == 'closed' for r in B['res']), '/', len(B['res']))
