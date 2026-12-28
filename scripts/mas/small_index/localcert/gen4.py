"""Regenerate the stratum-11 B1 leaves of one contact set locally (same options as the cluster run, so a complete run
reproduces the cluster's leaf list).  Usage: gen4.py SET SECONDS  -> data/leaves11_SET.pkl"""
import os, sys, json, pickle, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'src'))
from cp4.faces import enumerate_face_data, frame_stabilizer
k = int(sys.argv[1]); T = float(sys.argv[2])
st = json.load(open(f'{ROOT}/data/strata.json'))[11]; p = st['p']
S = [tuple(c) for c in json.load(open(f'{ROOT}/results/stageA_11.json'))['contact_sets'][k]]
G = frame_stabilizer(S, st['residues'], p)
out = os.path.join(HERE, 'data', f'leaves11_{k}.pkl')
t0 = time.time()
def dump(leaves, stt):
    print('heartbeat', k, round(time.time() - t0), stt.get('nodes'), len(leaves), flush=True)
    pickle.dump({'set': k, 'S': S, 'leaves': leaves, 'stats': stt}, open(out + '.tmp', 'wb')); os.replace(out + '.tmp', out)
leaves, stt = enumerate_face_data(S, p, log_every=2000, time_limit=T, on_heartbeat=dump, dynamic=False, determine=True,
    prefilter=True, frame_group=G, supporting=True, ball=True, contact_order='static', eutaxy=True)
dump(leaves, stt); print('done', k, len(leaves), stt.get('complete'), stt['nodes'], round(time.time() - t0), flush=True)
