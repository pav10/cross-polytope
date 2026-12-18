import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import sys, os, json, pickle, time
sys.path.insert(0, _os.path.join(_ROOT, 'src'))
from cp4.faces import enumerate_face_data, frame_stabilizer
root=_ROOT
k=int(sys.argv[1]); T=float(sys.argv[2])
st=json.load(open(f'{root}/data/strata.json'))[11]; p=st['p']
S=[tuple(c) for c in json.load(open(f'{root}/results/stageA_11.json'))['contact_sets'][k]]
G=frame_stabilizer(S, st['residues'], p)
out=_os.path.join(_HERE, f'leaves_{k}.pkl')
def dump(leaves, stt):
    pickle.dump({'set':k,'S':S,'leaves':leaves,'stats':stt}, open(out+'.tmp','wb')); os.replace(out+'.tmp', out)
leaves, stt = enumerate_face_data(S, p, log_every=2000, time_limit=T, on_heartbeat=dump, dynamic=False, determine=True,
    prefilter=True, frame_group=G, supporting=True, ball=True, contact_order='static', eutaxy=True)
dump(leaves, stt); print('done', len(leaves), stt.get('complete'), stt['nodes'], flush=True)
