import os as _os, sys as _sys
_ROOT = _os.path.abspath(_os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', '..', '..'))
_HERE = _os.path.dirname(_os.path.abspath(__file__))
_sys.path.insert(0, _HERE); _sys.path.insert(0, _os.path.join(_ROOT, 'src'))
import json, numpy as np, sys
sys.path.insert(0,'.')
from strata_n import Sym
sym=Sym(4)
A=json.load(open('s4.json'))['strata']; B=json.load(open(_os.path.join(_ROOT, 'data/strata.json')))
ka=sorted((s['p'],sym.canon(np.array(s['residues']),s['p'])) for s in A)
kb=sorted((s['p'],sym.canon(np.array(s['residues']),s['p'])) for s in B)
print('same orbits:', ka==kb)
print('superlattices', sum(384//sym.stab_order(np.array(s['residues']),s['p']) for s in A))
