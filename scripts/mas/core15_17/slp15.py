"""SLP polish for the stratum-15 core case [Num]. variables v = (x1,x2, a1..a4, b1..b4, p3,p4)."""
import sys, pickle
from core15_lib import *
from scipy.optimize import linprog
from cp4.lattice import fast_lambda1
Bm = np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[.5,2/3,2/3,1/6]])

def unpack(v): return v[0:2], v[2:6], v[6:10], v[10:12]
def mat(v):
    x,a,b,p = unpack(v); return fullX(x,a,b,p)
def jac_rows(c):
    """dX/dv applied: (cX)_k as linear map of v -> 4x12 matrix"""
    M = np.zeros((4,12))
    M[0,0]=c[0]; M[1,1]=c[0]
    for k in range(4): M[k,2+k]=c[1]; M[k,6+k]=c[2]
    M[2,10]=c[3]; M[3,11]=c[3]
    return M
JR = [jac_rows(c) for c in C]
def ddet(v):
    X = mat(v); adj = np.linalg.det(X)*np.linalg.inv(X).T
    g = np.zeros(12); g[0:2]=adj[0,0:2]; g[2:6]=adj[1]; g[6:10]=adj[2]; g[10:12]=adj[3,2:4]
    return np.linalg.det(X), g

def polish(v, iters=200, tr=0.05):
    v = v.copy()
    for it in range(iters):
        d, g = ddet(v); s = np.sign(d)
        A_ub=[]; b_ub=[]; A_eq=[]; b_eq=[]
        X = mat(v)
        for c, M in zip(C, JR):
            z = M @ v; sg = np.where(z>=0, 1., -1.)
            # sg.(z + M dv) >= 2
            A_ub.append(-(sg @ M)); b_ub.append(sg@z - 2)
        sx = np.where(v[0:2]>=0,1.,-1.)
        r=np.zeros(12); r[0:2]=sx; A_eq.append(r); b_eq.append(2 - sx@v[0:2])
        for sl in (slice(2,6), slice(6,10), slice(10,12)):
            r=np.zeros(12); r[sl]=1; A_eq.append(r); b_eq.append(2 - v[sl].sum())
        bounds=[]
        for i in range(12):
            lo, hi = -tr, tr
            if i < 2:
                if v[i] > 0: lo = max(lo, -v[i])
                elif v[i] < 0: hi = min(hi, -v[i])
                else: lo = hi = 0  # keep zero pattern of x? allow none
            else: lo = max(lo, -v[i])
            bounds.append((lo, hi))
        r = linprog(s*g, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=bounds, method='highs')
        if r.status != 0: tr/=2; 
        else:
            vn = v + r.x; dn = np.linalg.det(mat(vn))
            if abs(dn) < abs(d) - 1e-12: v = vn
            else: tr /= 2
        if tr < 1e-9: break
    return v, abs(np.linalg.det(mat(v)))/6

if __name__ == '__main__':
    S, res = pickle.load(open('grid15_10_0.pkl','rb')); res2 = pickle.load(open('grid15_10_1.pkl','rb'))[1]
    res = sorted(res+res2, key=lambda r:r[0])
    out=[]
    for r in res[:int(sys.argv[1])]:
        v = np.concatenate([r[3], S[r[1]], S[r[2]], r[4]])
        v2, val = polish(v)
        l1 = fast_lambda1(Bm @ mat(v2), cap=20)
        out.append((val, l1, v2)); 
        print(f'{r[0]:.4f} -> {val:.5f} lam1 {l1}', flush=True)
    out.sort(key=lambda t:t[0])
    pickle.dump(out, open('slp15.pkl','wb'))
    for val,l1,v in out[:10]: print(round(val,5), l1, np.round(v,4))
