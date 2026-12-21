"""Cubic certificates on a contact polytope. See docs/POLAR.md."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

from .fast_flat import basis, normals
from .exact_b1 import sign_rows


def primitive(w):
    g = gcd(*w)
    return tuple(int(a)//g for a in w)


def dot(a, b):
    return sum(u*v for u, v in zip(a, b))


def rays(A):
    """Extreme rays of A v >= 0 by successive halfspace intersection."""
    I = Matrix(A).T.rref()[1]
    F = [A[i] for i in I]
    H = Matrix(F)
    V = [primitive(row) for row in (H.inv()*abs(H.det())).T.tolist()]
    for j, a in enumerate(A):
        if j in I:
            continue
        z = [dot(v, a) for v in V]
        if min(z) >= 0:
            continue
        masks = [sum(1 << l for l, b in enumerate(F) if not dot(v, b)) for v in V]
        W = [v for v, y in zip(V, z) if y >= 0]
        for h, u in enumerate(z):
            if u <= 0:
                continue
            for i, v in enumerate(z):
                if v >= 0:
                    continue
                m = masks[h] & masks[i]
                if any(n & m == m for l, n in enumerate(masks) if l != i and l != h):
                    continue
                W.append(primitive([u*b-v*c for b, c in zip(V[i], V[h])]))
        F.append(a)
        V = W
    return V


def cell(C, masks, extra=None):
    M = sign_rows(masks)
    U = normals(C)
    x, t, L, _ = basis(C, M, U, U @ C.T != 0)
    L = list(map(primitive, L))
    Z = np.array([x, *L], dtype=object)
    A = (M*(C @ Z.reshape(-1, 4, 4))).reshape(len(L)+1, -1)
    if extra is not None:
        w, sign = extra
        a = (w @ Z.reshape(-1, 4, 4)) @ sign
        a[0] -= t
        A = np.column_stack((A, a))
    V = rays(sorted(set(map(tuple, A.T.tolist()))))
    Y = [primitive([t*v[0], *(v @ Z)]) for v in V]
    if not Y or min(y[0] for y in Y) <= 0:
        raise ValueError('expected a bounded nonempty cell')
    return np.array(Y, dtype=object), np.array(L, dtype=object)


@lru_cache(None)
def triples(n):
    return np.array(list(combinations_with_replacement(range(n), 3))).T


def mixed(Y, L):
    """Six times the symmetric polarization of the derivative along each L."""
    a, b, c = triples(len(Y))
    Z = Y.reshape(-1, 4, 4)
    H = np.empty((len(a), 4, 4), dtype=Z.dtype)
    for j in range(4):
        q, r, s = [i for i in range(4) if j != i]
        T = Z[:, None, q, :, None]*Z[None, :, r, None, :]
        T = T + T.swapaxes(0, 1)
        for h in range(4):
            u, v, w = [i for i in range(4) if i != h]
            G = 0
            for m, n, o in [(u, v, w), (v, w, u), (w, u, v)]:
                B = T[:, :, m, n]-T[:, :, n, m]
                G += B[a, b]*Z[c, s, o]+B[b, c]*Z[a, s, o]+B[c, a]*Z[b, s, o]
            H[:, j, h] = (-1)**(j+h)*G
    return H.reshape(-1, 16) @ L.T


def forms(Y, L, p):
    h, X = Y[:, 0], Y[:, 1:]
    n, d = len(Y), len(L)
    a, b, c = triples(n)
    den = h[a]*h[b]*h[c]
    G = mixed(np.vstack((X, L)), np.vstack((L, X[0])))
    I = np.zeros((n+d,)*3, int)
    I[tuple(triples(n+d))] = np.arange(len(G))
    rows = G[I[a, b, c]]

    def pair(i, j, k):
        return G[I[i[:, None], j[:, None], np.arange(n, n+d)], :d]*h[k, None, None]

    H = pair(a, b, c)+pair(a, c, b)+pair(b, c, a)
    return rows[:, :d], rows[:, d]*16*p**3, 24*h[0]*den, H, den


def columns(data, s):
    A, D, Q, _, _ = data
    return np.column_stack((A, 1000000*s*D-808221*Q, 2*Q-3*s*D))


def cut(data, s, kind, v):
    _, _, _, H, den = data
    v = np.array(v, dtype=object)
    if kind == 'H':
        return -s*((H @ v) @ v)
    if kind == 'S':
        a, b, c = v[triples(len(v))]
        return -(a*b+b*c+c*a)*den
    raise ValueError(kind)


def verify(data, s, cert):
    weights, cuts = cert
    d = data[0].shape[1]
    if len(weights) != d+2 or not all(type(w) is int for w in weights) or min(weights[-2:]) < 0:
        return False
    value = columns(data, s) @ np.array(weights, dtype=object)
    for w, kind, v in cuts:
        if type(w) is not int or w < 0 or not all(type(x) is int for x in v):
            return False
        if (kind == 'H' and len(v) != d) or (kind == 'S' and len(triples(len(v))[0]) != len(value)):
            return False
        value += w*cut(data, s, kind, v)
    return bool(min(value) > 0)


def search(data, s, n, steps=40):
    """Propose integer combinations with floating LP and eigenvectors."""
    A, _, _, H, den = data
    d = A.shape[1]
    B = columns(data, s)
    cuts = []
    scale = np.array(den, float)
    a, b, c = triples(n)
    for _ in range(steps):
        F = B.astype(float)/scale[:, None]
        norms = np.maximum(abs(F).max(0), 1e-30)
        F /= norms
        sol = linprog(np.zeros(len(B)), F[:, d:].T, np.zeros(F.shape[1]-d),
                      np.c_[F[:, :d], np.ones(len(B))].T, [0]*d+[1])
        if not sol.success:
            prop = linprog([0]*d+[1]*(F.shape[1]-d), -F, -np.ones(len(B)),
                           bounds=[(None, None)]*d+[(0, None)]*(F.shape[1]-d))
            if prop.success:
                w = prop.x/norms
                weights = [round(float(z)*10**24) for z in w]
                cert = [weights[:d+2], [[z, *cv] for z, cv in zip(weights[d+2:], cuts) if z]]
                if verify(data, s, cert):
                    return cert
            return None
        K = np.einsum('a,aij->ij', sol.x/scale, s*H.astype(float))
        T = np.zeros((n, n))
        for i, j in ((a, b), (a, c), (b, c)):
            np.add.at(T, (i, j), sol.x)
        new = []
        for kind, matrix in [('H', K), ('S', T+T.T)]:
            e, U = np.linalg.eigh(matrix)
            for u in U[:, e < -1e-10].T:
                v = np.rint(u*100000).astype(int).tolist()
                cuts.append((kind, v))
                new.append(cut(data, s, kind, v))
        if not new:
            break
        B = np.column_stack((B, *new))
    return None


def bisect(Y, i, j):
    if not 0 <= i < j < len(Y):
        raise ValueError('bad edge')
    w = primitive(Y[i]*Y[j, 0]+Y[j]*Y[i, 0])
    P, Q = Y.copy(), Y.copy()
    P[i] = Q[j] = w
    return P, Q


def needed(w, Y):
    from itertools import product
    rows = w @ Y[:, 1:].reshape(-1, 4, 4)
    return {j: sign for j, sign in enumerate(product((-1, 1), repeat=4))
            if any(rows @ sign > Y[:, 0])}
