"""Independent replay of the exact B1 cover from a certificate trace.

The C++ search (verify/exact_b1.cpp, env B1_TRACE) writes one line per LP
call and per pair-sum test. This checker does not use the C++ solver. It
rebuilds the branching of docs/EXACT_B1.md §2 from the contact list, with
its own copy of every constraint row. It then consumes the trace in that
order:

* ``F``: the child LP was feasible; the checker descends exactly as §2 says.
* ``I1 ids y``: Farkas certificate that the margin t is at most zero. Checked:
  y >= 0, sum y_j B_j = lambda e_t with lambda > 0, sum y_j b_j <= 0.
* ``I2 d f ids r``: certificate that the cut row f x <= g fails. Checked:
  d > 0, r <= 0, sum r_j B_j = d f, sum r_j b_j > d g.
* ``P v mask`` / ``Z`` / ``B`` at a complete mask: the pair-sum disjunction of §2
  (v must be a signed sum of two contacts outside +-S, all 16 sign cells must
  be excluded to drop the mask), no violation, budget exhausted (mask kept).

Every row id named by a certificate is resolved against the checker's own
rows: the bounds x_i <= 1, the 16 closed facets cY sigma <= 1 of every contact,
and the constraints that §2 attaches to the current node. So a passing check
shows that each cell of the cover is either listed as a retained mask or empty,
using only integer arithmetic. The returned masks must equal the C++ output.
"""
import sys

T = 16  # index of the margin variable
EXTRA = 1000  # first row id of the extra rows; facets use 17 + 16 i + mask with i < n <= 20


class TraceError(ValueError):
    pass


def facet(c, s, t=0, b=1):
    """Row c Y sigma (+ t) <= b, sigma_j = -1 iff bit j of s."""
    a = [c[j // 4] * (-1 if s >> (j % 4) & 1 else 1) for j in range(16)]
    return (tuple(a + [t]), b)


def neg(row):
    a, b = row
    return (tuple(-x for x in a), -b)


def pair_sums(C):
    S = {tuple(c) for c in C} | {tuple(-x for x in c) for c in C}
    out = set()
    for i in range(len(C)):
        for k in range(i):
            for e in (1, -1):
                v = tuple(C[i][j] + e * C[k][j] for j in range(4))
                if any(v) and v not in S:
                    out.add(v)
                    out.add(tuple(-x for x in v))
    return out


class Checker:
    def __init__(self, C, p, lines):
        n = len(C)
        if not 4 <= n <= 20 or not 1 <= p <= 4:
            raise TraceError('bad input size')
        for i in range(4):
            if list(C[i]) != [p if j == i else 0 for j in range(4)]:
                raise TraceError('first four contacts must be the frame p e_i')
        self.C, self.n, self.p = [tuple(c) for c in C], n, p
        self.lines = lines
        self.bound = [(tuple(1 if l == i else 0 for l in range(17)), 1) for i in range(17)]
        self.fac = [facet(self.C[i], s) for i in range(n) for s in range(16)]
        self.missing = pair_sums(self.C)
        self.extra = []
        self.sig = [0] * n
        self.leaves = []
        self.count = {'F': 0, 'I1': 0, 'I2': 0, 'P': 0, 'Z': 0, 'B': 0}

    # -- trace input ------------------------------------------------------
    def next(self):
        line = next(self.lines, None)
        if line is None:
            raise TraceError('trace ended early')
        return line.split()

    def row(self, i):
        if 0 <= i < 17:
            return self.bound[i]
        if 17 <= i < 17 + 16 * self.n:
            return self.fac[i - 17]
        if EXTRA <= i < EXTRA + len(self.extra):
            return self.extra[i - EXTRA]
        raise TraceError(f'row id {i} not valid at this node')

    # -- one LP call ------------------------------------------------------
    def lp(self):
        tok = self.next()
        kind = tok[0]
        if kind == 'F':
            self.count['F'] += 1
            return True
        if kind == 'I1':
            v = list(map(int, tok[1:]))
            if len(v) != 34:
                raise TraceError('malformed I1')
            ids, y = v[:17], v[17:]
            if min(y) < 0:
                raise TraceError('I1: negative multiplier')
            comb, rhs = self.combine(ids, y)
            if any(comb[:T]) or comb[T] <= 0 or rhs > 0:
                raise TraceError('I1: Farkas identity fails')
            self.count['I1'] += 1
            return False
        if kind == 'I2':
            v = list(map(int, tok[1:]))
            if len(v) != 36:
                raise TraceError('malformed I2')
            d, cut, ids, r = v[0], v[1], v[2:19], v[19:]
            if d <= 0 or max(r) > 0:
                raise TraceError('I2: sign condition fails')
            f, g = self.row(cut)
            comb, rhs = self.combine(ids, r)
            if comb != [d * x for x in f] or not rhs > d * g:
                raise TraceError('I2: Farkas identity fails')
            self.count['I2'] += 1
            return False
        raise TraceError(f'expected an LP result, got {kind}')

    def combine(self, ids, y):
        comb = [0] * 17
        rhs = 0
        for i, w in zip(ids, y):
            a, b = self.row(i)  # validate every id, even with zero weight
            if w:
                for l in range(17):
                    if a[l]:
                        comb[l] += w * a[l]
                rhs += w * b
        return comb, rhs

    # -- the cover of §2 --------------------------------------------------
    def rec(self, depth, tie):
        if depth == self.n:
            if self.possible():
                self.leaves.append(tuple(self.sig))
            return
        start = len(self.extra)
        c = self.C[depth]
        for s in range(16 if depth else 1):  # first frame row nonnegative
            if depth < 4 and tie & s & ~(s >> 1):  # sorted columns, positive first
                continue
            old = len(self.extra)
            self.extra.append(neg(facet(c, s)))  # c Y sigma >= 1: tight facet
            if depth < 4:
                for j in range(4):
                    if s >> j & 1:  # negative frame bit: strictly negative entry
                        a = [0] * 17
                        a[4 * depth + j] = 1
                        a[T] = 1
                        self.extra.append((tuple(a), 0))
            ok = self.lp()
            if ok:
                self.sig[depth] = s
                self.rec(depth + 1, tie & ~(s ^ (s >> 1)))
            del self.extra[old:]
            if depth >= 4 and ok:  # later siblings: this facet strictly below one
                self.extra.append(facet(c, s, t=1))
        del self.extra[start:]

    def possible(self):
        tok = self.next()
        if tok[0] in ('B', 'Z'):  # keeping a mask needs no evidence
            self.count[tok[0]] += 1
            return True
        if tok[0] != 'P' or len(tok) != 6:
            raise TraceError(f'expected a pair-sum test, got {tok[0]}')
        self.count['P'] += 1
        *v, mask = map(int, tok[1:])
        v = tuple(v)
        if v not in self.missing:
            raise TraceError(f'P: {v} is not a missing signed pair sum')
        for h in range(16):
            s = h ^ mask
            a = [v[j // 4] * (1 if s >> (j % 4) & 1 else -1) for j in range(16)]
            self.extra.append((tuple(a + [1]), -1))  # v Y sigma > 1
            keep = self.lp() and self.possible()
            self.extra.pop()
            if keep:
                return True
        return False

    def run(self):
        self.rec(0, 7)
        if next(self.lines, None) is not None:
            raise TraceError('trailing trace lines')
        return self.leaves


def check(C, p, lines):
    """Return (retained masks in search order, line counts); raise TraceError."""
    ch = Checker(C, p, iter(lines))
    leaves = ch.run()
    return leaves, ch.count


def read_payload(text):
    rows = [list(map(int, l.split())) for l in text.strip().splitlines()]
    n, p = rows[0]
    return rows[1:1 + n], p


if __name__ == '__main__':
    # usage: check_b1_trace.py PAYLOAD TRACE  (PAYLOAD as given to exact_b1)
    C, p = read_payload(open(sys.argv[1]).read())
    with open(sys.argv[2]) as f:
        leaves, count = check(C, p, f)
    print(len(leaves), 'retained', count)
    for m in leaves:
        print(*m)
