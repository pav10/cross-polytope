//! Second implementation of the exact dyadic mass-bound subdivision.
//!
//! Specification: docs/PAIR_BOUNDS.md §§2-3 (the engine), docs/STRATUM14_SIGNS.md §5 (the affine
//! determinant bound used for stratum 14) and docs/COMMON_FACET.md §8 (stratum 17). This program
//! is independent of verify/mass_bounds.hpp and verify/determinant14.hpp: different language, its
//! own data layout, and every integer operation overflow-checked (release profile keeps
//! overflow-checks and debug assertions on, so any overflow aborts instead of wrapping).
//! The search order (which interval is bisected, how many propagation passes, the multiplier
//! heuristic of §5) follows the documents so that node counts can be compared with the archive.
//! None of these choices affects soundness: every discarded box is justified by a necessary
//! inequality evaluated with outward rounding.
//!
//! Input (whitespace separated integers on stdin):
//!   index max_norm threshold affine
//!   s0 s1 s2 s3            negative-entry masks of the four rows (bit j = column j)
//!   u0 u1 u2 u3            support masks of the four rows
//!   R                      number of necessary vector tests, then R lines
//!   c0 c1 c2 c3 sigma      a numerator c with ||cY||_1 >= index*N; sigma = -1 allows every sign
//!                          functional, sigma in 0..15 prescribes one (bit set = minus sign)
//!   B                      number of extra initial lower bounds, then B lines
//!   k value                L[k] >= value, where k = 16*row + subset
//! Output: "closed <nodes>" or "unresolved <nodes>".

use std::io::Read;

const N: i64 = 1 << 23;
const FULL: usize = 15;

#[derive(Clone)]
struct Test {
    c: [i64; 4],
    weight: [i64; 4],
    budget: i64,
    // For each admissible sign functional, the bound index of the mismatched mass in each row.
    choices: Vec<[usize; 4]>,
}

struct Problem {
    index: i64,
    #[cfg_attr(feature = "fault", allow(dead_code))]
    max_norm: i64,
    threshold: i64,
    affine: bool,
    neg: [usize; 4],
    tests: Vec<Test>,
    nodes: u64,
}

fn upper(l: &[i64; 64], k: usize) -> i64 {
    // Upper bound on the mass of subset k&15 of row k>>4: the row has mass N.
    N - l[k ^ FULL]
}

/// Within-row consistency (PAIR_BOUNDS §2, last paragraph). Returns false if the box is empty.
fn row_rules(l: &mut [i64; 64], r: usize) -> bool {
    let b = 16 * r;
    let single = [1usize, 2, 4, 8];
    // A singleton is at least N minus the upper bounds of the other three singletons.
    let total_upper: i64 = single.iter().map(|&s| upper(l, b + s)).sum();
    let excess = total_upper - N;
    if excess < 0 {
        return false;
    }
    for &s in &single {
        let lower = upper(l, b + s) - excess;
        if lower > l[b + s] {
            l[b + s] = lower;
        }
    }
    // Pairs: superadditivity, consistency with the complement, and back to the singletons.
    for x in 0..4 {
        for y in (x + 1)..4 {
            let (i, j) = (1usize << x, 1usize << y);
            let pair = i | j;
            let sum = l[b + i] + l[b + j];
            if sum > l[b + pair] {
                l[b + pair] = sum;
            }
            if l[b + pair] > upper(l, b + pair) {
                return false;
            }
            let li = l[b + pair] - upper(l, b + j);
            if li > l[b + i] {
                l[b + i] = li;
            }
            let lj = l[b + pair] - upper(l, b + i);
            if lj > l[b + j] {
                l[b + j] = lj;
            }
        }
    }
    // Triples: a singleton plus the complementary pair inside the triple.
    for x in 0..4 {
        let i = 1usize << x;
        let triple = FULL ^ i;
        for y in 0..4 {
            let j = 1usize << y;
            if j == i {
                continue;
            }
            let s = l[b + j] + l[b + (triple ^ j)];
            if s > l[b + triple] {
                l[b + triple] = s;
            }
        }
        if l[b + triple] > upper(l, b + triple) {
            return false;
        }
    }
    true
}

fn ceil_div(a: i64, b: i64) -> i64 {
    debug_assert!(a >= 0 && b > 0);
    (a + b - 1) / b
}

impl Problem {
    /// Propagation: up to six rounds of row rules and five rounds of vector tests.
    /// `active[t]` records a test whose sign functional is unique (used by the affine bound).
    fn propagate(&self, l: &mut [i64; 64], active: &mut [Option<usize>]) -> bool {
        for round in 0..6 {
            for r in 0..4 {
                if !row_rules(l, r) {
                    return false;
                }
            }
            if round == 5 {
                break;
            }
            let mut changed = false;
            for (t, test) in self.tests.iter().enumerate() {
                let mut survivor: Option<(usize, i64)> = None;
                let mut several = false;
                for (q, ch) in test.choices.iter().enumerate() {
                    let mut slack = test.budget;
                    for r in 0..4 {
                        slack -= test.weight[r] * l[ch[r]];
                    }
                    if slack < 0 {
                        continue;
                    }
                    if survivor.is_some() {
                        several = true;
                        break;
                    }
                    survivor = Some((q, slack));
                }
                let Some((q, slack)) = survivor else { return false };
                if several {
                    continue;
                }
                active[t] = Some(q);
                let ch = test.choices[q];
                for r in 0..4 {
                    let w = test.weight[r];
                    if w == 0 {
                        continue;
                    }
                    // The mismatched mass may exceed its lower bound by at most slack/w,
                    // rounded up so that every real point in the box stays inside.
                    #[cfg(not(feature = "fault"))]
                    let room = ceil_div(slack, w);
                    #[cfg(feature = "fault")]
                    let room = slack / w;
                    let k = ch[r];
                    let lower_complement = N - (l[k] + room);
                    if lower_complement > l[k ^ FULL] {
                        l[k ^ FULL] = lower_complement;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        true
    }

    /// Interval of the signed entry Y[r][j] as (lo, hi).
    fn entry(&self, l: &[i64; 64], r: usize, j: usize) -> (i64, i64) {
        let k = 16 * r + (1 << j);
        let (lo, hi) = (l[k], upper(l, k));
        if self.neg[r] >> j & 1 == 1 {
            (-hi, -lo)
        } else {
            (lo, hi)
        }
    }

    /// Laplace expansion along rows 0,1 with interval two-by-two minors (PAIR_BOUNDS §3).
    fn determinant_excludes(&self, l: &[i64; 64]) -> bool {
        fn mul(a: (i128, i128), b: (i128, i128)) -> (i128, i128) {
            let p = [a.0 * b.0, a.0 * b.1, a.1 * b.0, a.1 * b.1];
            (*p.iter().min().unwrap(), *p.iter().max().unwrap())
        }
        let minor = |r: usize, s: usize, i: usize, j: usize| -> (i128, i128) {
            let e = |a, b| {
                let (lo, hi) = self.entry(l, a, b);
                (lo as i128, hi as i128)
            };
            let ad = mul(e(r, i), e(s, j));
            let bc = mul(e(r, j), e(s, i));
            (ad.0 - bc.1, ad.1 - bc.0)
        };
        let (mut lo, mut hi) = (0i128, 0i128);
        for i in 0..4 {
            for j in (i + 1)..4 {
                let rest: Vec<usize> = (0..4).filter(|&c| c != i && c != j).collect();
                let term = mul(minor(0, 1, i, j), minor(2, 3, rest[0], rest[1]));
                // Sign of the Laplace term for rows {1,2} and columns {i+1,j+1}: (-1)^(i+j+1).
                if (i + j) % 2 == 1 {
                    lo += term.0;
                    hi += term.1;
                } else {
                    lo -= term.1;
                    hi -= term.0;
                }
            }
        }
        // D = 16 |det Y| / (index N^4) > threshold/100.
        let n4 = (N as i128).pow(4);
        lo.max(-hi) * 1600 > (self.threshold as i128) * (self.index as i128) * n4
    }

    /// STRATUM14_SIGNS §5: affine lower bound on s*det Z around an integer midpoint C.
    fn affine_excludes(&self, l: &[i64; 64], active: &[Option<usize>]) -> bool {
        const M: i64 = 512;
        const Q: i64 = N / M;
        let mut c = [[0i64; 4]; 4];
        let mut e = [[0i64; 4]; 4];
        let mut sg = [[1i64; 4]; 4];
        let mut widest = 0;
        for i in 0..4 {
            for j in 0..4 {
                let k = 16 * i + (1 << j);
                // Outward integer magnitude interval in Z = Y/q.
                let lo = l[k] / Q;
                let hi = M - l[k ^ FULL] / Q;
                if self.neg[i] >> j & 1 == 1 {
                    sg[i][j] = -1;
                }
                c[i][j] = sg[i][j] * ((lo + hi) / 2);
                e[i][j] = (hi - lo + 1) / 2;
                widest = widest.max(e[i][j]);
            }
        }
        if widest > 100 {
            return false;
        }
        let det2 = |m: &[[i64; 4]; 4], r: [usize; 2], s: [usize; 2]| {
            m[r[0]][s[0]] * m[r[1]][s[1]] - m[r[0]][s[1]] * m[r[1]][s[0]]
        };
        let per2 = |m: &[[i64; 4]; 4], r: [usize; 2], s: [usize; 2]| {
            m[r[0]][s[0]] * m[r[1]][s[1]] + m[r[0]][s[1]] * m[r[1]][s[0]]
        };
        let others = |a: usize| -> [usize; 3] {
            let v: Vec<usize> = (0..4).filter(|&x| x != a).collect();
            [v[0], v[1], v[2]]
        };
        // Cofactors via the 3x3 complementary minors in increasing order.
        let mut cof = [[0i64; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                let r = others(i);
                let s = others(j);
                let m3 = c[r[0]][s[0]] * det2(&c, [r[1], r[2]], [s[1], s[2]])
                    - c[r[0]][s[1]] * det2(&c, [r[1], r[2]], [s[0], s[2]])
                    + c[r[0]][s[2]] * det2(&c, [r[1], r[2]], [s[0], s[1]]);
                cof[i][j] = if (i + j) % 2 == 1 { -m3 } else { m3 };
            }
        }
        let mut det: i64 = (0..4).map(|j| c[0][j] * cof[0][j]).sum();
        let sign = if det < 0 { -1 } else { 1 };
        det *= sign;
        let mut g = [[0i64; 4]; 4];
        for i in 0..4 {
            for j in 0..4 {
                g[i][j] = sign * sg[i][j] * cof[i][j];
            }
        }
        let target = ceil_div(M.pow(4) * self.index * self.threshold, 1600);
        if det < target * 9 / 10 {
            return false;
        }
        // Remainder: sum over equal-size row/column subsets I,J of size >= 2 of
        // per(E[I,J]) |det C[I^c,J^c]|.
        let pairs: Vec<[usize; 2]> =
            (0..4).flat_map(|a| ((a + 1)..4).map(move |b| [a, b])).collect();
        let comp = |p: [usize; 2]| -> [usize; 2] {
            let v: Vec<usize> = (0..4).filter(|&x| x != p[0] && x != p[1]).collect();
            [v[0], v[1]]
        };
        let mut rem: i64 = 0;
        for &rp in &pairs {
            for &cp in &pairs {
                rem += per2(&e, rp, cp) * det2(&c, comp(rp), comp(cp)).abs();
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                let r = others(i);
                let s = others(j);
                // per of the 3x3 radius block on rows r, columns s, by expansion on row r[0].
                let per3 = e[r[0]][s[0]] * per2(&e, [r[1], r[2]], [s[1], s[2]])
                    + e[r[0]][s[1]] * per2(&e, [r[1], r[2]], [s[0], s[2]])
                    + e[r[0]][s[2]] * per2(&e, [r[1], r[2]], [s[0], s[1]]);
                rem += c[i][j].abs() * per3;
            }
        }
        // per of the full 4x4 radius array, expanded on rows 0,1.
        for &cp in &pairs {
            rem += per2(&e, [0, 1], cp) * per2(&e, [2, 3], comp(cp));
        }
        // Lower bound: s det Z >= -3|det C| + sum G |Z| - R, plus multiples of the forced
        // mismatch inequalities W|Z| <= b. Everything is scaled by q: |Z| = |Y|/q.
        let mut constant = -3 * det - rem - target;
        let mut lambda = vec![0i64; self.tests.len()];
        for _ in 0..7 {
            let mut value = constant * Q;
            let mut y = [[0i64; 4]; 4];
            for i in 0..4 {
                // Sorting network as in the reference order of the documents (ties are harmless
                // for the value; the order only steers the multiplier heuristic).
                let (mut a, mut b, mut cc, mut d) = (0usize, 1usize, 2usize, 3usize);
                let cmp = |x: &mut usize, z: &mut usize| {
                    if g[i][*x] > g[i][*z] {
                        std::mem::swap(x, z);
                    }
                };
                cmp(&mut a, &mut b);
                cmp(&mut cc, &mut d);
                cmp(&mut a, &mut cc);
                cmp(&mut b, &mut d);
                cmp(&mut b, &mut cc);
                let order = [a, b, cc, d];
                debug_assert!((0..3).all(|t| g[i][order[t]] <= g[i][order[t + 1]]));
                let base = 16 * i;
                let last3 = l[base + (FULL ^ (1 << a))];
                let last2 = l[base + ((1 << cc) | (1 << d))];
                let last1 = l[base + (1 << d)];
                y[i][a] = N - last3;
                y[i][b] = last3 - last2;
                y[i][cc] = last2 - last1;
                y[i][d] = last1;
                for j in 0..4 {
                    value += g[i][j] * y[i][j];
                }
            }
            if value > 0 {
                return true;
            }
            let mut changed = false;
            for (t, test) in self.tests.iter().enumerate() {
                let Some(q) = active[t] else { continue };
                let ch = test.choices[q];
                let mut excess = -test.budget;
                for i in 0..4 {
                    let m = ch[i] & FULL;
                    for j in 0..4 {
                        if m >> j & 1 == 1 {
                            excess += test.weight[i] * y[i][j];
                        }
                    }
                }
                let step = if t < 2 { 1 } else if t < 6 { 2 } else { 4 };
                let cap = M * M * M / 4;
                let delta = (excess * 2 / step).min(cap - lambda[t]).max(-lambda[t]);
                if delta != 0 {
                    changed = true;
                    lambda[t] += delta;
                    debug_assert!(test.budget % Q == 0);
                    constant -= delta * (test.budget / Q);
                    for i in 0..4 {
                        let m = ch[i] & FULL;
                        for j in 0..4 {
                            if m >> j & 1 == 1 {
                                g[i][j] += test.weight[i] * delta;
                            }
                        }
                    }
                }
            }
            if !changed {
                return false;
            }
        }
        false
    }

    fn visit(&mut self, mut l: [i64; 64]) -> bool {
        self.nodes += 1;
        let mut active = vec![None; self.tests.len()];
        if !self.propagate(&mut l, &mut active) || self.determinant_excludes(&l) {
            return true;
        }
        if self.affine && self.affine_excludes(&l, &active) {
            return true;
        }
        // Bisect the widest singleton interval (first in row-major order on ties).
        let (mut widest, mut at) = (0, 0);
        for r in 0..4 {
            for j in 0..4 {
                let k = 16 * r + (1 << j);
                let width = upper(&l, k) - l[k];
                if width > widest {
                    widest = width;
                    at = k;
                }
            }
        }
        if widest <= 1 {
            // Each entry of cY lies within max_norm of its value at the signed lower corner.
            for t in &self.tests {
                let mut bound = 0;
                for j in 0..4 {
                    let mut v = 0;
                    for r in 0..4 {
                        let s = if self.neg[r] >> j & 1 == 1 { -1 } else { 1 };
                        v += s * t.c[r] * l[16 * r + (1 << j)];
                    }
                    #[cfg(not(feature = "fault"))]
                    let slack = self.max_norm;
                    #[cfg(feature = "fault")]
                    let slack = 0;
                    bound += v.abs() + slack;
                }
                if bound < self.index * N {
                    return true;
                }
            }
            return false;
        }
        let mid = l[at] + widest / 2;
        let mut other = l;
        l[at] = mid;
        other[at ^ FULL] = N - mid;
        self.visit(l) && self.visit(other)
    }
}

fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let mut it = text.split_ascii_whitespace().map(|s| s.parse::<i64>().expect("integer"));
    let mut next = || it.next().expect("truncated input");
    let index = next();
    let max_norm = next();
    let threshold = next();
    let affine = next() == 1;
    assert!((1..=6).contains(&index) && (1..=12).contains(&max_norm));
    assert!((50..=100).contains(&threshold));
    let mut neg = [0usize; 4];
    let mut support = [0usize; 4];
    for r in 0..4 {
        neg[r] = next() as usize;
        assert!(neg[r] <= FULL);
    }
    for r in 0..4 {
        support[r] = next() as usize;
        assert!(support[r] >= 1 && support[r] <= FULL);
    }
    let count = next();
    let mut tests = Vec::new();
    for _ in 0..count {
        let c = [next(), next(), next(), next()];
        let sigma = next();
        let norm: i64 = c.iter().map(|x| x.abs()).sum();
        assert!(norm > index && norm <= max_norm, "test norm out of range");
        let weight = [c[0].abs(), c[1].abs(), c[2].abs(), c[3].abs()];
        // Mismatch budget (||c||_1 - index) N / 2: N is even, so this is exact.
        let budget = (norm - index) * N / 2;
        let mut choices = Vec::new();
        for s in 0..16usize {
            if sigma >= 0 && s != sigma as usize {
                continue;
            }
            let mut ch = [0usize; 4];
            let mut forced = 0;
            for r in 0..4 {
                let flip = if c[r] < 0 { FULL } else { 0 };
                let mism = (s ^ neg[r] ^ flip) & support[r];
                if weight[r] > 0 && mism == support[r] {
                    forced += weight[r] * N;
                }
                ch[r] = 16 * r + mism;
            }
            // A functional mismatching an entire supported row costs at least w N.
            if sigma >= 0 || forced <= budget {
                choices.push(ch);
            }
        }
        tests.push(Test { c, weight, budget, choices });
    }
    let mut l = [0i64; 64];
    for r in 0..4 {
        for m in 0..16usize {
            if m & support[r] == support[r] {
                l[16 * r + m] = N;
            }
        }
    }
    let extra = next();
    for _ in 0..extra {
        let k = next() as usize;
        let v = next();
        assert!(k < 64 && (0..=N).contains(&v));
        l[k] = l[k].max(v);
    }
    if affine {
        assert_eq!(tests.len(), 14, "the affine bound expects 2 cuts and 12 tests");
        assert_eq!(index, 5);
    }
    let mut p = Problem { index, max_norm, threshold, affine, neg, tests, nodes: 0 };
    let closed = p.visit(l);
    println!("{} {}", if closed { "closed" } else { "unresolved" }, p.nodes);
}
