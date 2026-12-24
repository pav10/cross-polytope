
/-!
# Box search (paper §5.5, Lemma D1-vertex, Lemma D1-closed): the checker

A *box problem* in scaled integers: parameters `v ∈ ℝⁿ` (a list of length `n`), a matrix
`Xs(v)` with entries `c + a·v` (`a ∈ ℤⁿ`, each parameter in one row), linear constraints `a·v ≤ β`,
test vectors `c ∈ ℤ⁴` with the feasibility condition `‖c Xs(v)‖₁ ≥ bnd`, and a threshold `th`.
`P` lists the coefficients of the multilinear polynomial `det Xs(v)` (checked by `polyOK`).

A bisection tree is a list of tags in depth-first order (left child first). The checker `chk` replays
it; every arithmetic step is in `ℤ`, so `decide +kernel` can run it. Soundness: `chk_sound`.
-/

namespace BoxSearch

local notation "ℤ" => Int
local notation "ℕ" => Nat

/-! ## Multilinear polynomials and vertex values -/

/-- Coefficients `a` of a multilinear polynomial in `v₀, …, v_{m-1}` (length `2^m`):
`a = a₀ ++ a₁`, where `a₁` multiplies `v₀`. All values at the `2^m` vertices of the box `[lo, hi]`. -/
def evals : List ℤ → List ℤ → List ℤ → List ℤ
  | a, l :: ls, h :: hs =>
    let k := a.length / 2
    evals (List.zipWith (fun x y => x + l * y) (a.take k) (a.drop k)) ls hs ++
      evals (List.zipWith (fun x y => x + h * y) (a.take k) (a.drop k)) ls hs
  | a, _, _ => a

/-- The coefficient list of the affine form `c + a·v`. -/
def affCoef : List ℤ → ℤ → List ℤ
  | [], c => [c]
  | a :: as, c => affCoef as c ++ (a :: List.replicate (2 ^ as.length - 1) 0)

/-- The value of the multilinear polynomial `a` at the point `v`. -/
def peval : List ℤ → List ℤ → ℤ
  | a, x :: xs =>
    let k := a.length / 2
    peval (List.zipWith (fun p q => p + x * q) (a.take k) (a.drop k)) xs
  | a, [] => a.headD 0

def dot (a v : List ℤ) : ℤ := (List.zipWith (· * ·) a v).sum
def lmin (a lo hi : List ℤ) : ℤ := (List.zipWith (fun x p => min (x * p.1) (x * p.2)) a (lo.zip hi)).sum
def lmax (a lo hi : List ℤ) : ℤ := (List.zipWith (fun x p => max (x * p.1) (x * p.2)) a (lo.zip hi)).sum

/-! ## Problems and certificates -/

structure Prob where
  E : Fin 4 → Fin 4 → ℤ × List ℤ
  A : List (List ℤ × ℤ)
  C : List (Fin 4 → ℤ)
  bnd : ℤ
  th : ℤ
  P : List ℤ

/-- The affine form `(c Xs(v))_k`. -/
def form (E : Fin 4 → Fin 4 → ℤ × List ℤ) (c : Fin 4 → ℤ) (k : Fin 4) : ℤ × List ℤ :=
  (c 0 * (E 0 k).1 + c 1 * (E 1 k).1 + c 2 * (E 2 k).1 + c 3 * (E 3 k).1,
   List.zipWith (· + ·) (List.zipWith (· + ·) ((E 0 k).2.map (c 0 * ·)) ((E 1 k).2.map (c 1 * ·)))
     (List.zipWith (· + ·) ((E 2 k).2.map (c 2 * ·)) ((E 3 k).2.map (c 3 * ·))))

/-- Lower and upper bound of `(c Xs(v))_k` on the box. -/
def fLo (f : ℤ × List ℤ) (lo hi : List ℤ) : ℤ := f.1 + lmin f.2 lo hi
def fHi (f : ℤ × List ℤ) (lo hi : List ℤ) : ℤ := f.1 + lmax f.2 lo hi

/-- The sign `τ` of the form on the box (Lemma D1-closed, (D1-relax)). -/
def tau (f : ℤ × List ℤ) (lo hi : List ℤ) : ℤ :=
  if 0 ≤ fLo f lo hi then 1 else if fHi f lo hi ≤ 0 then -1 else 0

/-- One column of the relaxation row. -/
def relaxStep (p : Prob) (c : Fin 4 → ℤ) (lo hi : List ℤ) (acc : List ℤ × ℤ) (k : Fin 4) : List ℤ × ℤ :=
  let f := form p.E c k
  let t := tau f lo hi
  if t = 0 then (acc.1, acc.2 - max (-fLo f lo hi) (fHi f lo hi))
  else (List.zipWith (· + ·) acc.1 (f.2.map (t * ·)), acc.2 - t * f.1)

/-- The relaxation row `r·v ≥ ρ` of the test vector `c` on the box. -/
def relax (p : Prob) (c : Fin 4 → ℤ) (lo hi : List ℤ) : List ℤ × ℤ :=
  relaxStep p c lo hi (relaxStep p c lo hi (relaxStep p c lo hi
    (relaxStep p c lo hi (List.replicate lo.length 0, p.bnd) 0) 1) 2) 3

/-- Row `i` in the form `r·v ≥ ρ`: the rows of `A` (negated), then the relaxation rows. -/
def row (p : Prob) (lo hi : List ℤ) (i : ℕ) : Option (List ℤ × ℤ) :=
  if i < p.A.length then (p.A[i]?).map fun ab => (ab.1.map (- ·), -ab.2)
  else (p.C[i - p.A.length]?).map fun c => relax p c lo hi

/-- `Σ λᵢ rᵢ` and `Σ λᵢ ρᵢ` over a list of (row, multiplier); `none` if a row is missing or `λ < 0`. -/
def comb (p : Prob) (lo hi : List ℤ) : List (ℕ × ℤ) → Option (List ℤ × ℤ)
  | [] => some (List.replicate lo.length 0, 0)
  | (i, l) :: ys =>
    match row p lo hi i, comb p lo hi ys with
    | some (r, ρ), some (s, σ) => if 0 ≤ l then some (List.zipWith (· + ·) (r.map (l * ·)) s, l * ρ + σ) else none
    | _, _ => none

inductive Tag
  | cut (j : ℕ)
  | c1 (i : ℕ)
  | c2 (pos : Bool)
  | c3s (i : ℕ)
  | c4 (ys : List (ℕ × ℤ))
  | c5 (pos : Bool) (M : ℤ) (G : List ℤ) (ys : List (ℕ × ℤ))

def iabs (x : ℤ) : ℤ := if x < 0 then -x else x

/-- The tests (C1)–(C5) of a leaf. -/
def leaf (p : Prob) (lo hi : List ℤ) : Tag → Bool
  | .c1 i => match p.A[i]? with
    | some (a, b) => decide (b < lmin a lo hi)
    | none => false
  | .c2 true => (evals p.P lo hi).all (p.th < ·)
  | .c2 false => (evals p.P lo hi).all (· < -p.th)
  | .c3s i => match p.C[i]? with
    | some c =>
      let t := fun k => let f := form p.E c k; max (fHi f lo hi) (-fLo f lo hi)
      decide (t 0 + t 1 + t 2 + t 3 < p.bnd)
    | none => false
  | .c4 ys => match comb p lo hi ys with
    | some (r, ρ) => decide (lmax r lo hi < ρ)
    | none => false
  | .c5 pos M G ys => match comb p lo hi ys with
    | some (r, ρ) =>
      let η : ℤ := if pos then 1 else -1
      let v0 := List.zipWith (fun l h => (l + h) / 2) lo hi
      let base := M * peval p.P v0 - dot G v0
      let R := ((evals (List.zipWith (fun x y => M * x - y) p.P (affCoef G 0)) lo hi).map
        fun w => iabs (w - base)).foldl max 0
      decide (G.length = lo.length) && decide (0 < M) && decide (M * p.th < η * base - R + lmin (List.zipWith (· - ·) (G.map (η * ·)) r) lo hi + ρ)
    | none => false
  | .cut _ => false

/-- Replay a bisection tree; returns the unread tags. -/
def chk (p : Prob) : ℕ → List ℤ → List ℤ → List Tag → Option (List Tag)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, lo, hi, .cut j :: ts =>
    let mid := (lo.getD j 0 + hi.getD j 0) / 2
    match chk p f lo (hi.set j mid) ts with
    | some ts' => chk p f (lo.set j mid) hi ts'
    | none => none
  | _ + 1, lo, hi, t :: ts => if leaf p lo hi t then some ts else none

def run (p : Prob) (lo hi : List ℤ) (T : List Tag) : Bool :=
  match chk p 200 lo hi T with
  | some [] => true
  | _ => false

end BoxSearch
