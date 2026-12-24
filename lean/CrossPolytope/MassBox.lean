/-!
# The mass-box search of paper v1n §5.6 (Lemmas D2-rules, D2-tree), as a Lean program

Mirror of `verify/mass_bounds.hpp`: a frame `X` with rows of norm `2` is scaled to `Y = (N/2) X` with
`N = 2²³`, and a mass box stores the integers `l[16 r + A] = 2²² L_r(A)` (lower bounds for
`M_r(A) = Σ_{j ∈ A} |Y_rj|`, `A` a subset of the columns as a 4-bit mask). The search is the C++ one
step by step (the same rounds, the same order of the rules, the same splitting), so that the node
counts agree; `MassSound.lean` proves it sound.
-/

namespace MassBox

/-- `N = 2²³`: the scaled mass of a row. -/
def NN : Int := 8388608

/-- A bound of the mass box. -/
@[inline] def g (l : Array Int) (i : Nat) : Int := l.getD i 0

/-- Raise a bound. -/
@[inline] def raise (l : Array Int) (i : Nat) (y : Int) : Array Int :=
  if g l i < y then l.setIfInBounds i y else l

/-! ## Lemma D2-rules (1): one row -/

def pairsStep (b : Nat) : List (Nat × Nat) → Array Int → Option (Array Int)
  | [], l => some l
  | (i, j) :: ps, l =>
    let p := i + j
    let l := raise l (b + p) (g l (b + i) + g l (b + j))
    if NN < g l (b + p) + g l (b + (15 - p)) then none else
    let l := raise l (b + i) (g l (b + p) + g l (b + (15 - j)) - NN)
    let l := raise l (b + j) (g l (b + p) + g l (b + (15 - i)) - NN)
    pairsStep b ps l

def tripleStep (b t : Nat) : List Nat → Array Int → Array Int
  | [], l => l
  | j :: js, l => tripleStep b t js (raise l (b + t) (g l (b + j) + g l (b + (t - j))))

def triplesStep (b : Nat) : List Nat → Array Int → Option (Array Int)
  | [], l => some l
  | i :: is, l =>
    let t := 15 - i
    let l := tripleStep b t ([1, 2, 4, 8].filter (· != i)) l
    if NN < g l (b + t) + g l (b + i) then none else triplesStep b is l

def singleStep (b : Nat) (slack : Int) : List Nat → Array Int → Array Int
  | [], l => l
  | i :: is, l => singleStep b slack is (raise l (b + i) (NN - g l (b + (15 - i)) - slack))

/-- `tighten_row`: the rules of Lemma D2-rules (1) on the row with base index `b = 16 r`. -/
def tightenRow (l : Array Int) (b : Nat) : Option (Array Int) :=
  let slack := 3 * NN - g l (b + 14) - g l (b + 13) - g l (b + 11) - g l (b + 7)
  if slack < 0 then none else
  match pairsStep b [(1, 2), (1, 4), (1, 8), (2, 4), (2, 8), (4, 8)] (singleStep b slack [1, 2, 4, 8] l) with
  | none => none
  | some l => triplesStep b [1, 2, 4, 8] l

def tightenAll (l : Array Int) : Option (Array Int) := do
  let l ← tightenRow l 0
  let l ← tightenRow l 16
  let l ← tightenRow l 32
  tightenRow l 48

/-! ## Lemma D2-rules (2): one test -/

/-- A test `(c, {±1}⁴)` with its weights `|c_r|`, its budget `N(‖c‖ - p)/2` and its admissible
choices of `σ` (each as the four indices `16 r + A_r(c, σ)`). -/
structure Rule where
  c : List Int
  w : List Int
  budget : Int
  choices : List (List Nat)

/-- The problem: index `p`, a bound for the norms of the tests, the sign masks (bit `j` of `signs r`
set iff `ε_rj = -1`), the supports, the threshold (in hundredths of `det Λ`) and the tests. -/
structure MProb where
  idx : Int
  maxNorm : Int
  signs : List Nat
  support : List Nat
  threshold : Int
  rules : List Rule

def iabs (x : Int) : Int := if x < 0 then -x else x

def dotI : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotI as bs
  | _, _ => 0

/-- The set `A_r(c, σ) ∩ S_r` as a mask, for `σ` given as a mask. -/
def oppMask (signs support : Nat) (cr : Int) (mask : Nat) : Nat :=
  (mask ^^^ signs ^^^ (if cr < 0 then 15 else 0)) &&& support

def mkRule (idx : Int) (signs support : List Nat) (c : List Int) : Rule :=
  let w := c.map iabs
  let budget := NN * (w.foldl (· + ·) 0 - idx) / 2
  let choice (mask : Nat) : List Nat :=
    (List.range 4).map fun r => 16 * r + oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) mask
  let forced (mask : Nat) : Int :=
    ((List.range 4).map fun r => if oppMask (signs.getD r 0) (support.getD r 0) (c.getD r 0) mask =
      support.getD r 0 then w.getD r 0 * NN else 0).foldl (· + ·) 0
  ⟨c, w, budget, ((List.range 16).filter fun m => decide (forced m ≤ budget)).map choice⟩

inductive Scan
  | zero
  | one (ch : List Nat) (left : Int)
  | many

def scan (w : List Int) (budget : Int) (l : Array Int) : List (List Nat) → Scan → Scan
  | [], s => s
  | ch :: chs, s =>
    let slack := budget - dotI w (ch.map (g l))
    if slack < 0 then scan w budget l chs s
    else match s with
      | .zero => scan w budget l chs (.one ch slack)
      | _ => .many

/-- Raise the complements of the unique choice (the last part of Lemma D2-rules (2)). -/
def raiseOne (left : Int) : List Int → List Nat → Array Int × Bool → Array Int × Bool
  | w :: ws, i :: is, (l, ch) =>
    if w = 0 then raiseOne left ws is (l, ch) else
    let bound := NN - g l i - (left + w - 1) / w
    if g l (i ^^^ 15) < bound then raiseOne left ws is (l.setIfInBounds (i ^^^ 15) bound, true)
    else raiseOne left ws is (l, ch)
  | _, _, s => s

def ruleStep (rule : Rule) (s : Array Int × Bool) : Option (Array Int × Bool) :=
  match scan rule.w rule.budget s.1 rule.choices .zero with
  | .zero => none
  | .many => some s
  | .one ch left => some (raiseOne left rule.w ch s)

def rulesStep : List Rule → Array Int × Bool → Option (Array Int × Bool)
  | [], s => some s
  | r :: rs, s => match ruleStep r s with
    | none => none
    | some s => rulesStep rs s

/-- `propagate`: at most five rounds of the rules, then a last pass of the row rules. -/
def propagate (rules : List Rule) : Nat → Array Int → Option (Array Int)
  | 0, l => tightenAll l
  | k + 1, l => match tightenAll l with
    | none => none
    | some l => match rulesStep rules (l, false) with
      | none => none
      | some (l, ch) => if ch then propagate rules k l else some l

/-! ## Lemma D2-rules (3): the determinant -/

def product (signs : List Nat) (l : Array Int) (r s a b : Nat) : Int × Int :=
  let u := 16 * r + 2 ^ a
  let v := 16 * s + 2 ^ b
  let low := g l u * g l v
  let high := (NN - g l (u ^^^ 15)) * (NN - g l (v ^^^ 15))
  if ((signs.getD r 0 >>> a) ^^^ (signs.getD s 0 >>> b)) &&& 1 = 1 then (-high, -low) else (low, high)

def minorIv (signs : List Nat) (l : Array Int) (r s i j : Nat) : Int × Int :=
  let a := product signs l r s i j
  let b := product signs l r s j i
  (a.1 - b.2, a.2 - b.1)

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

/-- The pairs `(i, j)` of columns of rows `1, 2`, the complementary pair, and the sign `+`. -/
def laplacePairs : List (Nat × Nat × Nat × Nat × Bool) :=
  [(0, 1, 2, 3, true), (0, 2, 1, 3, false), (0, 3, 1, 2, true), (1, 2, 0, 3, true), (1, 3, 0, 2, false),
    (2, 3, 0, 1, true)]

def detIv (signs : List Nat) (l : Array Int) : Int × Int :=
  laplacePairs.foldl (fun (acc : Int × Int) (q : Nat × Nat × Nat × Nat × Bool) =>
    let (i, j, k, m, pos) := q
    let a := minorIv signs l 0 1 i j
    let b := minorIv signs l 2 3 k m
    let low := min4 (a.1 * b.1) (a.2 * b.2) (a.1 * b.2) (a.2 * b.1)
    let high := max4 (a.1 * b.1) (a.2 * b.2) (a.1 * b.2) (a.2 * b.1)
    if pos then (acc.1 + low, acc.2 + high) else (acc.1 - high, acc.2 - low)) (0, 0)

def above (P : MProb) (l : Array Int) : Bool :=
  let iv := detIv P.signs l
  decide (P.threshold * P.idx * NN ^ 4 < max iv.1 (-iv.2) * 1600)

/-! ## Lemma D2-rules (4) and the search -/

def finalB (P : MProb) (l : Array Int) : Bool :=
  P.rules.any fun rule =>
    let upper := ([1, 2, 4, 8].map fun bit =>
      iabs (((List.range 4).map fun r =>
        (if (P.signs.getD r 0) &&& bit = 0 then rule.c.getD r 0 else -rule.c.getD r 0) * g l (16 * r + bit)).foldl
          (· + ·) 0) + P.maxNorm).foldl (· + ·) 0
    decide (upper < P.idx * NN)

def widestOf (l : Array Int) : Int × Nat :=
  ([0, 16, 32, 48].flatMap fun b => [b + 1, b + 2, b + 4, b + 8]).foldl (fun (acc : Int × Nat) i =>
    let width := NN - g l i - g l (i ^^^ 15)
    if acc.1 < width then (width, i) else acc) (0, 0)

/-- `visit`: `(closed, nodes)`; `fuel` bounds the depth (exhausting it is a failure). -/
def visit (P : MProb) : Nat → Array Int → Nat → Bool × Nat
  | 0, _, n => (false, n)
  | f + 1, l, n =>
    let n := n + 1
    match propagate P.rules 5 l with
    | none => (true, n)
    | some l =>
      if above P l then (true, n) else
      let (widest, index) := widestOf l
      if widest ≤ 1 then (finalB P l, n) else
      let mid := g l index + widest / 2
      match visit P f (l.setIfInBounds index mid) n with
      | (true, n) => visit P f (l.setIfInBounds (index ^^^ 15) (NN - mid)) n
      | r => r

def mkProb (idx maxNorm threshold : Int) (signs support : List Nat) (tests : List (List Int)) : MProb :=
  ⟨idx, maxNorm, signs, support, threshold, tests.map (mkRule idx signs support)⟩

end MassBox
