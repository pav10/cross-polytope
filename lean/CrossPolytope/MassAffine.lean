import CrossPolytope.MassBox

/-!
# The mass-box search with cut tests and the affine rule (paper v1n §5.6, Lemma D2-affine; stratum 14)

A mirror of `verify/stratum14_signs.cpp` with `verify/determinant14.hpp`:

* `mkCut idx signs c σ`: the test `(c, {σ})` (C++ `require_cut`), one admissible choice;
* `rulesStepA`, `propagateA`: `rulesStep`, `propagate` that also record, for every rule, the last unique choice found
  (C++ `active`, mass_bounds.hpp);
* `affine14`: the rule of Lemma D2-affine (C++ `Determinant14::exclude`), with `Int.tdiv` for every C++ `/`;
* `visitA P hook`: `visit` with the extra discard rule `hook` after the determinant test.

`MassBox.visit` and the run facts of strata 9, 10, 17 are untouched. Soundness: `MassAffineSound.lean`.
-/

namespace MassBox

/-- The test `(c, {σ})`: weights and budget as in `mkRule` (supports all `15`), one choice. -/
def mkCut (idx : Int) (signs : List Nat) (c : List Int) (mask : Nat) : Rule :=
  let w := c.map iabs
  ⟨c, w, NN * (w.foldl (· + ·) 0 - idx) / 2,
    [(List.range 4).map fun r => 16 * r + oppMask (signs.getD r 0) 15 (c.getD r 0) mask]⟩

/-- `rulesStep`, recording the unique choice of rule `k` in `act[k]`. -/
def rulesStepA : Nat → List Rule → Array Int × Bool → Array (Option (List Nat)) →
    Option (Array Int × Bool × Array (Option (List Nat)))
  | _, [], s, act => some (s.1, s.2, act)
  | k, rule :: rs, s, act =>
    match scan rule.w rule.budget s.1 rule.choices .zero with
    | .zero => none
    | .many => rulesStepA (k + 1) rs s act
    | .one ch left => rulesStepA (k + 1) rs (raiseOne left rule.w ch s) (act.setIfInBounds k (some ch))

/-- `propagate` with the record of unique choices. -/
def propagateA (rules : List Rule) : Nat → Array Int → Array (Option (List Nat)) →
    Option (Array Int × Array (Option (List Nat)))
  | 0, l, act => match tightenAll l with
    | none => none
    | some l => some (l, act)
  | k + 1, l, act => match tightenAll l with
    | none => none
    | some l => match rulesStepA 0 rules (l, false) act with
      | none => none
      | some (l, ch, act) => if ch then propagateA rules k l act else some (l, act)

/-! ## The affine rule (Lemma D2-affine, C++ `Determinant14::exclude`) -/

/-- The scale of the midpoint matrix: `Z = (M/N) Y = 256 X`. -/
def MM : Int := 512
def DD : Int := 16384

/-- Entry `(i, j)` of a 4×4 table stored row by row. -/
def at4 (a : Array Int) (i j : Nat) : Int := a.getD (4 * i + j) 0

/-- `ε_ij` as `±1`. -/
def sgE (signs : List Nat) (i j : Nat) : Int := if (signs.getD i 0 >>> j) &&& 1 = 1 then -1 else 1

def loE (l : Array Int) (i j : Nat) : Int := (g l (16 * i + 2 ^ j)).tdiv DD
def hiE (l : Array Int) (i j : Nat) : Int := MM - (g l ((16 * i + 2 ^ j) ^^^ 15)).tdiv DD

/-- The signed midpoint `x` and the radius `eps` (units of `1/256`). -/
def midT (signs : List Nat) (l : Array Int) : Array Int :=
  (Array.range 16).map fun k => sgE signs (k / 4) (k % 4) * (loE l (k / 4) (k % 4) + hiE l (k / 4) (k % 4)).tdiv 2
def epsT (l : Array Int) : Array Int :=
  (Array.range 16).map fun k => (hiE l (k / 4) (k % 4) - loE l (k / 4) (k % 4) + 1).tdiv 2

/-- The `(i, j)` cofactor of `x`, with the cyclic order on the other indices (C++). -/
def cof (x : Array Int) (i j : Nat) : Int :=
  let a := (i + 1) % 4; let b := (i + 2) % 4; let c := (i + 3) % 4
  let p := (j + 1) % 4; let q := (j + 2) % 4; let r := (j + 3) % 4
  let v := at4 x a p * (at4 x b q * at4 x c r - at4 x b r * at4 x c q) +
    at4 x a q * (at4 x b r * at4 x c p - at4 x b p * at4 x c r) +
    at4 x a r * (at4 x b p * at4 x c q - at4 x b q * at4 x c p)
  if (i + j) % 2 = 1 then -v else v

/-- Row pairs `(a, b)` with the complementary pair `(c, d)`, `c < d`; the same for column pairs. -/
def pairs4 : List (Nat × Nat × Nat × Nat) :=
  [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]

/-- The remainder `R` of Lemma D2-affine, as computed in C++. -/
def errT (x e : Array Int) : Int :=
  let two := pairs4.foldl (fun acc (q : Nat × Nat × Nat × Nat) =>
    let (a, b, c, d) := q
    pairs4.foldl (fun acc (t : Nat × Nat × Nat × Nat) =>
      let (i, j, k, m) := t
      let E := at4 e a i * at4 e b j + at4 e a j * at4 e b i
      let acc := acc + E * iabs (at4 x c k * at4 x d m - at4 x c m * at4 x d k)
      if a = 0 ∧ b = 1 then acc + E * (at4 e c k * at4 e d m + at4 e c m * at4 e d k) else acc) acc) 0
  (List.range 4).foldl (fun acc i => (List.range 4).foldl (fun acc j =>
    let a := (i + 1) % 4; let b := (i + 2) % 4; let c := (i + 3) % 4
    (List.range 4).foldl (fun acc p =>
      if p = j then acc else
      let rest := (List.range 4).filter fun t => t ≠ j ∧ t ≠ p
      let q := rest.getD 0 0; let r := rest.getD 1 0
      acc + iabs (at4 x i j) * at4 e a p * (at4 e b q * at4 e c r + at4 e b r * at4 e c q)) acc) acc) two

/-- The five-comparator sorting network of C++ on the column indices of row `i` by `g`. -/
def sortRow (gr : Nat → Int) : Nat × Nat × Nat × Nat :=
  let cmp (j k : Nat) : Nat × Nat := if gr j > gr k then (k, j) else (j, k)
  let (a, b) := cmp 0 1
  let (c, d) := cmp 2 3
  let (a, c) := cmp a c
  let (b, d) := cmp b d
  let (b, c) := cmp b c
  (a, b, c, d)

/-- The vector `y` of the summation by parts (row `i`, from the lower bounds). -/
def yRow (l : Array Int) (i : Nat) (o : Nat × Nat × Nat × Nat) : Nat → Int :=
  let (a, b, c, d) := o
  let A := g l (16 * i + 15 - 2 ^ a)
  let B := g l (16 * i + 2 ^ c + 2 ^ d)
  let C := g l (16 * i + 2 ^ d)
  fun j => if j = a then NN - A else if j = b then A - B else if j = c then B - C else if j = d then C else 0

/-- `y` for all rows, as a table. -/
def yT (l : Array Int) (gg : Array Int) : Array Int :=
  (Array.range 16).map fun k => yRow l (k / 4) (sortRow fun j => at4 gg (k / 4) j) (k % 4)

/-- `Σ g y`. -/
def dotT (gg y : Array Int) : Int := (List.range 16).foldl (fun acc k => acc + gg.getD k 0 * y.getD k 0) 0

/-- The multiplier round: excess of rule `r` at `y`, new multiplier, updated `g` and constant. -/
def stepRule (rules : List Rule) (act : Array (Option (List Nat))) (y : Array Int) :
    Nat → Array Int × Int × Array Int × Bool → Array Int × Int × Array Int × Bool
  | r, (gg, constant, lam, changed) =>
    match act.getD r none with
    | none => (gg, constant, lam, changed)
    | some ch =>
      let rule := rules.getD r ⟨[], [], 0, []⟩
      let inM (i j : Nat) : Bool := ((ch.getD i 0 % 16) >>> j) &&& 1 = 1
      let excess := (List.range 16).foldl (fun acc k =>
        if inM (k / 4) (k % 4) then acc + rule.w.getD (k / 4) 0 * y.getD k 0 else acc) (-rule.budget)
      let lr := lam.getD r 0
      let k : Int := if r < 2 then 1 else if r < 6 then 2 else 4
      let delta := max (-lr) (min (MM ^ 3 / 4 - lr) ((excess * 2).tdiv k))
      if delta = 0 then (gg, constant, lam, changed) else
      let gg := (Array.range 16).map fun k =>
        if inM (k / 4) (k % 4) then gg.getD k 0 + rule.w.getD (k / 4) 0 * delta else gg.getD k 0
      (gg, constant - delta * rule.budget.tdiv DD, lam.setIfInBounds r (lr + delta), true)

/-- At most `k` rounds: `true` iff some round gives a positive bound. -/
def rounds (rules : List Rule) (act : Array (Option (List Nat))) (l : Array Int) :
    Nat → Array Int → Int → Array Int → Bool
  | 0, _, _, _ => false
  | k + 1, gg, constant, lam =>
    let y := yT l gg
    if constant * DD + dotT gg y > 0 then true else
    let (gg, constant, lam, changed) := (List.range 14).foldl (fun s r => stepRule rules act y r s)
      (gg, constant, lam, false)
    if changed then rounds rules act l k gg constant lam else false

/-- The affine rule. `true`: every matrix of the box with the sign pattern that passes the tests has
`|det X| > θ` (Lemma D2-affine with the multipliers, `MassAffineSound.affine14_sound`). -/
def affine14 (signs : List Nat) (rules : List Rule) (idx threshold : Int) (l : Array Int)
    (act : Array (Option (List Nat))) : Bool :=
  let x := midT signs l
  let e := epsT l
  if e.foldl max 0 > 100 then false else
  let det0 := (List.range 4).foldl (fun acc j => acc + cof x 0 j * at4 x 0 j) 0
  let h0 := (Array.range 16).map fun k => cof x (k / 4) (k % 4) * sgE signs (k / 4) (k % 4)
  let det := if det0 < 0 then -det0 else det0
  let h := if det0 < 0 then h0.map (- ·) else h0
  let target := (MM ^ 4 * idx * threshold + 1599).tdiv 1600
  if det < (target * 9).tdiv 10 then false else
  rounds rules act l 7 h (-3 * det - errT x e - target) (Array.replicate 14 0)

/-- `visit` with the extra discard rule `hook` (after the determinant test, as in mass_bounds.hpp). -/
def visitA (P : MProb) (hook : Array Int → Array (Option (List Nat)) → Bool) :
    Nat → Array Int → Nat → Bool × Nat
  | 0, _, n => (false, n)
  | f + 1, l, n =>
    let n := n + 1
    match propagateA P.rules 5 l (Array.replicate P.rules.length none) with
    | none => (true, n)
    | some (l, act) =>
      if above P l then (true, n) else
      if hook l act then (true, n) else
      let (widest, index) := widestOf l
      if widest ≤ 1 then (finalB P l, n) else
      let mid := g l index + widest / 2
      match visitA P hook f (l.setIfInBounds index mid) n with
      | (true, n) => visitA P hook f (l.setIfInBounds (index ^^^ 15) (NN - mid)) n
      | r => r

end MassBox
