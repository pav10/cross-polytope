import CrossPolytope.BoxSound

/-!
# Stratum 8: the 112 box problems (paper v1n §5.5, Lemma D1-cases8)

A case fixes, for every row of the normalised frame `Y`, a support and a sign per column (`sgOf`).
Row `r` is then parametrised by the absolute values of its entries except the last one (`lastOf`);
the parameters are scaled by `S8 = 5·2²⁴`, so `Xs(v) = S8 · Y`.  `realise` gives the parameter
vector of a frame with the case's sign pattern; `case_det` turns a checked box problem into
`81/25 < |det Y|`.
-/

open Matrix

namespace BoxSearch

/-- A case: `a` (`A = {0,1}` if true, `A = {0}` if false), `uₖ` (column `k` in the support `A₂` of
row 2), `tₖ` (the sign of column `k` in rows 2 and 3 is `+`). -/
structure Code where
  a : Bool
  u0 : Bool
  u1 : Bool
  u2 : Bool
  u3 : Bool
  t0 : Bool
  t1 : Bool
  t2 : Bool
  t3 : Bool
deriving DecidableEq

def Code.u (c : Code) : Fin 4 → Bool := ![c.u0, c.u1, c.u2, c.u3]
def Code.t (c : Code) : Fin 4 → Bool := ![c.t0, c.t1, c.t2, c.t3]

def bsg (b : Bool) : ℤ := if b then 1 else -1

/-- `k ∈ A`. -/
def inA (a : Bool) (k : Fin 4) : Bool := k == 0 || (a && k == 1)

/-- The sign pattern of a case (`0` off the support). -/
def sgOf (c : Code) : Fin 4 → Fin 4 → ℤ := ![
  fun k => if inA c.a k then 1 else 0,
  fun k => if inA c.a k then 0 else 1,
  fun k => if c.u k then bsg (c.t k) else 0,
  fun k => if c.u k then 0 else bsg (c.t k)]

/-! ## The layout of a sign pattern -/

section Layout
variable (sg : Fin 4 → Fin 4 → ℤ)

/-- The last column of the support of row `r`. -/
def lastOf (r : Fin 4) : Fin 4 :=
  if sg r 3 ≠ 0 then 3 else if sg r 2 ≠ 0 then 2 else if sg r 1 ≠ 0 then 1 else 0

/-- The parameters, row by row: the support columns except the last one. -/
def srcL : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun r =>
    ((List.finRange 4).filter fun k => sg r k ≠ 0 ∧ k ≠ lastOf sg r).map fun k => (r, k)

def src (j : Fin 4) : Fin 4 × Fin 4 := (srcL sg).getD j (0, 0)

def l4 (f : Fin 4 → ℤ) : List ℤ := [f 0, f 1, f 2, f 3]

def S8 : ℤ := 5 * 2 ^ 24

/-- The entries of `Xs(v) = S8 · Y`. -/
def mkE : Fin 4 → Fin 4 → ℤ × List ℤ := fun r k =>
  if sg r k = 0 then (0, [0, 0, 0, 0])
  else if k = lastOf sg r then (sg r k * (2 * S8), l4 fun j => if (src sg j).1 = r then -sg r k else 0)
  else (0, l4 fun j => if src sg j = (r, k) then sg r k else 0)

def hasPar (r : Fin 4) : Bool := (List.finRange 4).any fun j => (src sg j).1 == r

/-- The domain rows: the parameters of a row sum to at most `2 S8`. -/
def mkA : List (List ℤ × ℤ) :=
  ((List.finRange 4).filter (hasPar sg)).map fun r => (l4 fun j => if (src sg j).1 = r then 1 else 0, 2 * S8)

/-- How often `(r, k)` occurs as a parameter. -/
def cnt (r k : Fin 4) : ℤ := (l4 fun j => if src sg j = (r, k) then 1 else 0).sum

/-- Signs in `{-1, 0, 1}`, and every support column except the last is exactly one parameter. -/
def layoutOK : Bool :=
  (List.finRange 4).all fun r => (List.finRange 4).all fun k =>
    decide (sg r k = 0 ∨ sg r k = 1 ∨ sg r k = -1) &&
      decide (cnt sg r k = if sg r k ≠ 0 ∧ k ≠ lastOf sg r then 1 else 0)

end Layout

def C8 : List (Fin 4 → ℤ) := [![0, 0, 1, -1], ![0, 0, 1, 1], ![1, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 4], ![0, 0, 1, -3], ![0, 0, 1, 3], ![0, 0, 2, -2], ![0, 0, 2, 2], ![0, 0, 3, -1], ![0, 0, 3, 1], ![0, 0, 4, 0], ![0, 2, -2, 0], ![0, 2, -1, -1], ![0, 2, -1, 1], ![0, 2, 0, -2], ![0, 2, 0, 2], ![0, 2, 1, -1], ![0, 2, 1, 1], ![0, 2, 2, 0], ![0, 4, 0, 0], ![1, -3, 0, 0], ![1, -1, -2, 0], ![1, -1, -1, -1], ![1, -1, -1, 1], ![1, -1, 0, -2], ![1, -1, 0, 2], ![1, -1, 1, -1], ![1, -1, 1, 1], ![1, -1, 2, 0], ![1, 1, -2, 0], ![1, 1, -1, -1], ![1, 1, -1, 1], ![1, 1, 0, -2], ![1, 1, 0, 2], ![1, 1, 1, -1], ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 3, 0, 0], ![2, -2, 0, 0], ![2, 0, -2, 0], ![2, 0, -1, -1], ![2, 0, -1, 1], ![2, 0, 0, -2], ![2, 0, 0, 2], ![2, 0, 1, -1], ![2, 0, 1, 1], ![2, 0, 2, 0], ![2, 2, 0, 0], ![3, -1, 0, 0], ![3, 1, 0, 0], ![4, 0, 0, 0]]

def th8 : ℤ := S8 ^ 4 * 81 / 25
def lo8 : List ℤ := [0, 0, 0, 0]
def hi8 : List ℤ := [2 * S8, 2 * S8, 2 * S8, 2 * S8]

/-- The box problem of a case agrees with its layout. -/
def matchB (c : Code) (p : Prob) : Bool :=
  layoutOK (sgOf c) &&
    ((List.finRange 4).all fun r => (List.finRange 4).all fun k => p.E r k == mkE (sgOf c) r k) &&
    p.A == mkA (sgOf c) && p.bnd == 4 * S8 && p.th == th8

/-- A case is solved: its box problem is well formed and closed by a checked tree. -/
def Solved8 (c : Code) : Prop :=
  ∃ p : Prob, ∃ T : List Tag, p.C = C8 ∧ matchB c p = true ∧ wfB p 4 = true ∧ run p lo8 hi8 T = true

/-! ## Realising a frame -/

lemma l4_dot (f : Fin 4 → ℤ) (x0 x1 x2 x3 : ℝ) :
    dotR (l4 f) [x0, x1, x2, x3] = f 0 * x0 + f 1 * x1 + f 2 * x2 + f 3 * x3 := by
  simp [dotR, dotRR, l4]; ring

lemma row_split (q : Fin 4 × Fin 4) (r : Fin 4) (g : Fin 4 × Fin 4 → ℝ) :
    (if q.1 = r then g q else 0) = ∑ k : Fin 4, (if q = (r, k) then (1 : ℝ) else 0) * g (r, k) := by
  obtain ⟨a, b⟩ := q
  by_cases h : a = r
  · subst h; simp [Prod.ext_iff, Finset.sum_ite_eq]
  · simp [Prod.ext_iff, h]

lemma ite_pt (Y : Matrix (Fin 4) (Fin 4) ℝ) (q p : Fin 4 × Fin 4) (a : ℤ) :
    ((if q = p then a else 0 : ℤ) : ℝ) * (S8 * |Y q.1 q.2|) =
      (if q = p then (1 : ℝ) else 0) * (a * (S8 * |Y p.1 p.2|)) := by
  split_ifs with h <;> simp [h]

/-- The frame `Y` has the sign pattern `sg`. -/
def Matches (sg : Fin 4 → Fin 4 → ℤ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ r k, sg r k = 0 → Y r k = 0) ∧ ∀ r k, 0 ≤ (sg r k : ℝ) * Y r k

/-- The parameter vector of `Y`. -/
noncomputable def parOf (sg : Fin 4 → Fin 4 → ℤ) (Y : Matrix (Fin 4) (Fin 4) ℝ) : List ℝ :=
  [S8 * |Y (src sg 0).1 (src sg 0).2|, S8 * |Y (src sg 1).1 (src sg 1).2|,
    S8 * |Y (src sg 2).1 (src sg 2).2|, S8 * |Y (src sg 3).1 (src sg 3).2|]

theorem realise {sg : Fin 4 → Fin 4 → ℤ} (hok : layoutOK sg = true) {Y : Matrix (Fin 4) (Fin 4) ℝ}
    (hm : Matches sg Y) (h1 : ∀ r, ∑ k, |Y r k| = 2) :
    (XR (castE (mkE sg)) (parOf sg Y) = (S8 : ℝ) • Y) ∧
      boxR (lo8.map Int.cast) (hi8.map Int.cast) (parOf sg Y) ∧
      ∀ ab ∈ mkA sg, dotR ab.1 (parOf sg Y) ≤ ab.2 := by
  simp only [layoutOK, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  have hS : (0 : ℝ) < S8 := by norm_num [S8]
  -- |Y r k| = sg r k * Y r k
  have habs : ∀ r k, |Y r k| = sg r k * Y r k := fun r k => by
    rcases (hok r k).1 with h | h | h
    · rw [hm.1 r k h, h]; simp
    · have := hm.2 r k; rw [h] at this ⊢
      simp only [Int.cast_one, one_mul] at this ⊢; exact abs_of_nonneg this
    · have := hm.2 r k; rw [h] at this ⊢
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at this ⊢; exact abs_of_nonpos (by linarith)
  have hsq : ∀ r k, sg r k ≠ 0 → (sg r k : ℝ) * sg r k = 1 := fun r k h => by
    rcases (hok r k).1 with h' | h' | h' <;> simp [h'] at h ⊢
  have hcnt : ∀ r k, ((cnt sg r k : ℤ) : ℝ) = ∑ j : Fin 4, if src sg j = (r, k) then (1 : ℝ) else 0 := by
    intro r k; simp only [cnt, l4, List.sum_cons, List.sum_nil, Fin.sum_univ_four]; push_cast; ring
  -- the row sums of the parameters
  have hrow : ∀ r, (∑ j : Fin 4, if (src sg j).1 = r then |Y (src sg j).1 (src sg j).2| else 0) =
      2 - |Y r (lastOf sg r)| := by
    intro r
    have e1 : ∀ j : Fin 4, (if (src sg j).1 = r then |Y (src sg j).1 (src sg j).2| else 0) =
        ∑ k : Fin 4, (if src sg j = (r, k) then (1 : ℝ) else 0) * |Y r k| := fun j =>
      row_split (src sg j) r (fun q => |Y q.1 q.2|)
    simp_rw [e1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← hcnt]
    have e2 : ∀ k, ((cnt sg r k : ℤ) : ℝ) * |Y r k| = if k = lastOf sg r then 0 else |Y r k| := by
      intro k
      rw [(hok r k).2]
      by_cases h0 : sg r k = 0
      · rw [hm.1 r k h0]; simp
      · by_cases hl : k = lastOf sg r <;> simp [h0, hl]
    simp_rw [e2]
    have e3 : (∑ k : Fin 4, if k = lastOf sg r then (0 : ℝ) else |Y r k|) =
        ∑ k, |Y r k| - ∑ k : Fin 4, (if k = lastOf sg r then |Y r k| else 0) := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext k; split_ifs <;> simp
    rw [e3, h1 r, Finset.sum_ite_eq']; simp
  have hle : ∀ q : Fin 4 × Fin 4, |Y q.1 q.2| ≤ 2 := fun q => by
    rw [← h1 q.1]
    exact Finset.single_le_sum (f := fun k => |Y q.1 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ _)
  -- the parameter sums as dot products
  have hdot : ∀ r (a : ℤ), dotR (l4 fun j => if (src sg j).1 = r then a else 0) (parOf sg Y) =
      a * S8 * (2 - |Y r (lastOf sg r)|) := by
    intro r a
    rw [parOf, l4_dot, ← hrow r, Fin.sum_univ_four]
    split_ifs <;> push_cast <;> ring
  refine ⟨?_, ?_, ?_⟩
  · ext r k
    show ((mkE sg r k).1 : ℝ) + dotR (mkE sg r k).2 (parOf sg Y) = (S8 : ℝ) * Y r k
    by_cases h0 : sg r k = 0
    · rw [show mkE sg r k = (0, [0, 0, 0, 0]) by simp [mkE, h0], hm.1 r k h0]
      simp [dotR, dotRR, parOf]
    by_cases hl : k = lastOf sg r
    · subst hl
      rw [show mkE sg r (lastOf sg r) = (sg r (lastOf sg r) * (2 * S8),
          l4 fun j => if (src sg j).1 = r then -sg r (lastOf sg r) else 0) by simp [mkE, h0], hdot]
      have hh := habs r (lastOf sg r)
      have hq := hsq r (lastOf sg r) h0
      push_cast
      rw [hh]
      linear_combination (S8 : ℝ) * Y r (lastOf sg r) * hq
    · rw [show mkE sg r k = (0, l4 fun j => if src sg j = (r, k) then sg r k else 0) by simp [mkE, h0, hl]]
      have e : dotR (l4 fun j => if src sg j = (r, k) then sg r k else 0) (parOf sg Y) =
          ((cnt sg r k : ℤ) : ℝ) * (sg r k * (S8 * |Y r k|)) := by
        rw [hcnt, parOf, l4_dot, ite_pt Y (src sg 0) (r, k), ite_pt Y (src sg 1) (r, k),
          ite_pt Y (src sg 2) (r, k), ite_pt Y (src sg 3) (r, k), Fin.sum_univ_four]
        ring
      rw [e, (hok r k).2, if_pos ⟨h0, hl⟩, habs]
      push_cast
      linear_combination (S8 : ℝ) * Y r k * hsq r k h0
  · simp only [lo8, hi8, parOf, List.map_cons, List.map_nil, boxR, Int.cast_zero]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      first
      | exact mul_nonneg hS.le (abs_nonneg _)
      | nlinarith [hle (src sg 0), hle (src sg 1), hle (src sg 2), hle (src sg 3)]
  · intro ab hab
    simp only [mkA, List.mem_map, List.mem_filter] at hab
    obtain ⟨r, -, rfl⟩ := hab
    have := hdot r 1
    push_cast at this ⊢
    rw [this]; nlinarith [abs_nonneg (Y r (lastOf sg r))]

/-- The conditions used from an admissible frame: rows of norm `2`, and `‖cY‖₁ ≥ 4` for the test
vectors (`c/2 ∈ Γ₈`). -/
def Good8 (Y : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ r, ∑ k, |Y r k| = 2) ∧ ∀ c ∈ C8, (4 : ℝ) ≤ ∑ k, |∑ r, (c r : ℝ) * Y r k|

/-- **A solved case closes its frames** (Lemma D1-closed and the bisection argument, stratum 8). -/
theorem case_det {c : Code} (hc : Solved8 c) {Y : Matrix (Fin 4) (Fin 4) ℝ} (hG : Good8 Y)
    (hm : Matches (sgOf c) Y) : 81 / 25 < |Y.det| := by
  obtain ⟨p, T, hC, hmt, hwf, hrun⟩ := hc
  simp only [matchB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hmt
  obtain ⟨⟨⟨⟨hok, hE⟩, hA⟩, hb⟩, hth⟩ := hmt
  obtain ⟨hX, hbox, hAr⟩ := realise hok hm hG.1
  have hEf : p.E = mkE (sgOf c) := funext fun r => funext fun k => hE r k
  have hS : (0 : ℝ) < S8 := by norm_num [S8]
  have hXs : Xs p (parOf (sgOf c) Y) = (S8 : ℝ) • Y := by rw [Xs, hEf, hX]
  have hF : Feas p (parOf (sgOf c) Y) := by
    refine ⟨fun ab hab => hAr ab (hA ▸ hab), fun v hv => ?_⟩
    rw [hC] at hv
    rw [hXs, hb]
    have := hG.2 v hv
    have e : ∀ k, |∑ r, (v r : ℝ) * ((S8 : ℝ) • Y) r k| = S8 * |∑ r, (v r : ℝ) * Y r k| := fun k => by
      rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS]; congr 1
      simp only [Finset.mul_sum]; congr 1; ext r; rw [Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [e, ← Finset.mul_sum]
    push_cast; nlinarith
  have := run_sound hwf hrun (by rfl) (by rfl) _ (by simp [parOf]) hbox hF
  rw [hXs, det_smul, Fintype.card_fin, abs_mul, hth] at this
  have h4 : |(S8 : ℝ) ^ 4| = (S8 : ℝ) ^ 4 := abs_of_pos (by positivity)
  rw [h4] at this
  have : ((th8 : ℤ) : ℝ) = (S8 : ℝ) ^ 4 * (81 / 25) := by norm_num [th8, S8]
  nlinarith [pow_pos hS 4]

end BoxSearch
