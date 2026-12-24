import CrossPolytope.MassSound
import CrossPolytope.D2Problems
import CrossPolytope.Exclusions
import CrossPolytope.Axis

/-!
# From frames to mass-box searches (paper v1n §5.6)

Shared by strata 9, 10, 17: the tests `c ∈ p Γ` from admissibility (`passes_of_frame`), the moves of the hand
reductions (row and column signed permutations) with their effect on rows, tests and `|det|`, and the initial
box `initBox` (`inv_initBox`).
-/

open Matrix MassBox

namespace CrossPolytope

/-- A test vector as a function. -/
def toV (c : List ℤ) : Fin 4 → ℤ := fun r => c.getD r 0

/-- The test value `‖c Y‖₁`. -/
noncomputable def tv (c : Fin 4 → ℤ) (Y : Mat) : ℝ := ∑ k : Fin 4, |∑ r : Fin 4, (c r : ℝ) * Y r k|

/-- Rows of norm `2` and the tests `T` with bound `2p`. -/
def GoodT (T : List (List ℤ)) (p : ℝ) (Y : Mat) : Prop :=
  (∀ r, ∑ k, |Y r k| = 2) ∧ ∀ c ∈ T, 2 * p ≤ tv (toV c) Y

/-- **Tests from admissibility**: `c/p ∈ Γ_s \ {0}` gives `‖c Y‖ ≥ 2p`. -/
theorem passes_of_frame {B Y : Mat} {s : Fin 39} (hB : Admissible B) (hY : IsFrame B Y)
    (he : frameLat B Y = stratumLat s) {c : Fin 4 → ℤ} (hm : memOK s c = true) (h0 : c ≠ 0) :
    2 * (stP s : ℝ) ≤ tv c Y := by
  have hp : (0 : ℝ) < stP s := by exact_mod_cast (strata_cert s).1
  have hv : (stP s : ℝ)⁻¹ • toR c ∈ frameLat B Y := by rw [he]; exact memOK_sound hm
  have hne : (stP s : ℝ)⁻¹ • toR c ≠ 0 :=
    smul_ne_zero (inv_ne_zero hp.ne') fun h => h0 (toR_injective (h.trans toR_zero.symm))
  have := hB.two_le hv (vecMul_ne_zero hY.1 hne)
  have e : l1 (((stP s : ℝ)⁻¹ • toR c) ᵥ* Y) = (stP s : ℝ)⁻¹ * tv c Y := by
    rw [l1, tv, Finset.mul_sum]; congr 1; ext k
    have : (((stP s : ℝ)⁻¹ • toR c) ᵥ* Y) k = (stP s : ℝ)⁻¹ * ∑ r, (c r : ℝ) * Y r k := by
      simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, toR]
      congr 1; ext r; ring
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  rw [e, inv_mul_eq_div, le_div_iff₀ hp] at this
  linarith

/-! ## Moves -/

/-- Column move: `Y' r k = e k · Y r (σ k)` with `e k = ±1`. -/
def colMove (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℝ) (Y : Mat) : Mat := fun r k => e k * Y r (σ k)

lemma colMove_good {T : List (List ℤ)} {p : ℝ} {Y : Mat} (h : GoodT T p Y) (σ : Equiv.Perm (Fin 4))
    {e : Fin 4 → ℝ} (he : ∀ k, |e k| = 1) : GoodT T p (colMove σ e Y) := by
  refine ⟨fun r => ?_, fun c hc => ?_⟩
  · simp only [colMove, abs_mul, he, one_mul]
    rw [Equiv.sum_comp σ (fun k => |Y r k|)]; exact h.1 r
  · have := h.2 c hc
    have e2 : tv (toV c) (colMove σ e Y) = tv (toV c) Y := by
      unfold tv colMove
      have : ∀ k, |∑ r, ((toV c) r : ℝ) * (e k * Y r (σ k))| = |∑ r, ((toV c) r : ℝ) * Y r (σ k)| := by
        intro k
        rw [show ∑ r, ((toV c) r : ℝ) * (e k * Y r (σ k)) = e k * ∑ r, ((toV c) r : ℝ) * Y r (σ k) by
          rw [Finset.mul_sum]; congr 1; ext r; ring, abs_mul, he, one_mul]
      simp only [this]
      exact Equiv.sum_comp σ (fun k => |∑ r, ((toV c) r : ℝ) * Y r k|)
    rw [e2]; exact this

lemma colMove_det (σ : Equiv.Perm (Fin 4)) {e : Fin 4 → ℝ} (he : ∀ k, |e k| = 1) (Y : Mat) :
    |(colMove σ e Y).det| = |Y.det| := by
  have : colMove σ e Y = Y.submatrix id σ * diagonal (fun k => e k) := by
    ext r k; simp [colMove, mul_diagonal, mul_comm]
  rw [this, det_mul, det_diagonal, det_permute', abs_mul, abs_mul, Finset.abs_prod]
  simp only [he, Finset.prod_const_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Row move: `Y' r k = g r · Y (π r) k` with `g r = ±1`. -/
def rowMove (π : Equiv.Perm (Fin 4)) (g : Fin 4 → ℤ) (Y : Mat) : Mat := fun r k => (g r : ℝ) * Y (π r) k

/-- The test `c` on the moved matrix is the test `c'` on `Y`, `c' (π r) = g r · c r`. -/
def rowTest (π : Equiv.Perm (Fin 4)) (g : Fin 4 → ℤ) (c : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun r' => g (π.symm r') * c (π.symm r')

/-- The tests are closed under the row move, up to sign. -/
def closedRow (T : List (List ℤ)) (π : Equiv.Perm (Fin 4)) (g : Fin 4 → ℤ) : Bool :=
  T.all fun c => T.any fun d => decide (rowTest π g (toV c) = toV d) || decide (rowTest π g (toV c) = -toV d)

lemma tv_neg (c : Fin 4 → ℤ) (Y : Mat) : tv (-c) Y = tv c Y := by
  unfold tv; congr 1; ext k
  rw [← abs_neg, ← Finset.sum_neg_distrib]; congr 2; ext r; simp only [Pi.neg_apply, Int.cast_neg]; ring

lemma tv_row (π : Equiv.Perm (Fin 4)) (g : Fin 4 → ℤ) (c : Fin 4 → ℤ) (Y : Mat) :
    tv c (rowMove π g Y) = tv (rowTest π g c) Y := by
  unfold tv rowMove rowTest; congr 1; ext k; congr 1
  symm
  rw [← Equiv.sum_comp π (fun r => ((g (π.symm r) * c (π.symm r) : ℤ) : ℝ) * Y r k)]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast; ring

lemma rowMove_good {T : List (List ℤ)} {p : ℝ} {Y : Mat} (h : GoodT T p Y) {π : Equiv.Perm (Fin 4)}
    {g : Fin 4 → ℤ} (hg : ∀ r, |(g r : ℝ)| = 1) (hc : closedRow T π g = true) : GoodT T p (rowMove π g Y) := by
  refine ⟨fun r => ?_, fun c hc' => ?_⟩
  · simp only [rowMove, abs_mul, hg, one_mul]; exact h.1 (π r)
  · simp only [closedRow, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨d, hd, e⟩ := hc c hc'
    rw [tv_row]
    rcases e with e | e
    · rw [e]; exact h.2 d hd
    · rw [e, tv_neg]; exact h.2 d hd

lemma rowMove_det (π : Equiv.Perm (Fin 4)) {g : Fin 4 → ℤ} (hg : ∀ r, |(g r : ℝ)| = 1) (Y : Mat) :
    |(rowMove π g Y).det| = |Y.det| := by
  have : rowMove π g Y = diagonal (fun r => (g r : ℝ)) * Y.submatrix π id := by
    ext r k; simp [rowMove, diagonal_mul]
  rw [this, det_mul, det_diagonal, det_permute, abs_mul, abs_mul, Finset.abs_prod]
  simp only [hg, Finset.prod_const_one, one_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-! ## Counting and masks -/

def cnt (u : Fin 4 → Bool) : ℕ := (u 0).toNat + (u 1).toNat + (u 2).toNat + (u 3).toNat

theorem cnt_flip : ∀ u v : Fin 4 → Bool, (∀ k, v k = true → u k = false) → 3 ≤ cnt u → cnt v ≤ 2 := by
  decide

def mask (u : Fin 4 → Bool) : ℕ :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) + (if u 2 then 4 else 0) + (if u 3 then 8 else 0)

theorem mask_bit : ∀ (u : Fin 4 → Bool) (j : Fin 4), (mask u).testBit j = u j := by decide

theorem cnt_pos : ∀ u : Fin 4 → Bool, (∃ k, u k = true) → 1 ≤ cnt u := by decide

/-! ## The initial box -/

/-- The kernel-checkable description of `initBox S`. -/
def initOK (S : List ℕ) : Bool :=
  (List.range 64).all fun i => g (initBox S) i ==
    if (i % 16) &&& S.getD (i / 16 % 4) 0 = S.getD (i / 16 % 4) 0 then NN else 0

lemma M_full {X : Mat} {S : List ℕ} (hX : ∀ r, ∑ j, |X r j| = 2) (hp : SuppOK S X) (r : Fin 4) {A : ℕ}
    (hA : A &&& S.getD r 0 = S.getD r 0) : M X r A = 2 := by
  rw [M, ← hX r]; refine Finset.sum_congr rfl fun j _ => ?_
  cases hb : A.testBit j
  · have : (S.getD r 0).testBit j = false := by
      have := congrArg (fun x => Nat.testBit x j) hA
      simp only [Nat.testBit_land, hb, Bool.false_and] at this
      exact this.symm
    simp [hp r j this]
  · simp

/-- The initial box holds every frame with rows of norm 2 that vanishes outside the supports `S`. -/
lemma inv_initBox {X : Mat} {S : List ℕ} (hS : initOK S = true) (hX : ∀ r, ∑ j, |X r j| = 2)
    (hp : SuppOK S X) : ∀ i < 64, 0 ≤ g (initBox S) i ∧ (g (initBox S) i : ℝ) ≤ 4194304 * Mi X i := by
  intro i hi
  simp only [initOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hS
  rw [hS i hi]
  split_ifs with hA
  · refine ⟨by unfold NN; norm_num, ?_⟩
    rw [Mi, M_full hX hp _ hA]; unfold NN; norm_num
  · exact ⟨le_rfl, by simp only [Int.cast_zero]; exact mul_nonneg (by norm_num) (M_nonneg X _ _)⟩

end CrossPolytope
