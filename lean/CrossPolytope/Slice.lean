import CrossPolytope.Minkowski
import CrossPolytope.LayersData

/-!
# The central slice of `2C₄` (paper Lemma B-section)

We parametrise the hyperplane `H = {x₁ + x₂ + x₃ + x₄ = 0}` by `φ(y) = (y₁, y₂, y₃, −y₁−y₂−y₃)` and show that
`S = {y ∈ ℝ³ | ‖φ(y)‖ < 2}` has volume at least `10/3` (it is exactly `10/3`, i.e. `20/3` in `H`). `S` contains
20 pairwise disjoint open simplices `conv(0, w₁, w₂, w₃)` with `‖φ(w_j)‖ = 2` and `|det(w₁, w₂, w₃)| = 1`
(`LayersData.lean`, checked by `decide +kernel`), and the open standard simplex has volume at least `1/6`, since
eight of its reflections cover the open `ℓ¹` ball of volume `4/3` up to the coordinate planes.

The cylinder `{x | |σ·x| < 2, ‖x − (σ·x/4)σ‖ < 2}` is the image of `(−2, 2) × S` under a linear map of
determinant `±1`, so its volume is at least `40/3`.
-/

open Matrix MeasureTheory Module

namespace CrossPolytope

/-- `ℝ³`. -/
abbrev V3 := Fin 3 → ℝ

/-- `φ(y) = (y₁, y₂, y₃, −y₁−y₂−y₃)`. -/
def phi (y : V3) : V := ![y 0, y 1, y 2, -(y 0 + y 1 + y 2)]

/-- The central slice, in the coordinates `y`. -/
def slice : Set V3 := {y | l1 (phi y) < 2}

/-- The open standard simplex. -/
def openSimplex : Set V3 := {a | (∀ i, 0 < a i) ∧ ∑ i, a i < 1}

/-! ## The certificate -/

/-- `‖φ(v)‖` for an integer vector. -/
def l1phiZ (v : Fin 3 → ℤ) : ℤ := |v 0| + |v 1| + |v 2| + |v 0 + v 1 + v 2|

/-- The product of two integer 3×3 matrices, written out. -/
def mul3 (A C : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j => A i 0 * C 0 j + A i 1 * C 1 j + A i 2 * C 2 j

lemma mul3_eq (A C : Matrix (Fin 3) (Fin 3) ℤ) : mul3 A C = A * C := by
  ext i j; simp [mul3, Matrix.mul_apply, Fin.sum_univ_three]

/-- `Mᵀ h`. -/
def tmv3 (M : Matrix (Fin 3) (Fin 3) ℤ) (h : Fin 3 → ℤ) (j : Fin 3) : ℤ := M 0 j * h 0 + M 1 j * h 1 + M 2 j * h 2

def simpOK (k : Fin 20) : Bool :=
  decide (mul3 (simpN k) (simpM k) = 1) && decide (mul3 (simpM k) (simpN k) = 1) &&
    decide (∀ j, l1phiZ (fun r => simpM k r j) = 2)

def sepOK (k l : Fin 20) : Bool :=
  decide (∀ j, 0 ≤ tmv3 (simpM k) (sepH k l) j) && decide (∃ j, 0 < tmv3 (simpM k) (sepH k l) j) &&
    decide (∀ j, tmv3 (simpM l) (sepH k l) j ≤ 0) && decide (∃ j, tmv3 (simpM l) (sepH k l) j < 0)

theorem slice_cert : (∀ k, simpOK k = true) ∧ ∀ k l : Fin 20, k < l → sepOK k l = true := by
  decide +kernel

/-! ## The simplices lie in the slice and are disjoint -/

/-- The matrices over `ℝ`. -/
def simpMR (k : Fin 20) : Matrix (Fin 3) (Fin 3) ℝ := (simpM k).map (Int.cast : ℤ → ℝ)
def simpNR (k : Fin 20) : Matrix (Fin 3) (Fin 3) ℝ := (simpN k).map (Int.cast : ℤ → ℝ)

lemma simpMN (k : Fin 20) : simpMR k * simpNR k = 1 ∧ simpNR k * simpMR k = 1 := by
  have h := slice_cert.1 k
  simp only [simpOK, Bool.and_eq_true, decide_eq_true_eq, mul3_eq] at h
  refine ⟨?_, ?_⟩
  · have e := congrArg (fun A => A.map (Int.castRingHom ℝ)) h.1.2
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
    exact e
  · have e := congrArg (fun A => A.map (Int.castRingHom ℝ)) h.1.1
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
    exact e

lemma abs_det_simpNR (k : Fin 20) : |(simpNR k).det| = 1 := by
  have h := slice_cert.1 k
  simp only [simpOK, Bool.and_eq_true, decide_eq_true_eq, mul3_eq] at h
  have hd : (simpN k).det * (simpM k).det = 1 := by rw [← det_mul, h.1.1, det_one]
  have : (simpNR k).det = ((simpN k).det : ℝ) := by
    rw [simpNR, Int.cast_det]
  rw [this]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h1 | h1 <;> rw [h1] <;> norm_num

lemma l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → V) : l1 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, l1 (f j) := by
  unfold l1
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_apply]
  exact Finset.abs_sum_le_sum_abs _ _

lemma phi_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (a : V3) :
    phi (M *ᵥ a) = ∑ j, a j • phi (fun r => M r j) := by
  funext i
  fin_cases i <;> simp [phi, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma l1_phi_col (k : Fin 20) (j : Fin 3) : l1 (phi (fun r => simpMR k r j)) = 2 := by
  have h := slice_cert.1 k
  simp only [simpOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2 j
  simp only [l1phiZ] at h2
  have : l1 (phi (fun r => simpMR k r j)) = ((|simpM k 0 j| + |simpM k 1 j| + |simpM k 2 j| +
      |simpM k 0 j + simpM k 1 j + simpM k 2 j| : ℤ) : ℝ) := by
    simp [l1, phi, simpMR, Fin.sum_univ_four]
    rw [← abs_neg]; ring_nf
  rw [this, h2]; norm_num

/-- The simplex `k` lies in the slice. -/
lemma simp_sub_slice (k : Fin 20) {a : V3} (ha : a ∈ openSimplex) : simpMR k *ᵥ a ∈ slice := by
  change l1 _ < 2
  rw [phi_mulVec]
  calc l1 (∑ j, a j • phi (fun r => simpMR k r j)) ≤ ∑ j, l1 (a j • phi (fun r => simpMR k r j)) := l1_sum_le _ _
    _ = ∑ j, a j * 2 := Finset.sum_congr rfl fun j _ => by rw [l1_smul, l1_phi_col, abs_of_pos (ha.1 j)]
    _ < 2 := by rw [← Finset.sum_mul]; nlinarith [ha.2]

/-- The pieces, as preimages. -/
def piece (k : Fin 20) : Set V3 := {y | simpNR k *ᵥ y ∈ openSimplex}

lemma piece_sub (k : Fin 20) : piece k ⊆ slice := fun y hy => by
  have := simp_sub_slice k hy
  rwa [mulVec_mulVec, (simpMN k).1, one_mulVec] at this

lemma pos_of_coeffs {g : Fin 3 → ℤ} {a : V3} (ha : ∀ i, 0 < a i) (h0 : ∀ j, 0 ≤ g j) (h1 : ∃ j, 0 < g j) :
    0 < ∑ j, (g j : ℝ) * a j := by
  obtain ⟨j, hj⟩ := h1
  exact Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast h0 i) (ha i).le)
    ⟨j, Finset.mem_univ _, mul_pos (by exact_mod_cast hj) (ha j)⟩

/-- `h · (M a) = (Mᵀ h) · a`. -/
lemma dot_mulVec (k : Fin 20) (h : Fin 3 → ℤ) (a : V3) :
    ∑ r, (h r : ℝ) * (simpMR k *ᵥ a) r = ∑ j, (tmv3 (simpM k) h j : ℝ) * a j := by
  simp [simpMR, tmv3, mulVec, dotProduct, Fin.sum_univ_three]; ring

lemma piece_eq (k : Fin 20) {y : V3} (hy : y ∈ piece k) : y = simpMR k *ᵥ (simpNR k *ᵥ y) := by
  rw [mulVec_mulVec, (simpMN k).1, one_mulVec]

lemma piece_disjoint {k l : Fin 20} (hkl : k < l) : Disjoint (piece k) (piece l) := by
  rw [Set.disjoint_left]
  intro y hk hl
  have h := slice_cert.2 k l hkl
  simp only [sepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have p1 := pos_of_coeffs hk.1 h1 h2
  have p2 := pos_of_coeffs hl.1 (g := fun j => -tmv3 (simpM l) (sepH k l) j) (fun j => by linarith [h3 j])
    (by obtain ⟨j, hj⟩ := h4; exact ⟨j, by linarith⟩)
  rw [← dot_mulVec, ← piece_eq k hk] at p1
  have e2 := dot_mulVec l (sepH k l) (simpNR l *ᵥ y)
  rw [← piece_eq l hl] at e2
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at p2
  linarith

/-! ## Volumes -/

lemma isOpen_openSimplex : IsOpen openSimplex := by
  have : openSimplex = (⋂ i, {a : V3 | 0 < a i}) ∩ {a | ∑ i, a i < 1} := by
    ext a; simp [openSimplex]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (by fun_prop) continuous_const)

lemma measurableSet_piece (k : Fin 20) : MeasurableSet (piece k) :=
  (isOpen_openSimplex.preimage (Matrix.mulVecLin (simpNR k)).continuous_of_finiteDimensional).measurableSet

lemma volume_piece (k : Fin 20) : volume (piece k) = volume openSimplex := by
  have hd : LinearMap.det (Matrix.mulVecLin (simpNR k)) ≠ 0 := by
    rw [Matrix.det_mulVecLin]; intro h; have := abs_det_simpNR k; rw [h] at this; simp at this
  have := Measure.addHaar_preimage_linearMap volume hd openSimplex
  rw [Matrix.det_mulVecLin, abs_inv, abs_det_simpNR, inv_one, ENNReal.ofReal_one, one_mul] at this
  exact this

/-- The open `ℓ¹` ball of radius `1` in `ℝ³` has volume `4/3`. -/
lemma volume_l1_ball3 : volume {y : V3 | ∑ i, |y i| < 1} = ENNReal.ofReal (4 / 3) := by
  have h := volume_sum_rpow_lt (ι := Fin 3) (p := 1) le_rfl 1
  have hs : {x : V3 | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) < 1} = {y : V3 | ∑ i, |y i| < 1} := by
    ext x; simp
  rw [hs] at h
  rw [h]
  have g2 : Real.Gamma (1 / 1 + 1) = 1 := by norm_num
  have g4 : Real.Gamma ((Fintype.card (Fin 3) : ℝ) / 1 + 1) = 6 := by
    have : ((Fintype.card (Fin 3) : ℝ) / 1 + 1) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  rw [g2, g4, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The reflection by the signs `b`. -/
def refl3 (b : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i => if b i then -1 else 1

lemma volume_refl_preimage (b : Fin 3 → Bool) :
    volume {y : V3 | refl3 b *ᵥ y ∈ openSimplex} = volume openSimplex := by
  have habs : |(refl3 b).det| = 1 := by
    rw [refl3, det_diagonal, Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp
  have hd : LinearMap.det (Matrix.mulVecLin (refl3 b)) ≠ 0 := by
    rw [Matrix.det_mulVecLin]; intro h; rw [h] at habs; simp at habs
  have := Measure.addHaar_preimage_linearMap volume hd openSimplex
  rw [Matrix.det_mulVecLin, abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul] at this
  exact this

lemma volume_coord_zero (i : Fin 3) : volume {y : V3 | y i = 0} = 0 := by
  have : {y : V3 | y i = 0} = ((LinearMap.ker (LinearMap.proj i : V3 →ₗ[ℝ] ℝ) : Submodule ℝ V3) : Set V3) := by
    ext y; simp
  rw [this]
  refine Measure.addHaar_submodule volume _ fun h => ?_
  have : (Pi.single i 1 : V3) ∈ LinearMap.ker (LinearMap.proj i : V3 →ₗ[ℝ] ℝ) := by rw [h]; trivial
  simp at this

/-- The open standard simplex has volume at least `1/6`. -/
lemma volume_openSimplex : ENNReal.ofReal (1 / 6) ≤ volume openSimplex := by
  have hcov : {y : V3 | ∑ i, |y i| < 1} ⊆
      (⋃ b : Fin 3 → Bool, {y : V3 | refl3 b *ᵥ y ∈ openSimplex}) ∪ ⋃ i, {y : V3 | y i = 0} := by
    intro y hy
    by_cases h0 : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := h0; exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h0
      refine Or.inl (Set.mem_iUnion.2 ⟨fun i => decide (y i < 0), ?_⟩)
      have hc : ∀ i, (refl3 (fun i => decide (y i < 0)) *ᵥ y) i = |y i| := fun i => by
        simp only [refl3, mulVec_diagonal]
        by_cases h : y i < 0
        · simp [h, abs_of_neg h]
        · simp [h, abs_of_nonneg (not_lt.1 h)]
      refine ⟨fun i => ?_, ?_⟩
      · rw [hc]; exact abs_pos.2 (h0 i)
      · simp only [hc]; exact hy
  have h1 := (measure_mono (μ := volume) hcov).trans ((measure_union_le _ _).trans
    (add_le_add (measure_iUnion_fintype_le volume _) (measure_iUnion_fintype_le volume _)))
  simp only [volume_refl_preimage, volume_coord_zero, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero, volume_l1_ball3] at h1
  rw [mul_comm] at h1
  have := ENNReal.div_le_of_le_mul h1
  rwa [show ((2 ^ 3 : ℕ) : ENNReal) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num),
    show (4 / 3 / 8 : ℝ) = 1 / 6 by norm_num] at this

lemma isOpen_slice : IsOpen slice := by
  refine isOpen_lt ?_ continuous_const
  unfold l1 phi
  refine continuous_finsetSum _ fun i _ => continuous_abs.comp ?_
  fin_cases i <;> simp <;> fun_prop

/-- **Lemma B-section** (lower bound): the slice has volume at least `10/3`. -/
theorem volume_slice : ENNReal.ofReal (10 / 3) ≤ volume slice := by
  have hU : volume (⋃ k, piece k) = ∑ k, volume (piece k) := by
    rw [measure_iUnion (fun k l hkl => ?_) measurableSet_piece, tsum_fintype]
    rcases lt_or_gt_of_ne hkl with h | h
    · exact piece_disjoint h
    · exact (piece_disjoint h).symm
  have h1 := measure_mono (μ := volume) (Set.iUnion_subset piece_sub)
  rw [hU] at h1
  simp only [volume_piece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine le_trans ?_ h1
  calc ENNReal.ofReal (10 / 3) = (20 : ENNReal) * ENNReal.ofReal (1 / 6) := by
        rw [show (20 : ENNReal) = ENNReal.ofReal 20 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := by
        rw [show (20 : ENNReal) = ((20 : ℕ) : ENNReal) by norm_num]
        exact mul_le_mul_right volume_openSimplex _

end CrossPolytope
