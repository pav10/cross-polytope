import CrossPolytope.Minkowski

/-!
# Frames (paper §4, Lemma frame)

A *frame* of an admissible lattice `Λ = ℤ⁴ B` is an invertible matrix `X` whose rows are minimal vectors.
Its *frame lattice* is `Γ = Λ X⁻¹ = {c | cX ∈ Λ}`, which contains `ℤ⁴`, and its *index* is
`p = |det X| / det Λ`. A frame is *maximal* if `|det X|` is the largest among all frames.

Lemma frame:
1. `Γ` contains no `c` with `0 < ‖c‖ < 1`, and `cX` is a minimal vector for every `c ∈ Γ` with `‖c‖ = 1`;
2. `p ≤ 24`;
3. if `X` is maximal, every minimal vector `cX` satisfies `c ∈ [-1, 1]⁴` and `‖c‖ ≥ 1`;
4. if `X` is maximal, `|det C| ≤ 1` for every matrix `C` whose rows are frame coordinates of minimal vectors.

We also prove the bound `#{minimal vectors} ≤ 49⁴` of paper §5 (selection), and that minimal vectors are
finite in number, so that maximal frames exist as soon as a frame exists.
-/

open Matrix

namespace CrossPolytope

/-- `X` is a frame of `ℤ⁴ B`: an invertible matrix whose rows are minimal vectors. -/
def IsFrame (B X : Mat) : Prop := X.det ≠ 0 ∧ ∀ i, X i ∈ minVecs B

/-- `X` is a maximal frame: `|det X|` is the largest among all frames. -/
def IsMaxFrame (B X : Mat) : Prop := IsFrame B X ∧ ∀ Y, IsFrame B Y → |Y.det| ≤ |X.det|

/-- The frame lattice `Γ = Λ X⁻¹ = {c | cX ∈ Λ}`. -/
def frameLat (B X : Mat) : Set V := {c | c ᵥ* X ∈ lat B}

/-- The index `p = |det X| / det Λ` of a frame. -/
noncomputable def index (B X : Mat) : ℝ := |X.det| / |B.det|

/-! ## Auxiliary facts -/

lemma vecMul_eq_sum_rows (c : V) (X : Mat) : c ᵥ* X = ∑ i, c i • X i := by
  funext j; simp [vecMul, dotProduct, Finset.sum_apply]

lemma l1_zero : l1 0 = 0 := by simp [l1]

lemma l1_vecMul_le (c : V) (X : Mat) : l1 (c ᵥ* X) ≤ ∑ i, |c i| * l1 (X i) := by
  rw [vecMul_eq_sum_rows]
  calc l1 (∑ i, c i • X i) ≤ ∑ i, l1 (c i • X i) :=
        Finset.le_sum_of_subadditive l1 l1_zero.le l1_add_le _ _
    _ = ∑ i, |c i| * l1 (X i) := by simp [l1_smul]

lemma isUnit_det {X : Mat} (hX : X.det ≠ 0) : IsUnit X.det := isUnit_iff_ne_zero.2 hX

lemma vecMul_inv_vecMul {X : Mat} (hX : X.det ≠ 0) (v : V) : (v ᵥ* X⁻¹) ᵥ* X = v := by
  rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_det hX), vecMul_one]

lemma vecMul_vecMul_inv {X : Mat} (hX : X.det ≠ 0) (v : V) : (v ᵥ* X) ᵥ* X⁻¹ = v := by
  rw [vecMul_vecMul, mul_nonsing_inv _ (isUnit_det hX), vecMul_one]

lemma vecMul_injective {X : Mat} (hX : X.det ≠ 0) : Function.Injective fun c : V => c ᵥ* X := by
  intro c d h
  have := congrArg (· ᵥ* X⁻¹) h
  simpa [vecMul_vecMul_inv hX] using this

lemma vecMul_ne_zero {X : Mat} (hX : X.det ≠ 0) {c : V} (hc : c ≠ 0) : c ᵥ* X ≠ 0 := by
  intro h
  apply hc
  apply vecMul_injective hX
  simpa using h

lemma toR_vecMul (q : Fin 4 → ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    toR (q ᵥ* M) = toR q ᵥ* M.map (Int.cast : ℤ → ℝ) := by
  funext i; simp [toR, vecMul, dotProduct]

/-- The sum of the absolute values of the entries. -/
def entSum (A : Mat) : ℝ := ∑ j, ∑ k, |A j k|

lemma abs_entry_le_entSum (A : Mat) (j k : Fin 4) : |A j k| ≤ entSum A := by
  unfold entSum
  calc |A j k| ≤ ∑ k', |A j k'| :=
        Finset.single_le_sum (f := fun k' => |A j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ j', ∑ k', |A j' k'| :=
        Finset.single_le_sum (f := fun j' => ∑ k', |A j' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

lemma abs_vecMul_le (v : V) (A : Mat) (i : Fin 4) : |(v ᵥ* A) i| ≤ l1 v * entSum A := by
  calc |(v ᵥ* A) i| = |∑ j, v j * A j i| := rfl
    _ ≤ ∑ j, |v j * A j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |v j| * entSum A := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_entry_le_entSum A j i) (abs_nonneg _)
    _ = l1 v * entSum A := by rw [← Finset.sum_mul]; rfl

/-- The integer box `{-M, …, M}⁴`. -/
def box (M : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M

lemma card_box (M : ℕ) : (box M).card = (2 * M + 1) ^ 4 := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

/-! ## Finiteness of the minimal vectors and existence of maximal frames -/

theorem minVecs_finite {B : Mat} (hB : B.det ≠ 0) : (minVecs B).Finite := by
  set M : ℕ := ⌈2 * entSum B⁻¹⌉₊
  refine ((box M).finite_toSet.image fun q => toR q ᵥ* B).subset ?_
  rintro v ⟨⟨q, rfl⟩, hv⟩
  refine ⟨q, ?_, rfl⟩
  simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
    Finset.coe_Icc, Set.mem_Icc, forall_true_left]
  intro i
  have hq : toR q = (toR q ᵥ* B) ᵥ* B⁻¹ := (vecMul_vecMul_inv hB _).symm
  have h1 : |(q i : ℝ)| ≤ M := by
    have := abs_vecMul_le (toR q ᵥ* B) B⁻¹ i
    rw [← hq, hv] at this
    exact this.trans (Nat.le_ceil _)
  have h2 : |q i| ≤ (M : ℤ) := by exact_mod_cast h1
  exact abs_le.1 h2

theorem frames_finite {B : Mat} (hB : B.det ≠ 0) : {X | IsFrame B X}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => minVecs B) fun _ => minVecs_finite hB).subset ?_
  intro X hX i _
  exact hX.2 i

/-- If a frame exists, then a maximal frame exists. -/
theorem exists_maxFrame {B : Mat} (hB : B.det ≠ 0) (h : ∃ X, IsFrame B X) : ∃ X, IsMaxFrame B X := by
  obtain ⟨X, hX, hmax⟩ := Set.exists_max_image _ (fun X : Mat => |X.det|) (frames_finite hB) h
  exact ⟨X, hX, hmax⟩

/-! ## Lemma frame -/

lemma frame_l1_le {B X : Mat} (hX : IsFrame B X) (c : V) : l1 (c ᵥ* X) ≤ 2 * l1 c := by
  calc l1 (c ᵥ* X) ≤ ∑ i, |c i| * l1 (X i) := l1_vecMul_le c X
    _ = 2 * l1 c := by
      rw [Finset.sum_congr rfl fun i _ => by rw [(hX.2 i).2]]
      unfold l1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Lemma frame (1), first part: `Γ` has no nonzero point with `‖c‖ < 1`. -/
theorem frame_one_le {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {c : V}
    (hc : c ∈ frameLat B X) (h0 : c ≠ 0) : 1 ≤ l1 c := by
  have := hB.two_le hc (vecMul_ne_zero hX.1 h0)
  linarith [frame_l1_le hX c]

/-- Lemma frame (1), second part: `cX` is a minimal vector for every `c ∈ Γ` with `‖c‖ = 1`. -/
theorem frame_minVec {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {c : V}
    (hc : c ∈ frameLat B X) (h1 : l1 c = 1) : c ᵥ* X ∈ minVecs B := by
  have h0 : c ≠ 0 := by rintro rfl; rw [l1_zero] at h1; norm_num at h1
  refine ⟨hc, le_antisymm ?_ (hB.two_le hc (vecMul_ne_zero hX.1 h0))⟩
  linarith [frame_l1_le hX c]

/-- `ℤ⁴ ⊂ Γ` with `X = U B`, `d = det U`, `det X = d det Λ`, and `dΓ ⊂ ℤ⁴`. -/
theorem frame_int {B X : Mat} (hB : B.det ≠ 0) (hX : IsFrame B X) :
    ∃ d : ℤ, d ≠ 0 ∧ X.det = d * B.det ∧
      ∀ c ∈ frameLat B X, ∃ r : Fin 4 → ℤ, (d : ℝ) • c = toR r := by
  obtain ⟨U, hU⟩ := exists_int_mul (B := X) (C := B) fun i => (hX.2 i).1
  have hdet : X.det = (U.det : ℝ) * B.det := by rw [← hU, det_mul, Int.cast_det]
  refine ⟨U.det, ?_, hdet, ?_⟩
  · intro h; apply hX.1; rw [hdet, h]; simp
  · rintro c ⟨q, hq⟩
    have h1 : c ᵥ* U.map (Int.cast : ℤ → ℝ) = toR q := by
      apply vecMul_injective hB
      simp only at hq ⊢
      rw [vecMul_vecMul, hU]
      exact hq.symm
    have hadj : U.adjugate.map (Int.cast : ℤ → ℝ) = (U.map (Int.cast : ℤ → ℝ)).adjugate := by
      simpa using RingHom.map_adjugate (Int.castRingHom ℝ) U
    refine ⟨q ᵥ* U.adjugate, ?_⟩
    rw [toR_vecMul, ← h1, hadj, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, ← Int.cast_det]

/-- The index is `|d|` for the integer `d` of `frame_int`. -/
lemma index_eq {B X : Mat} (hB : B.det ≠ 0) {d : ℤ} (hd : X.det = d * B.det) :
    index B X = |(d : ℝ)| := by
  unfold index
  rw [hd, abs_mul, mul_div_assoc, div_self (abs_ne_zero.2 hB), mul_one]

/-- Lemma frame (2): `p ≤ 24`. -/
theorem index_le_24 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) : index B X ≤ 24 := by
  set A : Mat := (2 : ℝ) • (B * X⁻¹)
  have hdetA : A.det = 16 * (B.det * (X.det)⁻¹) := by
    simp only [A, det_smul, det_mul, det_nonsing_inv, Fintype.card_fin]
    rw [Ring.inverse_eq_inv']; norm_num
  have hA : Admissible A := by
    refine ⟨?_, fun q hq => ?_⟩
    · rw [hdetA]; exact mul_ne_zero (by norm_num) (mul_ne_zero hB.1 (inv_ne_zero hX.1))
    · set c : V := (toR q ᵥ* B) ᵥ* X⁻¹
      have hcX : c ᵥ* X = toR q ᵥ* B := vecMul_inv_vecMul hX.1 _
      have hc0 : c ≠ 0 := by
        intro h
        have h2 := hB.2 q hq
        rw [← hcX, h, zero_vecMul, l1_zero] at h2
        norm_num at h2
      have h1 := frame_one_le hB hX ⟨q, hcX.symm⟩ hc0
      have hqA : toR q ᵥ* A = (2 : ℝ) • c := by
        simp only [A, c, vecMul_smul, vecMul_vecMul]
      rw [hqA, l1_smul]
      norm_num
      linarith
  have h := two_thirds_le_det hA
  rw [hdetA, abs_mul, abs_mul, abs_inv] at h
  have hXp := abs_pos.2 hX.1
  have hBp := abs_pos.2 hB.1
  unfold index
  rw [div_le_iff₀ hBp]
  have : 2 / 3 * |X.det| ≤ |16| * |B.det| := by
    have := mul_le_mul_of_nonneg_right h hXp.le
    rwa [mul_assoc, mul_assoc, inv_mul_cancel₀ hXp.ne', mul_one] at this
  norm_num at this
  linarith

/-- Lemma frame (4): if `X` is maximal, then `|c_i| ≤ 1` for every minimal vector `cX`. -/
theorem maxFrame_coord_le {B X : Mat} (hX : IsMaxFrame B X) {c : V} (hc : c ᵥ* X ∈ minVecs B)
    (i : Fin 4) : |c i| ≤ 1 := by
  by_cases hci : c i = 0
  · simp [hci]
  set Y := X.updateRow i (c ᵥ* X)
  have hY : Y.det = c i * X.det := by
    have := det_updateRow_sum X i c
    rw [← vecMul_eq_sum_rows] at this
    simpa [Y] using this
  have hYf : IsFrame B Y := by
    refine ⟨by rw [hY]; exact mul_ne_zero hci hX.1.1, fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simpa [Y] using hc
    · simpa [Y, updateRow_ne hk] using hX.1.2 k
  have h := hX.2 Y hYf
  rw [hY, abs_mul] at h
  have hXp := abs_pos.2 hX.1.1
  exact le_of_mul_le_mul_right (by simpa using h) hXp

/-- Lemma frame (3): if `X` is maximal, every minimal vector `cX` has `c ∈ [-1, 1]⁴` and `‖c‖ ≥ 1`. -/
theorem maxFrame_coord {B X : Mat} (hX : IsMaxFrame B X) {c : V}
    (hc : c ᵥ* X ∈ minVecs B) : (∀ i, |c i| ≤ 1) ∧ 1 ≤ l1 c := by
  refine ⟨maxFrame_coord_le hX hc, ?_⟩
  have := frame_l1_le hX.1 c
  rw [hc.2] at this
  linarith

/-- Lemma frame (4): if `X` is maximal, `|det C| ≤ 1` whenever the rows of `CX` are minimal vectors. -/
theorem maxFrame_det_le {B X : Mat} (hX : IsMaxFrame B X) {C : Mat} (hC : ∀ i, (C * X) i ∈ minVecs B) :
    |C.det| ≤ 1 := by
  by_cases h0 : C.det = 0
  · simp [h0]
  have h := hX.2 (C * X) ⟨by rw [det_mul]; exact mul_ne_zero h0 hX.1.1, hC⟩
  rw [det_mul, abs_mul] at h
  exact le_of_mul_le_mul_right (by simpa using h) (abs_pos.2 hX.1.1)

/-! ## The bound on the number of minimal vectors (paper §5, selection) -/

/-- If `ℤ⁴ B` has a maximal frame, then it has at most `49⁴` minimal vectors. -/
theorem ncard_minVecs_le {B X : Mat} (hB : Admissible B) (hX : IsMaxFrame B X) :
    (minVecs B).ncard ≤ 49 ^ 4 := by
  obtain ⟨d, hd0, hdX, hdc⟩ := frame_int hB.1 hX.1
  have hd24 : |d| ≤ 24 := by
    have := index_le_24 hB hX.1
    rw [index_eq hB.1 hdX] at this
    exact_mod_cast this
  let g : V → (Fin 4 → ℤ) := fun v i => round ((d : ℝ) * (v ᵥ* X⁻¹) i)
  have hg : ∀ v ∈ minVecs B, toR (g v) = (d : ℝ) • (v ᵥ* X⁻¹) := by
    intro v hv
    have hmem : v ᵥ* X⁻¹ ∈ frameLat B X := by
      show (v ᵥ* X⁻¹) ᵥ* X ∈ lat B
      rw [vecMul_inv_vecMul hX.1.1]; exact hv.1
    obtain ⟨r, hr⟩ := hdc _ hmem
    rw [hr]
    funext i
    have hri : (d : ℝ) * (v ᵥ* X⁻¹) i = r i := congrFun hr i
    simp [toR, g, hri]
  clear_value g
  have hmaps : ∀ v ∈ minVecs B, g v ∈ box 24 := by
    intro v hv
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hc := maxFrame_coord_le hX (c := v ᵥ* X⁻¹) (by rw [vecMul_inv_vecMul hX.1.1]; exact hv) i
    have h1 : |((g v i : ℤ) : ℝ)| ≤ 24 := by
      have := congrFun (hg v hv) i
      simp only [toR, Pi.smul_apply, smul_eq_mul] at this
      rw [this, abs_mul]
      have : |(d : ℝ)| ≤ 24 := by exact_mod_cast hd24
      nlinarith [abs_nonneg (d : ℝ), abs_nonneg ((v ᵥ* X⁻¹) i)]
    have h2 : |g v i| ≤ 24 := by exact_mod_cast h1
    exact abs_le.1 (by simpa using h2)
  have hinj : Set.InjOn g (minVecs B) := by
    intro v hv w hw h
    have h1 := hg v hv
    rw [h, hg w hw] at h1
    have h2 : v ᵥ* X⁻¹ = w ᵥ* X⁻¹ := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      funext i
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_left_cancel₀ hdR this).symm
    have := congrArg (· ᵥ* X) h2
    simpa [vecMul_inv_vecMul hX.1.1] using this
  generalize hT : box 24 = T at hmaps
  have key : (minVecs B).ncard ≤ (T : Set (Fin 4 → ℤ)).ncard :=
    Set.ncard_le_ncard_of_injOn g (fun v hv => Finset.mem_coe.2 (hmaps v hv)) hinj T.finite_toSet
  rw [Set.ncard_coe_finset, ← hT, card_box] at key
  exact key

end CrossPolytope
