import CrossPolytope.IndexOneConfig
import CrossPolytope.Local
import CrossPolytope.Strata

/-!
# Counting minimal vectors (paper §5.1)

* `N_eq`: `N(Λ)` is the number of `q` with `qB` minimal and `q` lexicographically positive.
* `ten_le_N`: a local minimum has `N ≥ 10` (Proposition perfection).
* `N_le_ten`: a lattice with a maximal frame in stratum `0` has `N ≤ 10` (proof of Theorem indexone, by
  Lemma A-config).
-/

open Matrix

namespace CrossPolytope.IndexOne

lemma ne_zero_cases {q : IV} (hq : q ≠ 0) : q 0 ≠ 0 ∨ q 1 ≠ 0 ∨ q 2 ≠ 0 ∨ q 3 ≠ 0 := by
  by_contra h
  push Not at h
  apply hq
  funext i
  fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

lemma lexPos_neg {q : IV} (hq : q ≠ 0) : LexPos (-q) ↔ ¬ LexPos q := by
  have h := ne_zero_cases hq
  simp only [LexPos, Pi.neg_apply]
  omega

/-- A finite set closed under negation and without `0` has twice as many elements as its positive part. -/
theorem card_eq_two_mul (S : Finset IV) (hneg : ∀ q ∈ S, -q ∈ S) (h0 : (0 : IV) ∉ S) :
    S.card = 2 * (S.filter LexPos).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) LexPos
  have hne : ∀ q ∈ S, q ≠ 0 := fun q hq h => h0 (h ▸ hq)
  have : (S.filter fun q => ¬ LexPos q).card = (S.filter LexPos).card := by
    refine Finset.card_bij (fun q _ => -q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨hneg q hq.1, (lexPos_neg (hne q hq.1)).2 hq.2⟩
    · intro a _ b _ h
      exact neg_injective h
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨-b, ?_, neg_neg b⟩
      rw [Finset.mem_filter]
      refine ⟨hneg b hb.1, ?_⟩
      exact fun h => (lexPos_neg (hne b hb.1)).1 h hb.2
  omega

/-! ## The coefficient vectors of the minimal vectors -/

lemma qset_finite {Y : Mat} (hY : Y.det ≠ 0) : {q : IV | toR q ᵥ* Y ∈ minVecs Y}.Finite := by
  refine (minVecs_finite hY).preimage ?_
  intro q _ r _ h
  exact toR_injective (vecMul_injective hY h)

/-- The `q` with `qY` minimal. -/
noncomputable def qset (Y : Mat) : Finset IV :=
  open Classical in
  if h : {q : IV | toR q ᵥ* Y ∈ minVecs Y}.Finite then h.toFinset else ∅

lemma mem_qset {Y : Mat} (hY : Y.det ≠ 0) {q : IV} : q ∈ qset Y ↔ toR q ᵥ* Y ∈ minVecs Y := by
  unfold qset
  rw [dite_eq_left_of_eq_true (eq_true (qset_finite hY)), Set.Finite.mem_toFinset]
  rfl

lemma qset_ne_zero {Y : Mat} (hY : Y.det ≠ 0) {q : IV} (hq : q ∈ qset Y) : q ≠ 0 := by
  rintro rfl
  have := ((mem_qset hY).1 hq).2
  rw [toR_zero, zero_vecMul, l1_zero] at this
  norm_num at this

lemma neg_mem_qset {Y : Mat} (hY : Y.det ≠ 0) {q : IV} (hq : q ∈ qset Y) : -q ∈ qset Y := by
  rw [mem_qset hY] at hq ⊢
  rw [toR_neg, neg_vecMul]
  exact ⟨neg_mem_lat hq.1, by rw [l1_neg]; exact hq.2⟩

/-- The positive half of `qset`. -/
noncomputable def half (Y : Mat) : Finset IV := (qset Y).filter LexPos

lemma ncard_minVecs {Y : Mat} (hY : Y.det ≠ 0) : (minVecs Y).ncard = (qset Y).card := by
  have : minVecs Y = (fun q : IV => toR q ᵥ* Y) '' ↑(qset Y) := by
    ext v
    constructor
    · intro hv
      obtain ⟨q, rfl⟩ := hv.1
      exact ⟨q, (mem_qset hY).2 hv, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (mem_qset hY).1 hq
  rw [this, Set.ncard_image_of_injective _ (fun q r h => toR_injective (vecMul_injective hY h)),
    Set.ncard_coe_finset]

theorem card_qset {Y : Mat} (hY : Y.det ≠ 0) : (qset Y).card = 2 * (half Y).card :=
  card_eq_two_mul _ (fun _ hq => neg_mem_qset hY hq) fun h => qset_ne_zero hY h rfl

/-- `N(Λ)` is the number of positive `q` with `qY` minimal. -/
theorem N_eq {Y : Mat} (hY : Y.det ≠ 0) : N Y = (half Y).card := by
  unfold N
  rw [ncard_minVecs hY, card_qset hY]
  omega

lemma cover_half {Y : Mat} (hY : Y.det ≠ 0) {q : IV} (hq : toR q ᵥ* Y ∈ minVecs Y) :
    q ∈ half Y ∨ -q ∈ half Y := by
  have hq' := (mem_qset hY).2 hq
  by_cases h : LexPos q
  · exact Or.inl (Finset.mem_filter.2 ⟨hq', h⟩)
  · exact Or.inr (Finset.mem_filter.2 ⟨neg_mem_qset hY hq', (lexPos_neg (qset_ne_zero hY hq')).2 h⟩)

/-- The supporting sign vectors of the choice used in §5.1. -/
noncomputable def sgn (Y : Mat) (q : IV) : V := suppSign (toR q ᵥ* Y)

lemma sgn_spec {Y : Mat} (hY : Y.det ≠ 0) {q : IV} (hq : q ∈ half Y) :
    IsSignVec (sgn Y q) ∧ sgn Y q ⬝ᵥ (toR q ᵥ* Y) = 2 := by
  refine ⟨suppSign_isSignVec _, ?_⟩
  rw [sgn, suppSign_dot]
  exact ((mem_qset hY).1 (Finset.mem_filter.1 hq).1).2

/-- **Proposition perfection, count.** A local minimum has at least `10` pairs of minimal vectors. -/
theorem ten_le_N {Y : Mat} (hY : IsLocalMin Y) : 10 ≤ N Y := by
  rw [N_eq hY.1.1]
  exact (perfection_rank hY (half Y) (fun q hq => cover_half hY.1.1 hq) (sgn Y)
    fun q hq => sgn_spec hY.1.1 hq).2

/-! ## Index one -/

lemma signedPerm_int {P : Mat} (hP : IsSignedPerm P) :
    ∃ Pz : Matrix (Fin 4) (Fin 4) ℤ, Pz.map (Int.cast : ℤ → ℝ) = P := by
  obtain ⟨σ, s, hs, rfl⟩ := hP
  refine ⟨Matrix.of fun i j => if σ i = j then (if s i = 1 then 1 else -1) else 0, ?_⟩
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs with h1 h2 <;> simp
  · exact h2.symm
  · rcases hs i with e | e
    · exact absurd e h2
    · rw [e]

/-- In stratum `0` the frame lattice is `ℤ⁴`. -/
theorem frameLat_int {B X : Mat} (h0 : InStratum B X 0) {c : V} (hc : c ∈ frameLat B X) :
    ∃ r : IV, c = toR r := by
  obtain ⟨P, hP, hlat⟩ := h0
  rw [hlat] at hc
  obtain ⟨c', ⟨z, k, hz⟩, rfl⟩ := hc
  have hp : stP 0 = 1 := rfl
  rw [hp] at hz
  simp only [Nat.cast_one, Int.cast_one, one_smul] at hz
  obtain ⟨Pz, hPz⟩ := signedPerm_int hP
  exact ⟨(z + k ᵥ* stR 0) ᵥ* Pz, by simp only [hz, toR_vecMul, hPz]⟩

lemma mul_row (C X : Mat) (i : Fin 4) : (C * X) i = C i ᵥ* X := by
  ext j; simp [Matrix.mul_apply, vecMul, dotProduct]

/-- **Index one.** A lattice with a maximal frame in stratum `0` has at most `10` pairs of minimal vectors. -/
theorem N_le_ten {B X : Mat} (hB : Admissible B) (hX : IsMaxFrame B X) (h0 : InStratum B X 0) :
    N B ≤ 10 := by
  have hBd := hB.1
  have hXd := hX.1.1
  -- the integer matrix `B X⁻¹`
  have hrow : ∀ i, ∃ r : IV, (B * X⁻¹) i = toR r := fun i => by
    refine frameLat_int h0 ?_
    show (B * X⁻¹) i ᵥ* X ∈ lat B
    rw [mul_row, vecMul_inv_vecMul hXd]
    exact row_mem_lat B i
  choose r hr using hrow
  set Vz : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of r
  have hVz : Vz.map (Int.cast : ℤ → ℝ) = B * X⁻¹ := by
    ext i j; rw [hr i]; simp [Vz, toR]
  set cI : IV → IV := fun q => q ᵥ* Vz
  have hcX : ∀ q, toR (cI q) ᵥ* X = toR q ᵥ* B := fun q => by
    simp only [cI]
    rw [toR_vecMul, hVz, ← vecMul_vecMul, vecMul_inv_vecMul hXd]
  have hinj : Function.Injective cI := fun q q' h => by
    have := hcX q
    rw [h, hcX q'] at this
    exact toR_injective (vecMul_injective hBd this.symm)
  set Cset := (qset B).image cI
  have hCcard : Cset.card = (qset B).card := Finset.card_image_of_injective _ hinj
  have hCmem : ∀ c ∈ Cset, toR c ᵥ* X ∈ minVecs B := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    rw [hcX]; exact (mem_qset hBd).1 hq
  have hneg : ∀ c ∈ Cset, -c ∈ Cset := by
    intro c hc
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    exact Finset.mem_image.2 ⟨-q, neg_mem_qset hBd hq, by simp [cI, neg_vecMul]⟩
  have h0C : (0 : IV) ∉ Cset := by
    intro h
    have := (hCmem 0 h).2
    rw [toR_zero, zero_vecMul, l1_zero] at this
    norm_num at this
  have hNW : N B = (Cset.filter LexPos).card := by
    unfold N
    rw [ncard_minVecs hBd, ← hCcard, card_eq_two_mul Cset hneg h0C]
    omega
  rw [hNW]
  refine config_card ?_ ?_ ?_
  · intro c hc
    have hc' := (Finset.mem_filter.1 hc)
    refine ⟨?_, hc'.2⟩
    have hb := (maxFrame_coord hX (hCmem c hc'.1)).1
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := abs_le.1 (hb i)
    simp only [toR] at this
    constructor <;> [exact_mod_cast this.1; exact_mod_cast this.2]
  · intro c hc
    -- the unit vectors are the coordinates of the rows of `X`
    have hcases : c = Pi.single 0 1 ∨ c = Pi.single 1 1 ∨ c = Pi.single 2 1 ∨ c = Pi.single 3 1 := by
      simp only [unitL, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · left; funext j; fin_cases j <;> rfl
      · right; left; funext j; fin_cases j <;> rfl
      · right; right; left; funext j; fin_cases j <;> rfl
      · right; right; right; funext j; fin_cases j <;> rfl
    have hlex : LexPos c := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨i, rfl⟩ : ∃ i : Fin 4, c = Pi.single i 1 := by
      rcases hcases with h | h | h | h <;> exact ⟨_, h⟩
    refine Finset.mem_filter.2 ⟨?_, hlex⟩
    have hXi := hX.1.2 i
    obtain ⟨q, hq⟩ := hXi.1
    have hq : toR q ᵥ* B = X i := hq
    refine Finset.mem_image.2 ⟨q, (mem_qset hBd).2 (by rw [hq]; exact hXi), ?_⟩
    apply toR_injective
    apply vecMul_injective hXd
    show toR (cI q) ᵥ* X = toR (Pi.single i 1) ᵥ* X
    rw [hcX, hq, ← row_eq_vecMul]
  · intro a ha b hb c hc d hd
    set C : Mat := Matrix.of ![toR a, toR b, toR c, toR d]
    have hmem : ∀ x ∈ Cset.filter LexPos, toR x ᵥ* X ∈ minVecs B := fun x hx => hCmem x (Finset.mem_filter.1 hx).1
    have hC : ∀ i, (C * X) i ∈ minVecs B := by
      intro i
      rw [mul_row]
      fin_cases i
      · exact hmem a ha
      · exact hmem b hb
      · exact hmem c hc
      · exact hmem d hd
    have hle := maxFrame_det_le hX hC
    have hCz : (Matrix.of ![a, b, c, d]).map (Int.cast : ℤ → ℝ) = C := by
      ext i j; fin_cases i <;> simp [C, toR]
    rw [← hCz, ← Int.cast_det, ← d4_eq] at hle
    exact_mod_cast hle

end CrossPolytope.IndexOne
