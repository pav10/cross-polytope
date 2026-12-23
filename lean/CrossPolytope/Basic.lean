import Mathlib

/-!
# Basic definitions

Paper §1–§2 (cp4-v1m). Vectors are rows, a lattice is `ℤ⁴ B` for a real `4 × 4` matrix `B`, and
`‖x‖ = |x₁| + |x₂| + |x₃| + |x₄|`. A lattice is *admissible* if every nonzero vector has norm at least `2`,
i.e. the translates of `C₄ = {‖x‖ ≤ 1}` by lattice vectors have disjoint interiors.
-/

open Matrix

namespace CrossPolytope

/-- Row vectors of `ℝ⁴`. -/
abbrev V := Fin 4 → ℝ

/-- Real `4 × 4` matrices. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The `ℓ¹` norm `‖x‖ = ∑ |xᵢ|`. -/
def l1 (x : V) : ℝ := ∑ i, |x i|

/-- An integer vector as a real vector. -/
def toR (q : Fin 4 → ℤ) : V := fun i => (q i : ℝ)

/-- The lattice `ℤ⁴ B` spanned by the rows of `B`. -/
def lat (B : Mat) : Set V := Set.range fun q : Fin 4 → ℤ => toR q ᵥ* B

/-- `ℤ⁴ B` is an admissible lattice: `B` is invertible and every nonzero vector has norm at least `2`. -/
def Admissible (B : Mat) : Prop :=
  B.det ≠ 0 ∧ ∀ q : Fin 4 → ℤ, q ≠ 0 → 2 ≤ l1 (toR q ᵥ* B)

/-- The determinants of the admissible lattices. -/
def admDets : Set ℝ := (fun B : Mat => |B.det|) '' {B | Admissible B}

/-- `D_pack`, the smallest determinant of an admissible lattice (an infimum here; it is attained by
Mahler's selection theorem). -/
noncomputable def Dpack : ℝ := sInf admDets

/-- `P` is a signed permutation matrix: `P i j = s i` if `σ i = j` and `0` otherwise. -/
def IsSignedPerm (P : Mat) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
    P = Matrix.of fun i j => if σ i = j then s i else 0

/-- The minimal vectors of `ℤ⁴ B`: lattice vectors of norm `2`. -/
def minVecs (B : Mat) : Set V := {v | v ∈ lat B ∧ l1 v = 2}

/-- `N(Λ)`, the number of pairs `±v` of minimal vectors. -/
noncomputable def N (B : Mat) : ℕ := (minVecs B).ncard / 2

/-! ## Elementary facts -/

lemma l1_nonneg (x : V) : 0 ≤ l1 x := Finset.sum_nonneg fun i _ => abs_nonneg (x i)

lemma l1_neg (x : V) : l1 (-x) = l1 x := by simp [l1]

lemma l1_smul (c : ℝ) (x : V) : l1 (c • x) = |c| * l1 x := by
  simp [l1, abs_mul, Finset.mul_sum]

lemma l1_add_le (x y : V) : l1 (x + y) ≤ l1 x + l1 y := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

lemma l1_eq_zero {x : V} (h : l1 x = 0) : x = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i))).1 h i (Finset.mem_univ _)
  simpa using this

lemma toR_zero : toR 0 = 0 := by funext i; simp [toR]

lemma toR_add (q r : Fin 4 → ℤ) : toR (q + r) = toR q + toR r := by funext i; simp [toR]

lemma toR_sub (q r : Fin 4 → ℤ) : toR (q - r) = toR q - toR r := by funext i; simp [toR]

lemma toR_neg (q : Fin 4 → ℤ) : toR (-q) = -toR q := by funext i; simp [toR]

lemma toR_smul (k : ℤ) (q : Fin 4 → ℤ) : toR (k • q) = (k : ℝ) • toR q := by
  funext i; simp [toR]

lemma toR_injective : Function.Injective toR := by
  intro q r h
  funext i
  have := congrFun h i
  simp only [toR] at this
  exact_mod_cast this

lemma zero_mem_lat (B : Mat) : (0 : V) ∈ lat B := ⟨0, by simp [toR_zero]⟩

lemma add_mem_lat {B : Mat} {u v : V} (hu : u ∈ lat B) (hv : v ∈ lat B) : u + v ∈ lat B := by
  obtain ⟨q, rfl⟩ := hu
  obtain ⟨r, rfl⟩ := hv
  exact ⟨q + r, by simp [toR_add, add_vecMul]⟩

lemma neg_mem_lat {B : Mat} {u : V} (hu : u ∈ lat B) : -u ∈ lat B := by
  obtain ⟨q, rfl⟩ := hu
  exact ⟨-q, by simp [toR_neg, neg_vecMul]⟩

lemma sub_mem_lat {B : Mat} {u v : V} (hu : u ∈ lat B) (hv : v ∈ lat B) : u - v ∈ lat B := by
  simpa [sub_eq_add_neg] using add_mem_lat hu (neg_mem_lat hv)

/-- In an admissible lattice every nonzero vector has norm at least `2`. -/
lemma Admissible.two_le {B : Mat} (hB : Admissible B) {v : V} (hv : v ∈ lat B) (h0 : v ≠ 0) :
    2 ≤ l1 v := by
  obtain ⟨q, rfl⟩ := hv
  refine hB.2 q fun hq => h0 ?_
  simp [hq, toR_zero]

lemma admDets_nonneg {d : ℝ} (hd : d ∈ admDets) : 0 ≤ d := by
  obtain ⟨B, -, rfl⟩ := hd
  exact abs_nonneg _

lemma admDets_bddBelow : BddBelow admDets := ⟨0, fun _ hd => admDets_nonneg hd⟩

lemma Dpack_le {B : Mat} (hB : Admissible B) : Dpack ≤ |B.det| :=
  csInf_le admDets_bddBelow ⟨B, hB, rfl⟩

end CrossPolytope
