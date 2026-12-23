import CrossPolytope.Basic

/-!
# Lattices, bases and signed permutations

* Two bases of the same lattice have determinants of the same absolute value.
* Signed permutation matrices preserve `‖·‖` and have determinant `±1`, so they map admissible lattices to
  admissible lattices of the same determinant.
-/

open Matrix

namespace CrossPolytope

/-- The rows of `B` lie in `ℤ⁴ B`. -/
lemma row_eq_vecMul (B : Mat) (i : Fin 4) : (fun j => B i j) = toR (Pi.single i 1) ᵥ* B := by
  funext j
  simp [vecMul, dotProduct, toR, Pi.single_apply]

lemma row_mem_lat (B : Mat) (i : Fin 4) : (fun j => B i j) ∈ lat B :=
  ⟨Pi.single i 1, (row_eq_vecMul B i).symm⟩

/-- If the rows of `B` lie in `ℤ⁴ C`, then `B = U C` for an integer matrix `U`. -/
lemma exists_int_mul {B C : Mat} (h : ∀ i, (fun j => B i j) ∈ lat C) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ, U.map (Int.cast : ℤ → ℝ) * C = B := by
  choose q hq using h
  refine ⟨Matrix.of fun i => q i, ?_⟩
  ext i j
  have := congrFun (hq i) j
  simp only [vecMul, dotProduct, toR] at this
  rw [← this, Matrix.mul_apply]
  simp

lemma int_det_eq_one_of_mul {U W : Matrix (Fin 4) (Fin 4) ℤ}
    (h : (U.map (Int.cast : ℤ → ℝ)) * (W.map (Int.cast : ℤ → ℝ)) = 1) : |U.det| = 1 := by
  have h3 : ((U.det * W.det : ℤ) : ℝ) = 1 := by
    rw [Int.cast_mul, Int.cast_det, Int.cast_det, ← det_mul, h, det_one]
  have h4 : U.det * W.det = 1 := by exact_mod_cast h3
  exact Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one _ h4)

/-- Two bases of the same lattice: `|det B| = |det C|`. -/
lemma abs_det_eq_of_lat_eq {B C : Mat} (hB : B.det ≠ 0) (h : lat B = lat C) : |B.det| = |C.det| := by
  obtain ⟨U, hU⟩ := exists_int_mul (B := B) (C := C) fun i => h ▸ row_mem_lat B i
  obtain ⟨W, hW⟩ := exists_int_mul (B := C) (C := B) fun i => h.symm ▸ row_mem_lat C i
  have hUW : (U.map (Int.cast : ℤ → ℝ)) * (W.map (Int.cast : ℤ → ℝ)) = 1 := by
    have e : ((U.map (Int.cast : ℤ → ℝ)) * (W.map (Int.cast : ℤ → ℝ))) * B = 1 * B := by
      rw [Matrix.mul_assoc, hW, hU, Matrix.one_mul]
    have hinv : IsUnit B := (isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hB)
    exact hinv.mul_left_injective e
  have hdet := int_det_eq_one_of_mul hUW
  rw [← hU, det_mul, abs_mul, ← Int.cast_det]
  have : |(U.det : ℝ)| = 1 := by exact_mod_cast hdet
  rw [this, one_mul]

/-! ## Signed permutations -/

lemma signedPerm_eq {σ : Equiv.Perm (Fin 4)} {s : Fin 4 → ℝ} :
    (Matrix.of fun i j => if σ i = j then s i else 0 : Mat) = diagonal s * σ.permMatrix ℝ := by
  ext i j
  simp [diagonal_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

lemma IsSignedPerm.abs_det {P : Mat} (hP : IsSignedPerm P) : |P.det| = 1 := by
  obtain ⟨σ, s, hs, rfl⟩ := hP
  rw [signedPerm_eq, det_mul, det_diagonal, det_permutation, abs_mul, Finset.abs_prod]
  have : ∀ i ∈ Finset.univ, |s i| = 1 := fun i _ => by rcases hs i with h | h <;> simp [h]
  rw [Finset.prod_congr rfl this]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma IsSignedPerm.l1_vecMul {P : Mat} (hP : IsSignedPerm P) (v : V) : l1 (v ᵥ* P) = l1 v := by
  obtain ⟨σ, s, hs, rfl⟩ := hP
  have hcoord : ∀ j, (v ᵥ* (Matrix.of fun i j => if σ i = j then s i else 0 : Mat)) j =
      v (σ.symm j) * s (σ.symm j) := by
    intro j
    simp only [vecMul, dotProduct, of_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff.2]
      intro h; exact absurd (by rw [← h]; simp) hb
    · simp
  unfold l1
  simp_rw [hcoord, abs_mul]
  have : ∀ j, |s (σ.symm j)| = 1 := fun j => by rcases hs (σ.symm j) with h | h <;> simp [h]
  simp_rw [this, mul_one]
  exact Equiv.sum_comp σ.symm (fun i => |v i|)

lemma IsSignedPerm.admissible {P B : Mat} (hP : IsSignedPerm P) (hB : Admissible B) :
    Admissible (B * P) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [det_mul]
    have h1 := hP.abs_det
    have : P.det ≠ 0 := by intro h; rw [h, abs_zero] at h1; norm_num at h1
    exact mul_ne_zero hB.1 this
  · rw [← vecMul_vecMul, hP.l1_vecMul]; exact hB.2 q hq

lemma IsSignedPerm.abs_det_mul {P B : Mat} (hP : IsSignedPerm P) : |(B * P).det| = |B.det| := by
  rw [det_mul, abs_mul, hP.abs_det, mul_one]

end CrossPolytope
