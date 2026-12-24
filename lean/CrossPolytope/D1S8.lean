import CrossPolytope.D1S8Cases
import CrossPolytope.D1S8Reduce
import CrossPolytope.Exclusions
import CrossPolytope.Axis

/-!
# Stratum 8 is excluded (paper v1n §5.5, Proposition D1 for `s = 8`)

`pre8_of_frame`: a frame with frame lattice `Γ₈` satisfies `Pre8` (rows of norm 2, the test vectors,
Lemma B-sign for `(1/2, ±1/2, 0, 0)` and `(0, 0, 1/2, ±1/2)`).  `reduce8` (Lemma D1-cases8) brings it
to one of the 112 cases, each closed by a kernel-checked bisection tree (`all_solved`, Lemma D1-comp8).
-/

open Matrix BoxSearch

namespace CrossPolytope

/-- Membership of the test vectors and of the four unit vectors of Lemma B-sign in `Γ₈`. -/
theorem c8_data : stP 8 = 4 ∧ (C8.all fun c => memOK 8 (2 • c) && l4 c != [0, 0, 0, 0]) = true ∧
    memOK 8 ![2, 2, 0, 0] = true ∧ memOK 8 ![2, -2, 0, 0] = true ∧ memOK 8 ![0, 0, 2, 2] = true ∧
    memOK 8 ![0, 0, 2, -2] = true := by
  decide +kernel

lemma mem8 {B Y : Mat} (he : frameLat B Y = stratumLat 8) {r : Fin 4 → ℤ} (hr : memOK 8 r = true) :
    (4 : ℝ)⁻¹ • toR r ∈ frameLat B Y := by
  rw [he]; simpa [c8_data.1] using memOK_sound hr

/-- The frame conditions used in stratum 8. -/
theorem pre8_of_frame {B Y : Mat} (hB : Admissible B) (hY : IsFrame B Y)
    (he : frameLat B Y = stratumLat 8) : Pre8 Y := by
  obtain ⟨-, hC, m1, m2, m3, m4⟩ := c8_data
  refine ⟨⟨fun r => (hY.2 r).2, fun c hc => ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hC
    obtain ⟨hm, h0⟩ := hC c hc
    have hv := mem8 he hm
    have hne : (4 : ℝ)⁻¹ • toR (2 • c) ≠ 0 := by
      refine smul_ne_zero (by norm_num) fun h => h0 ?_
      have : 2 • c = 0 := toR_injective (h.trans toR_zero.symm)
      have hc0 : c = 0 := by
        funext i; have := congrFun this i; simp at this; exact this
      simp [hc0, l4]
    have := hB.two_le hv (vecMul_ne_zero hY.1 hne)
    have e : l1 (((4 : ℝ)⁻¹ • toR (2 • c)) ᵥ* Y) = (1 / 2) * ∑ k, |∑ r, (c r : ℝ) * Y r k| := by
      rw [l1, Finset.mul_sum]; congr 1; ext k
      rw [← abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← abs_mul]
      congr 1
      have ht : ∀ r, toR (2 • c) r = 2 * (c r : ℝ) := fun r => by simp [toR]
      simp only [vecMul, dotProduct, Pi.smul_apply, ht, smul_eq_mul, Finset.mul_sum]
      congr 1; ext r; ring
    rw [e] at this; linarith
  · have hc := mem8 he m1
    have hd := mem8 he m2
    refine B_disjoint hB hY hc ?_ hd ?_ (i := 0) (j := 1) ?_ ?_ k <;>
      simp [l1, Fin.sum_univ_four, toR] <;> norm_num
  · have hc := mem8 he m3
    have hd := mem8 he m4
    refine B_disjoint hB hY hc ?_ hd ?_ (i := 2) (j := 3) ?_ ?_ k <;>
      simp [l1, Fin.sum_univ_four, toR] <;> norm_num

theorem codeOK_mem : ∀ a u0 u1 u2 u3 t0 t1 t2 t3 : Bool,
    CodeOK ⟨a, u0, u1, u2, u3, t0, t1, t2, t3⟩ = true →
      (⟨a, u0, u1, u2, u3, t0, t1, t2, t3⟩ : Code) ∈ cases8 := by
  decide +kernel

/-- Every frame with `Pre8` has `|det Y| > 81/25`. -/
theorem pre8_det {Y : Mat} (h : Pre8 Y) : 81 / 25 < |Y.det| := by
  obtain ⟨Y', c, hd, hG, hc, hm⟩ := reduce8 h
  obtain ⟨a, u0, u1, u2, u3, t0, t1, t2, t3⟩ := c
  rw [← hd]
  exact case_det (all_solved _ (codeOK_mem a u0 u1 u2 u3 t0 t1 t2 t3 hc)) hG hm

/-- **Proposition D1, stratum 8** [Lean]: every admissible lattice with a frame in stratum `8` has
determinant greater than `81/100`. -/
theorem prop_D1_s8 {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X 8) :
    81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hd := abs_det_frame hB.1 hY he
  have := pre8_det (pre8_of_frame hB hY he)
  rw [hd, c8_data.1] at this
  norm_num at this
  linarith

end CrossPolytope
