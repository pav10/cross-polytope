import CrossPolytope.Zeta
import CrossPolytope.Layers

/-!
# `Λ_ζ` is admissible (paper §3)

We write `M(z) = 4B(z) = M₀ + zM₁` with integer matrices `M₀, M₁`, so that `ℤ⁴B(ζ)` is admissible if and only if
`‖qM(ζ)‖ ≥ 8` for every nonzero `q ∈ ℤ⁴`. The proof follows the bound in the proof of paper Proposition
contacts, and the sign certificate of paper Theorem family:

1. (*box*) If `‖qM(ζ)‖ < 8`, then `|q₁|, |q₃|, |q₄| ≤ 1` and `|q₂| ≤ 2`. Indeed `q · det M = (qM) · adj M`, and
   the entries of the adjugate `adj M(ζ)` and `det M(ζ) = −256 D*` are bounded using
   `523976/10⁶ < ζ < 131/250`.
2. (*certificate*) For each of the `134` nonzero `q` in this box, let `τ_q` be the sign vector of `qM(11/21)`.
   Then `τ_q · qM(1/2) ≥ 8` and `τ_q · qM(2/3) ≥ 8`, checked by the Lean kernel (`decide +kernel`) in integer
   arithmetic. Since `τ_q · qM(z)` is affine in `z`, `‖qM(ζ)‖ ≥ τ_q · qM(ζ) ≥ 8`.

This replaces the test set `T` of Lemma descent (1156 pairs) by a box of 67 pairs, which suffices for the single
lattice `Λ_ζ`; the admissibility of the whole family `ℤ⁴B(z)`, `z ∈ [1/2, 2/3]`, is not needed by Theorem Z.
-/

open Matrix

namespace CrossPolytope

/-! ## The integer matrices `M₀`, `M₁` and the certificate -/

/-- `M(0) = 4B(0)`. -/
def M0 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 2, -2, -2; -4, 0, 2, -2; 0, 0, -4, 4; 2, 2, 2, 2]

/-- `M′(z) = 4B′(z)`. -/
def M1 : Matrix (Fin 4) (Fin 4) ℤ := !![-2, 1, -1, 0; 2, -2, 0, 0; -2, -2, 2, -2; -2, 1, 0, 1]

/-- `τ_q`: the signs of the coordinates of `21 · qM(11/21) = q(21M₀ + 11M₁)`, with `+1` for zero. -/
def tau (q : Fin 4 → ℤ) (k : Fin 4) : ℤ :=
  if 0 ≤ 21 * (q ᵥ* M0) k + 11 * (q ᵥ* M1) k then 1 else -1

/-- `τ_q · qM(1/2) ≥ 8` and `τ_q · qM(2/3) ≥ 8`, scaled by `2` and `3`. -/
def cert (q : Fin 4 → ℤ) : Prop :=
  16 ≤ ∑ k, tau q k * (2 * (q ᵥ* M0) k + (q ᵥ* M1) k) ∧
  24 ≤ ∑ k, tau q k * (3 * (q ᵥ* M0) k + 2 * (q ᵥ* M1) k)

instance (q : Fin 4 → ℤ) : Decidable (cert q) := by unfold cert; infer_instance

/-- The box `|q₁|, |q₃|, |q₄| ≤ 1`, `|q₂| ≤ 2`. -/
def zbox : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (-(![1, 2, 1, 1] i : ℤ)) (![1, 2, 1, 1] i)

/-- The finite computation: the certificate holds for every nonzero `q` in the box. -/
theorem cert_zbox : ∀ q ∈ zbox, q ≠ 0 → cert q := by decide +kernel

/-! ## From the certificate to `‖qM(ζ)‖ ≥ 8` -/

/-- `M(z) = 4B(z)`. -/
noncomputable def Mz (z : ℝ) : Mat :=
  !![2 - 2 * z, 2 + z, -2 - z, -2;
     2 * z - 4, -2 * z, 2, -2;
     -2 * z, -2 * z, 2 * z - 4, 4 - 2 * z;
     2 - 2 * z, 2 + z, 2, 2 + z]

lemma Bz_eq (z : ℝ) : Bz z = (1 / 4 : ℝ) • Mz z := rfl

lemma Mz_eq (z : ℝ) : Mz z = M0.map (Int.cast : ℤ → ℝ) + z • M1.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mz, M0, M1] <;> ring

lemma vecMul_Mz (q : Fin 4 → ℤ) (z : ℝ) (k : Fin 4) :
    (toR q ᵥ* Mz z) k = ((q ᵥ* M0) k : ℝ) + z * ((q ᵥ* M1) k : ℝ) := by
  rw [Mz_eq, vecMul_add, vecMul_smul, ← toR_vecMul, ← toR_vecMul]
  simp [toR]

lemma tau_isSignVec (q : Fin 4 → ℤ) : IsSignVec fun k => (tau q k : ℝ) := fun k => by
  dsimp only
  unfold tau; split_ifs <;> simp

theorem eight_le_of_cert {q : Fin 4 → ℤ} (hq : cert q) {z : ℝ} (hz1 : 1 / 2 ≤ z) (hz2 : z ≤ 2 / 3) :
    8 ≤ l1 (toR q ᵥ* Mz z) := by
  refine le_trans ?_ ((tau_isSignVec q).dot_le _)
  set A : ℤ := ∑ k, tau q k * (q ᵥ* M0) k
  set Bc : ℤ := ∑ k, tau q k * (q ᵥ* M1) k
  have hdot : (fun k => (tau q k : ℝ)) ⬝ᵥ (toR q ᵥ* Mz z) = (A : ℝ) + z * (Bc : ℝ) := by
    simp only [dotProduct, vecMul_Mz, A, Bc]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h1 : (16 : ℝ) ≤ 2 * A + Bc := by
    have := hq.1
    have e : ∑ k, tau q k * (2 * (q ᵥ* M0) k + (q ᵥ* M1) k) = 2 * A + Bc := by
      simp only [A, Bc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e] at this
    exact_mod_cast this
  have h2 : (24 : ℝ) ≤ 3 * A + 2 * Bc := by
    have := hq.2
    have e : ∑ k, tau q k * (3 * (q ᵥ* M0) k + 2 * (q ᵥ* M1) k) = 3 * A + 2 * Bc := by
      simp only [A, Bc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e] at this
    exact_mod_cast this
  rw [hdot]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - 6 * z) (by linarith : (0 : ℝ) ≤ 2 * A + Bc - 16),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * z - 3) (by linarith : (0 : ℝ) ≤ 3 * A + 2 * Bc - 24)]

/-! ## The box bound -/

/-- The adjugate of `M(z)`. -/
noncomputable def adjM (z : ℝ) : Mat :=
  !![-4*z^3 - 4*z^2 + 48*z, -2*z^3 - 8*z^2 + 16*z + 64, -2*z^3 - 4*z^2 + 24*z + 32,
       -4*z^3 - 4*z^2 + 48*z;
     -4*z^3 - 4*z^2 + 32*z - 64, -10*z^3 - 16*z^2 + 80*z - 64, -2*z^3 + 4*z^2 + 40*z - 32,
       -4*z^3 - 4*z^2 + 32*z - 64;
     -12*z^3 + 20*z^2 - 16*z + 32, -6*z^3 - 24*z^2, 2*z^3 + 4*z^2 - 8*z + 32,
       4*z^3 - 44*z^2 + 48*z - 32;
     -4*z^3 + 44*z^2 - 48*z + 32, 6*z^3 + 24*z^2, -2*z^3 - 4*z^2 + 8*z - 32,
       12*z^3 - 20*z^2 + 16*z - 32]

/-- `det M(z)`. -/
noncomputable def detM (z : ℝ) : ℝ := 16 * z ^ 4 - 192 * z ^ 2 + 192 * z - 256

lemma Mz_mul_adjM (z : ℝ) : Mz z * adjM z = detM z • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mz, adjM, detM] <;> ring

lemma detM_ζ : detM ζ = -256 * Dstar := by
  have h := det_Bζ
  rw [det_Bz] at h
  unfold detM
  linear_combination 256 * h

/-- Column bounds `K_j` with `|adj M(ζ)_{ij}| ≤ K_j`. -/
def Kcol : Fin 4 → ℝ := ![50, 72, 45, 50]

/-- The admissible integer bounds `|q_j| < c_j`. -/
def ccol : Fin 4 → ℝ := ![2, 3, 2, 2]

lemma adjM_le (i j : Fin 4) : |adjM ζ i j| ≤ Kcol j := by
  obtain ⟨h1, h2⟩ := ζ_bounds
  have p2 : (523976 / 10 ^ 6 : ℝ) ^ 2 ≤ ζ ^ 2 := pow_le_pow_left₀ (by norm_num) h1.le 2
  have p3 : (523976 / 10 ^ 6 : ℝ) ^ 3 ≤ ζ ^ 3 := pow_le_pow_left₀ (by norm_num) h1.le 3
  have q2 : ζ ^ 2 ≤ (131 / 250 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
  have q3 : ζ ^ 3 ≤ (131 / 250 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) h2.le 3
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> simp [adjM, Kcol] <;> constructor <;> norm_num at p2 p3 q2 q3 ⊢ <;>
    linarith

lemma Dstar_gt : (808 / 1000 : ℝ) < Dstar := by
  obtain ⟨h1, h2⟩ := ζ_bounds
  have hz := ζ_mem
  simp only [Set.mem_Ioo] at hz
  unfold Dstar
  nlinarith

theorem coord_lt {q : Fin 4 → ℤ} (hv : l1 (toR q ᵥ* Mz ζ) < 8) (j : Fin 4) :
    |(q j : ℝ)| < ccol j := by
  set v := toR q ᵥ* Mz ζ
  have hkey : v ᵥ* adjM ζ = detM ζ • toR q := by
    rw [vecMul_vecMul, Mz_mul_adjM, vecMul_smul, vecMul_one]
  have hj : detM ζ * (q j : ℝ) = ∑ i, v i * adjM ζ i j := by
    have := congrFun hkey j
    simp only [Pi.smul_apply, smul_eq_mul, toR] at this
    rw [← this]; rfl
  have hD : |detM ζ| = 256 * Dstar := by
    rw [detM_ζ, abs_mul, abs_of_pos Dstar_pos]; norm_num
  have hsum : |∑ i, v i * adjM ζ i j| ≤ l1 v * Kcol j := by
    calc |∑ i, v i * adjM ζ i j| ≤ ∑ i, |v i * adjM ζ i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |v i| * Kcol j := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (adjM_le i j) (abs_nonneg _)
      _ = l1 v * Kcol j := by rw [← Finset.sum_mul]; rfl
  have hK : 0 < Kcol j := by fin_cases j <;> simp [Kcol]
  have hcK : 8 * Kcol j ≤ ccol j * (256 * (808 / 1000)) := by
    fin_cases j <;> simp [Kcol, ccol] <;> norm_num
  have hc : 0 < ccol j := by fin_cases j <;> simp [ccol]
  have hDg := Dstar_gt
  have h3 : |detM ζ| * |(q j : ℝ)| < ccol j * |detM ζ| := by
    rw [← abs_mul, hj]
    calc _ ≤ l1 v * Kcol j := hsum
      _ < 8 * Kcol j := mul_lt_mul_of_pos_right hv hK
      _ ≤ ccol j * (256 * (808 / 1000)) := hcK
      _ < ccol j * |detM ζ| := by
          rw [hD]; exact mul_lt_mul_of_pos_left (by linarith) hc
  have hDp : 0 < |detM ζ| := by rw [hD]; linarith
  rw [mul_comm (ccol j)] at h3
  exact lt_of_mul_lt_mul_left h3 hDp.le

theorem mem_zbox {q : Fin 4 → ℤ} (hv : l1 (toR q ᵥ* Mz ζ) < 8) : q ∈ zbox := by
  simp only [zbox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have h := coord_lt hv j
  have hj : ((|q j| : ℤ) : ℝ) < ccol j := by rw [Int.cast_abs]; exact h
  fin_cases j <;> simp only [ccol] at hj <;> norm_num at hj ⊢ <;> norm_cast at hj <;>
    rw [abs_lt] at hj <;> omega

/-- **Paper Theorem family, at `z = ζ`.** `Λ_ζ = ℤ⁴ B(ζ)` is admissible. -/
theorem zeta_admissible : Admissible (Bz ζ) := by
  refine ⟨by rw [det_Bζ]; exact neg_ne_zero.2 Dstar_pos.ne', fun q hq => ?_⟩
  have hz := ζ_mem
  simp only [Set.mem_Ioo] at hz
  have h8 : 8 ≤ l1 (toR q ᵥ* Mz ζ) := by
    by_contra hlt
    push Not at hlt
    have := eight_le_of_cert (cert_zbox q (mem_zbox hlt) hq) hz.1.le hz.2.le
    linarith
  rw [Bz_eq, vecMul_smul, l1_smul]
  norm_num
  linarith

end CrossPolytope
