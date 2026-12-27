import CrossPolytope.ZetaAdm

/-!
# Rigidity of `Λ_ζ` along a line of constant determinant (paper §3, the case used in §5.1)

`zeta_rigid`: if `tr K = 0`, `det(I + sK) = 1` for all `s`, and the `15` vectors `qB(ζ)(I + sK)` of Table 2
have norm `≥ 2` for all `s ∈ (−η, 0)`, then `K = 0`. This is the consequence of Theorem local that the proof of
Lemma E2-shear uses. The proof follows the proof of Theorem local without Taylor's theorem:

* the coordinates of `qM(ζ)` have the signs `σ_q`, so `ℓ_q(M K) ≤ 0` (`ell_nonpos`);
* Lemma kkt: `Σ λ_q(ζ) ℓ_q(H) = −tr(adj M(ζ) H)`, with `λ_q(ζ) > 0`; for `H = M(ζ) K` the right-hand side is
  `−det M(ζ) tr K = 0`, so all `ℓ_q(MK) = 0`;
* the common kernel of the `ℓ_q` is spanned by `M₁, U, V` (`kernel_eq`);
* the `s²`-coefficient of `det(M(ζ) + s(aM₁ + uU + vV))` is minus a positive definite form in `a, u, v`
  (`det_line`), and it vanishes since the determinant is constant on the line.
-/

open Matrix

namespace CrossPolytope.ZetaRigid

/-- The vectors `q` of Table 2. -/
def qs : Fin 15 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1],
    ![1, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 1, 0], ![1, 1, 1, 1],
    ![1, 2, 1, 1]]

/-- Their supporting sign vectors `σ_q`. -/
def sg : Fin 15 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![-1, -1, -1, 1], ![-1, 1, -1, 1], ![-1, -1, 1, -1], ![-1, 1, 1, 1], ![-1, -1, -1, 1],
    ![-1, 1, 1, 1], ![1, 1, -1, -1], ![1, 1, -1, 1], ![-1, 1, -1, 1], ![-1, 1, -1, -1], ![-1, 1, 1, -1],
    ![-1, 1, -1, -1], ![-1, 1, -1, 1], ![-1, 1, 1, -1]]

/-- The multipliers `λ_q(z)` of Lemma kkt. -/
noncomputable def lam (z : ℝ) : Fin 15 → ℝ :=
  ![26*z^2 - 56*z + 29, 22*z^2 + 12*z - 8, 2*z^2 - 8*z + 10, 10*z^2 + 4*z + 4, 10*z^2 - 28*z + 24,
    -22*z^2 + 8*z + 14, -4*z^2 + 4*z + 3, 26*z^2 - 56*z + 29, -22*z^2 + 40*z - 9, 2*z^2 - 8*z + 10,
    10*z^2 - 28*z + 24, -8*z^2 + 40*z - 11, -4*z^2 + 4*z + 3, 3, 3]

/-- `ℓ_q(H) = σ_q · (qH)`. -/
noncomputable def ell (k : Fin 15) (H : Mat) : ℝ := ∑ j, (sg k j : ℝ) * (toR (qs k) ᵥ* H) j

/-- `M₁`, `U`, `V` of paper §3 (`M(z) = M₀ + zM₁`). -/
noncomputable def M1r : Mat := !![-2, 1, -1, 0; 2, -2, 0, 0; -2, -2, 2, -2; -2, 1, 0, 1]
noncomputable def Ur : Mat := !![0, -1, -1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, -1]
noncomputable def Vr : Mat := !![1, 0, 0, 1; 0, 0, -1, -1; 0, 0, 0, 0; -1, 0, 1, 0]

/-! ## Signs and norms of the `15` vectors -/

/-- Integer data: `σ_q · qM₀ = 8`, `σ_q · qM₁ = 0`, and every `σ_{q,j} (qM(z))_j` is positive at both ends
of `523976/10⁶ < ζ < 131/250`. -/
theorem sign_cert : ∀ k : Fin 15,
    ∑ j, sg k j * (qs k ᵥ* M0) j = 8 ∧ ∑ j, sg k j * (qs k ᵥ* M1) j = 0 ∧
    ∀ j, 0 < 1000000 * (sg k j * (qs k ᵥ* M0) j) + 523976 * (sg k j * (qs k ᵥ* M1) j) ∧
      0 < 250 * (sg k j * (qs k ᵥ* M0) j) + 131 * (sg k j * (qs k ᵥ* M1) j) := by
  decide +kernel

theorem sg_sq (k : Fin 15) (j : Fin 4) : (sg k j : ℝ) = 1 ∨ (sg k j : ℝ) = -1 := by
  have : sg k j = 1 ∨ sg k j = -1 := by revert k j; decide
  rcases this with h | h <;> simp [h]

theorem coord_pos (k : Fin 15) (j : Fin 4) : 0 < (sg k j : ℝ) * (toR (qs k) ᵥ* Mz ζ) j := by
  obtain ⟨-, -, h⟩ := sign_cert k
  obtain ⟨h1, h2⟩ := h j
  have h1' : (0 : ℝ) < 1000000 * ((sg k j : ℝ) * ((qs k ᵥ* M0) j : ℝ)) +
      523976 * ((sg k j : ℝ) * ((qs k ᵥ* M1) j : ℝ)) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < 250 * ((sg k j : ℝ) * ((qs k ᵥ* M0) j : ℝ)) +
      131 * ((sg k j : ℝ) * ((qs k ᵥ* M1) j : ℝ)) := by exact_mod_cast h2
  rw [vecMul_Mz]
  obtain ⟨hl, hu⟩ := ζ_bounds
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 131 / 250 - ζ) h1',
    mul_pos (by linarith : (0 : ℝ) < ζ - 523976 / 10 ^ 6) h2']

theorem dot_eight (k : Fin 15) : ∑ j, (sg k j : ℝ) * (toR (qs k) ᵥ* Mz ζ) j = 8 := by
  obtain ⟨h0, h1, -⟩ := sign_cert k
  have h0' : ∑ j, (sg k j : ℝ) * ((qs k ᵥ* M0) j : ℝ) = 8 := by exact_mod_cast h0
  have h1' : ∑ j, (sg k j : ℝ) * ((qs k ᵥ* M1) j : ℝ) = 0 := by exact_mod_cast h1
  simp only [vecMul_Mz, mul_add, Finset.sum_add_distrib]
  rw [h0']
  have : ∑ j, (sg k j : ℝ) * (ζ * ((qs k ᵥ* M1) j : ℝ)) =
      ζ * ∑ j, (sg k j : ℝ) * ((qs k ᵥ* M1) j : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h1']; ring

/-- If `‖qM(I + sK)‖ ≥ 8` for all `s ∈ (−η, 0)`, then `ℓ_q(MK) ≤ 0`. -/
theorem ell_nonpos {K : Mat} {η : ℝ} (hη : 0 < η) (k : Fin 15)
    (h : ∀ s : ℝ, -η < s → s < 0 → 8 ≤ l1 (toR (qs k) ᵥ* (Mz ζ + s • (Mz ζ * K)))) :
    ell k (Mz ζ * K) ≤ 0 := by
  set x := toR (qs k) ᵥ* Mz ζ
  set y := toR (qs k) ᵥ* (Mz ζ * K)
  set σ : Fin 4 → ℝ := fun j => (sg k j : ℝ)
  have hpos : ∀ j, 0 < σ j * x j := coord_pos k
  set m := min (min (σ 0 * x 0) (σ 1 * x 1)) (min (σ 2 * x 2) (σ 3 * x 3))
  have hm : 0 < m := lt_min (lt_min (hpos 0) (hpos 1)) (lt_min (hpos 2) (hpos 3))
  have hmj : ∀ j, m ≤ σ j * x j := by
    intro j; fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set c := l1 y + 1
  have hc : 0 < c := by have := l1_nonneg y; linarith
  set r := min (η / 2) (m / (2 * c))
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  have hyj : ∀ j, |y j| ≤ l1 y := fun j =>
    Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hsmall : ∀ j, r * |y j| < m := by
    intro j
    calc r * |y j| ≤ m / (2 * c) * c :=
          mul_le_mul (min_le_right _ _) (by linarith [hyj j]) (abs_nonneg _) (by positivity)
      _ = m / 2 := by field_simp
      _ < m := by linarith
  have hv : toR (qs k) ᵥ* (Mz ζ + (-r) • (Mz ζ * K)) = x + (-r) • y := by
    rw [vecMul_add, vecMul_smul]
  have hcoord : ∀ j, |x j + -r * y j| = σ j * (x j + -r * y j) := by
    intro j
    have hσ := sg_sq k j
    have h1 : -(r * |y j|) ≤ σ j * (-r * y j) := by
      rcases hσ with e | e <;> simp only [σ, e] <;>
        nlinarith [abs_le.1 (le_refl |y j|), neg_abs_le (y j), le_abs_self (y j)]
    have hp : 0 < σ j * (x j + -r * y j) := by nlinarith [hsmall j, hmj j]
    rcases hσ with e | e
    · simp only [σ, e, one_mul] at hp ⊢; exact abs_of_pos hp
    · simp only [σ, e, neg_one_mul] at hp ⊢; rw [abs_of_neg (by linarith)]
  have hl1 : l1 (x + (-r) • y) = 8 + -r * ell k (Mz ζ * K) := by
    unfold l1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcoord, mul_add, Finset.sum_add_distrib]
    rw [show (8 : ℝ) = ∑ j, σ j * x j from (dot_eight k).symm]
    unfold ell
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have := h (-r) (by linarith [min_le_left (η / 2) (m / (2 * c))]) (by linarith)
  rw [hv, hl1] at this
  nlinarith

/-! ## Lemma kkt -/

theorem lam_pos (k : Fin 15) : 0 < lam ζ k := by
  obtain ⟨hl, hu⟩ := ζ_bounds
  fin_cases k <;> simp [lam] <;> nlinarith

set_option maxHeartbeats 4000000 in
theorem kkt (H : Mat) : ∑ k, lam ζ k * ell k H = -(adjM ζ * H).trace := by
  have h := cub_ζ
  unfold cub at h
  simp only [ell, lam, qs, sg, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, vecMul, dotProduct, toR, adjM]
  simp
  linear_combination (-4 * H 0 0 - 4 * H 0 1 - 12 * H 0 2 - 4 * H 0 3 - 2 * H 1 0 - 10 * H 1 1 - 6 * H 1 2 +
    6 * H 1 3 - 2 * H 2 0 - 2 * H 2 1 + 2 * H 2 2 - 2 * H 2 3 - 4 * H 3 0 - 4 * H 3 1 + 4 * H 3 2 +
    12 * H 3 3) * h

lemma adjM_mul_Mz (z : ℝ) : adjM z * Mz z = detM z • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mz, adjM, detM] <;> ring

/-! ## The kernel and the determinant on it -/

theorem kernel_eq {H : Mat} (h : ∀ k, ell k H = 0) :
    H = ((H 0 1 - H 0 2) / 2) • M1r + ((-H 0 1 - H 0 2) / 2) • Ur + (H 0 0 + H 0 1 - H 0 2) • Vr := by
  have e : ∀ k, ell k H = 0 := h
  simp only [ell, qs, sg, Fin.sum_univ_succ, Fin.sum_univ_zero, vecMul, dotProduct, toR] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  have e6 := e 6; have e7 := e 7; have e8 := e 8; have e9 := e 9; have e10 := e 10; have e11 := e 11
  have e12 := e 12; have e13 := e 13; have e14 := e 14
  simp at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M1r, Ur, Vr] <;> linarith

theorem det_line (z s a u v : ℝ) : (Mz z + s • (a • M1r + u • Ur + v • Vr)).det =
    detM z + s * (64*a*z^3 - 384*a*z + 192*a) +
    s ^ 2 * (96*a^2*z^2 - 192*a^2 - 16*u^2*z^2 + 32*u^2*z - 32*u^2 - 16*u*v*z^2 - 8*v^2*z^2 + 16*v^2*z
      - 32*v^2) +
    s ^ 3 * (64*a^3*z - 32*a*u^2*z + 32*a*u^2 - 32*a*u*v*z - 16*a*v^2*z + 16*a*v^2) +
    s ^ 4 * (16*a^4 - 16*a^2*u^2 - 16*a^2*u*v - 8*a^2*v^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Mz, M1r, Ur, Vr, detM]
  ring

/-- The form `(192 − 96ζ²)a² + 16(ζ² − 2ζ + 2)u² + 16ζ²uv + 8(ζ² − 2ζ + 4)v²` is positive definite. -/
theorem form_pos {a u v : ℝ} (hc2 : (192 - 96 * ζ ^ 2) * a ^ 2 + 16 * (ζ ^ 2 - 2 * ζ + 2) * u ^ 2 +
    16 * ζ ^ 2 * u * v + 8 * (ζ ^ 2 - 2 * ζ + 4) * v ^ 2 = 0) : a = 0 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hl, hu⟩ := ζ_bounds
  have hA : 0 ≤ 192 - 96 * ζ ^ 2 - 160 := by nlinarith
  have hB : 0 ≤ 16 * (ζ ^ 2 - 2 * ζ + 2) - 16 := by nlinarith
  have hD : 0 ≤ 8 * (ζ ^ 2 - 2 * ζ + 4) - 24 := by nlinarith
  have hC : 0 ≤ 16 * ζ ^ 2 := by positivity
  have hC5 : 0 ≤ 5 - 16 * ζ ^ 2 := by nlinarith
  have hQ : 160 * a ^ 2 + 13 * u ^ 2 + 21 * v ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg hA (sq_nonneg a), mul_nonneg hB (sq_nonneg u), mul_nonneg hD (sq_nonneg v),
      mul_nonneg hC (sq_nonneg (u + v)), mul_nonneg hC5 (add_nonneg (sq_nonneg u) (sq_nonneg v))]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg u, sq_nonneg v]

/-! ## The rigidity statement -/

/-- **Rigidity of `Λ_ζ`.** -/
theorem zeta_rigid {K : Mat} {η : ℝ} (hη : 0 < η) (htr : K.trace = 0) (hdet : ∀ s : ℝ, (1 + s • K).det = 1)
    (hadm : ∀ k : Fin 15, ∀ s : ℝ, -η < s → s < 0 → 2 ≤ l1 (toR (qs k) ᵥ* (Bz ζ * (1 + s • K)))) :
    K = 0 := by
  set M := Mz ζ
  set H := M * K
  have hline : ∀ s : ℝ, M * (1 + s • K) = M + s • H := fun s => by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  -- step 1: `ℓ_q(H) ≤ 0`
  have hle : ∀ k, ell k H ≤ 0 := fun k => ell_nonpos hη k fun s hs1 hs2 => by
    have := hadm k s hs1 hs2
    rw [Bz_eq, Matrix.smul_mul, vecMul_smul, l1_smul, hline] at this
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    linarith
  -- step 2: all `ℓ_q(H) = 0`
  have hsum : ∑ k, lam ζ k * ell k H = 0 := by
    rw [kkt, ← Matrix.mul_assoc, adjM_mul_Mz, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr,
      smul_zero, neg_zero]
  have hzero : ∀ k, ell k H = 0 := by
    have hnp : ∀ k ∈ Finset.univ, lam ζ k * ell k H ≤ 0 := fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (lam_pos k).le (hle k)
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 hsum k (Finset.mem_univ k)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (lam_pos k).ne'
    · exact h
  -- step 3: `H = aM₁ + uU + vV`, and the `s²`-coefficient vanishes
  have hH := kernel_eq hzero
  set a := (H 0 1 - H 0 2) / 2
  set u := (-H 0 1 - H 0 2) / 2
  set v := H 0 0 + H 0 1 - H 0 2
  have hconst : ∀ s : ℝ, (M + s • (a • M1r + u • Ur + v • Vr)).det = detM ζ := fun s => by
    rw [← hH, ← hline, Matrix.det_mul, hdet, mul_one]
    show (Mz ζ).det = detM ζ
    have := det_line ζ 0 0 0 0
    simpa using this
  have e1 := hconst 1; have e2 := hconst (-1); have e3 := hconst 2; have e4 := hconst (-2)
  rw [det_line] at e1 e2 e3 e4
  have hc2 : (192 - 96 * ζ ^ 2) * a ^ 2 + 16 * (ζ ^ 2 - 2 * ζ + 2) * u ^ 2 + 16 * ζ ^ 2 * u * v +
      8 * (ζ ^ 2 - 2 * ζ + 4) * v ^ 2 = 0 := by linear_combination (-16 * (e1 + e2) + (e3 + e4)) / 24
  obtain ⟨ha, hu0, hv0⟩ := form_pos hc2
  have hH0 : H = 0 := by rw [hH, ha, hu0, hv0]; simp
  -- step 4: `K = 0`
  have hdetM : detM ζ ≠ 0 := by rw [detM_ζ]; nlinarith [Dstar_pos]
  have : detM ζ • K = 0 := by
    rw [← Matrix.one_mul K, ← Matrix.smul_mul, ← adjM_mul_Mz, Matrix.mul_assoc]
    show adjM ζ * H = 0
    rw [hH0, Matrix.mul_zero]
  exact (smul_eq_zero.1 this).resolve_left hdetM

end CrossPolytope.ZetaRigid
