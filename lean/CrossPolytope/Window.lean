import CrossPolytope.WindowGrid

/-!
# Lemma C-window (paper §5.4)

`g(s) = max(|s|/2, |D + θs/2|)`. For `0 ≤ D ≤ 81/100`, `0 ≤ θ ≤ 1`, `0 ≤ δ < 1`, some window of four consecutive
points `δ + j, …, δ + j + 3` (`−4 ≤ j ≤ 1`) has `∑ g < 4`. We round `(D, θ, δ)` to the grid `(1/40)ℤ³` (kernel
check `gridOK_true`, window sum `≤ 5903/1600` there); each term moves by at most `1/80 + (5/2)/80 + (1/2)/80 = 1/20`.
-/

namespace CrossPolytope

/-- `g(s) = max(|s|/2, |D + θs/2|)`. -/
noncomputable def gW (D θ s : ℝ) : ℝ := max (|s| / 2) |D + θ * s / 2|

lemma grid_spec {a b c : ℕ} (ha : a < 34) (hb : b < 41) (hc : c < 41) :
    ∃ j : ℕ, j < 6 ∧ wsum a b c ((j : ℤ) - 4) ≤ 11806 := by
  have h := gridOK_true
  simp only [gridOK, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h a ha b hb c hc

lemma wterm_cast (Di Ti S : ℤ) :
    (wterm Di Ti S : ℝ) = 3200 * gW (Di / 40) (Ti / 40) (S / 40) := by
  rw [wterm, gW, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3200)]
  push_cast
  congr 1
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]; ring
  · rw [show (3200 : ℝ) = |3200| by norm_num, ← abs_mul]; congr 1; ring

/-- The Lipschitz estimate for `g`. -/
lemma gW_close {D θ s D0 θ0 s0 : ℝ} (hs : |s| ≤ 5) (hθ0 : 0 ≤ θ0) (hθ1 : θ0 ≤ 1) :
    |gW D θ s - gW D0 θ0 s0| ≤ |D - D0| + 5 / 2 * |θ - θ0| + |s - s0| / 2 := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have := abs_abs_sub_abs_le s s0
    rw [show |s| / 2 - |s0| / 2 = (|s| - |s0|) / 2 by ring, abs_div, abs_two]
    nlinarith [abs_nonneg (D - D0), abs_nonneg (θ - θ0)]
  · refine (abs_abs_sub_abs_le _ _).trans ?_
    have e : D + θ * s / 2 - (D0 + θ0 * s0 / 2) = (D - D0) + ((θ - θ0) * s) / 2 + (θ0 * (s - s0)) / 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    rw [abs_div, abs_div, abs_two, abs_mul, abs_mul, abs_of_nonneg hθ0]
    have h1 : |θ - θ0| * |s| ≤ |θ - θ0| * 5 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    have h2 : θ0 * |s - s0| ≤ |s - s0| := by nlinarith [abs_nonneg (s - s0)]
    linarith

lemma round_close (x : ℝ) : |x - round (40 * x) / 40| ≤ 1 / 80 := by
  have h := abs_sub_round (40 * x)
  have : x - round (40 * x) / 40 = (40 * x - round (40 * x)) / 40 := by ring
  rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  linarith

lemma round_bounds {x : ℝ} {n : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ n / 40) : 0 ≤ round (40 * x) ∧ round (40 * x) ≤ n := by
  have h := abs_sub_round (40 * x)
  rw [abs_le] at h
  constructor
  · have : (-1 : ℝ) < round (40 * x) := by linarith
    exact_mod_cast (show (-1 : ℤ) < round (40 * x) by exact_mod_cast this)
  · have : (round (40 * x) : ℝ) < n + 1 := by
      have : 40 * x ≤ n := by linarith [show 40 * x ≤ 40 * (n / 40) from by linarith]
      linarith
    have : round (40 * x) < n + 1 := by exact_mod_cast this
    omega

/-- **Lemma C-window** [Lean]. -/
theorem window {D θ δ : ℝ} (hD0 : 0 ≤ D) (hD : D ≤ 81 / 100) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) : ∃ j : ℤ, -4 ≤ j ∧ j ≤ 1 ∧
      gW D θ (δ + j) + gW D θ (δ + j + 1) + gW D θ (δ + j + 2) + gW D θ (δ + j + 3) < 4 := by
  set Di := round (40 * D)
  set Ti := round (40 * θ)
  set dI := round (40 * δ)
  obtain ⟨Di0, Di1⟩ := round_bounds hD0 (n := 33) (by linarith)
  obtain ⟨Ti0, Ti1⟩ := round_bounds hθ0 (n := 40) (by linarith)
  obtain ⟨dI0, dI1⟩ := round_bounds hδ0 (n := 40) (by linarith)
  obtain ⟨jn, hj6, hjw⟩ := grid_spec (a := Di.toNat) (b := Ti.toNat) (c := dI.toNat) (by omega) (by omega)
    (by omega)
  rw [Int.toNat_of_nonneg Di0, Int.toNat_of_nonneg Ti0, Int.toNat_of_nonneg dI0] at hjw
  set j : ℤ := (jn : ℤ) - 4
  refine ⟨j, by omega, by omega, ?_⟩
  have hTi0 : (0 : ℝ) ≤ Ti := by exact_mod_cast Ti0
  have hTi1 : (Ti : ℝ) ≤ 40 := by exact_mod_cast Ti1
  have hθg0 : (0 : ℝ) ≤ Ti / 40 := by positivity
  have hθg1 : (Ti : ℝ) / 40 ≤ 1 := by linarith
  have hj1 : (-4 : ℝ) ≤ j := by exact_mod_cast (show (-4 : ℤ) ≤ j by omega)
  have hj2 : (j : ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
  -- each term is within `1/20` of its grid value
  have term : ∀ i : ℤ, 0 ≤ i → i ≤ 3 →
      gW D θ (δ + j + i) ≤ (wterm Di Ti (dI + 40 * (j + i)) : ℝ) / 3200 + 1 / 20 := by
    intro i hi0 hi3
    have hi0' : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have hi3' : (i : ℝ) ≤ 3 := by exact_mod_cast hi3
    rw [wterm_cast]
    have hs : |δ + j + i| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have hc := gW_close (D := D) (θ := θ) (D0 := Di / 40) (s0 := ((dI + 40 * (j + i) : ℤ) : ℝ) / 40)
      hs hθg0 hθg1
    have e : δ + j + i - ((dI + 40 * (j + i) : ℤ) : ℝ) / 40 = δ - dI / 40 := by push_cast; ring
    rw [e] at hc
    have r1 : |D - Di / 40| ≤ 1 / 80 := round_close D
    have r2 : |θ - Ti / 40| ≤ 1 / 80 := round_close θ
    have r3 : |δ - dI / 40| ≤ 1 / 80 := round_close δ
    have := (abs_le.1 hc).2
    linarith
  have t0 := term 0 le_rfl (by norm_num)
  have t1 := term 1 (by norm_num) (by norm_num)
  have t2 := term 2 (by norm_num) (by norm_num)
  have t3 := term 3 (by norm_num) (by norm_num)
  have hw : (wsum Di Ti dI j : ℝ) ≤ 11806 := by exact_mod_cast hjw
  simp only [wsum] at hw
  push_cast at hw t0 t1 t2 t3
  simp only [add_zero] at t0
  linarith

end CrossPolytope
