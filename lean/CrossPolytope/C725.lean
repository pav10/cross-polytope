import CrossPolytope.Axis
import CrossPolytope.Window

/-!
# Proposition C-7-25 (paper §5.4)

Rows `1, 2, 3` (0-based) of a frame with frame lattice `Γ₇` or `Γ₂₅` have pairwise disjoint supports, so two of
them are axis rows. If rows `2, 3` are, Lemma C-axis (`axis_core`) gives `det Λ ≥ 1`. Otherwise (after exchanging
rows `2, 3`, a symmetry of `Γ`) rows `1, 2` are axis rows `±2e_a`, `±2e_b` and row `3` lives on the other two
columns `c, d`. The vectors `γ₀ + kγ₁ + n₁e₁ + n₂e₂` of the frame lattice, with `γ₀₀ = ρ` and
`γ₁ = (0, 1/2, 1/4, 1/4)`, give `φ(k) + g_k ≥ 2`, where the `φ(k)` of four consecutive `k` add up to at most `4`
(`pair_cover`), so `g_k + ⋯ + g_{k+3} ≥ 4`; and `g_k = g(±s_k)` with `D = ρ|D'| = det Λ`. Lemma C-window
(`window`) then forces `det Λ > 81/100`. In place of the paper's normalisation of `X₁`, a negative `D'` is handled
by `s ↦ −s`.
-/

open Matrix

namespace CrossPolytope

/-! ## Distances to `2ℤ` -/

lemma pair_cover (x : ℝ) : ∃ n m : ℤ, |x + 2 * n| + |x + 1 + 2 * m| ≤ 1 := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  rcases Int.even_or_odd ⌊x⌋ with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨-j, -j - 1, ?_⟩
    have : (⌊x⌋ : ℝ) = 2 * j := by rw [hj]; push_cast; ring
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨-j - 1, -j - 1, ?_⟩
    have : (⌊x⌋ : ℝ) = 2 * j + 1 := by rw [hj]; push_cast; ring
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma pair_cover_eps {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : ℝ) :
    ∃ n m : ℤ, |x + 2 * ε * n| + |x + ε + 2 * ε * m| ≤ 1 := by
  obtain ⟨n, m, h⟩ := pair_cover (ε * x)
  refine ⟨n, m, ?_⟩
  have e1 : x + 2 * ε * n = ε * (ε * x + 2 * n) := by linear_combination (-x) * eps_sq hε
  have e2 : x + ε + 2 * ε * m = ε * (ε * x + 1 + 2 * m) := by linear_combination (-x) * eps_sq hε
  rw [e1, e2, abs_eps_mul hε, abs_eps_mul hε]
  exact h

lemma abs_add_abs (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases abs_cases (a + b) with ⟨hab, hab2⟩ | ⟨hab, hab2⟩ <;>
    rcases abs_cases (a - b) with ⟨hab', hab3⟩ | ⟨hab', hab3⟩ <;>
    rw [ha, hb, hab, hab'] <;> rw [max_def] <;> split_ifs <;> linarith

/-! ## The window argument -/

/-- Four consecutive `g_k` with `g_k = g(±(b + k))` cannot all have sum `≥ 4` when `D ≤ 81/100`. -/
lemma window_contra (g : ℤ → ℝ) (h4 : ∀ k, 4 ≤ g k + g (k + 1) + g (k + 2) + g (k + 3)) {D θ base : ℝ}
    (hD0 : 0 ≤ D) (hD : D ≤ 81 / 100) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1)
    (hg : (∀ k : ℤ, g k = gW D θ (base + k)) ∨ ∀ k : ℤ, g k = gW D θ (-(base + k))) : False := by
  rcases hg with hg | hg
  · obtain ⟨j, -, -, hw⟩ := window hD0 hD hθ0 hθ (Int.fract_nonneg base) (Int.fract_lt_one base)
    have := h4 (j - ⌊base⌋)
    have e : ∀ i : ℤ, g (j - ⌊base⌋ + i) = gW D θ (Int.fract base + j + i) := fun i => by
      rw [hg, Int.fract]; push_cast; ring_nf
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    simp only [add_zero, Int.cast_zero] at e0
    push_cast at e1 e2 e3
    rw [e0, e1, e2, e3] at this
    linarith
  · obtain ⟨j, -, -, hw⟩ := window hD0 hD hθ0 hθ (Int.fract_nonneg (-base)) (Int.fract_lt_one (-base))
    have := h4 (⌊-base⌋ - j - 3)
    have e : ∀ i : ℤ, g (⌊-base⌋ - j - 3 + i) = gW D θ (Int.fract (-base) + j + (3 - i)) := fun i => by
      rw [hg, Int.fract]; push_cast; ring_nf
    have e0 : g (⌊-base⌋ - j - 3) = gW D θ (Int.fract (-base) + j + 3) := by
      rw [show ⌊-base⌋ - j - 3 = ⌊-base⌋ - j - 3 + 0 by ring, e]; norm_num
    have e1 : g (⌊-base⌋ - j - 3 + 1) = gW D θ (Int.fract (-base) + j + 2) := by rw [e]; norm_num
    have e2 : g (⌊-base⌋ - j - 3 + 2) = gW D θ (Int.fract (-base) + j + 1) := by rw [e]; norm_num
    have e3 : g (⌊-base⌋ - j - 3 + 3) = gW D θ (Int.fract (-base) + j + 0) := by rw [e]; norm_num
    rw [e0, e1, e2, e3, add_zero] at this
    linarith

/-! ## The window case -/

/-- The row permutation `(0, 3, 1, 2)`. -/
def rowPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2

lemma rowPerm_vals : rowPerm 0 = 0 ∧ rowPerm 1 = 3 ∧ rowPerm 2 = 1 ∧ rowPerm 3 = 2 := by decide

/-- **The window case** of Prop C-7-25: rows `1, 2` axis rows, row `3` with two nonzero entries. -/
theorem window_case {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) {γ0 : V} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ0 : γ0 ∈ frameLat B X) (hγ00 : γ0 0 = ρ) (hγ1 : (![0, 1 / 2, 1 / 4, 1 / 4] : V) ∈ frameLat B X)
    (h1 : (supp (X 1)).card = 1) (h2 : (supp (X 2)).card = 1) (h3 : (supp (X 3)).card = 2)
    (d12 : ∀ k, X 1 k * X 2 k = 0) (d13 : ∀ k, X 1 k * X 3 k = 0) (d23 : ∀ k, X 2 k * X 3 k = 0) :
    81 / 100 < ρ * |X.det| / 4 := by
  obtain ⟨a, z1, n1, a1⟩ := axis_row hX h1
  obtain ⟨b, z2, n2, a2⟩ := axis_row hX h2
  have hab : a ≠ b := by rintro rfl; exact mul_ne_zero n1 n2 (d12 a)
  have x3a : X 3 a = 0 := (mul_eq_zero.1 (d13 a)).resolve_left n1
  have x3b : X 3 b = 0 := (mul_eq_zero.1 (d23 b)).resolve_left n2
  obtain ⟨εa, hεa, hXa⟩ := eq_two_eps a1
  obtain ⟨εb, hεb, hXb⟩ := eq_two_eps a2
  -- the frame lattice vectors
  set γ1 : V := ![0, 1 / 2, 1 / 4, 1 / 4]
  have mem : ∀ k n1 n2 : ℤ, γ0 + (k : ℝ) • γ1 + (n1 : ℝ) • (Pi.single 1 1 : V) + (n2 : ℝ) • (Pi.single 2 1 : V) ∈
      frameLat B X := fun k n1 n2 =>
    frameLat_add (frameLat_add (frameLat_add hγ0 (frameLat_zsmul _ hγ1)) (frameLat_zsmul _ (frameLat_single hX 1)))
      (frameLat_zsmul _ (frameLat_single hX 2))
  have key : ∀ c d : Fin 4, c ≠ d → (Finset.univ \ {a, b} : Finset (Fin 4)) = {c, d} → X 3 c ≠ 0 → X 3 d ≠ 0 →
      |X 3 d| ≤ |X 3 c| → 81 / 100 < ρ * |X.det| / 4 := by
    intro c d hcd hT nc nd hle
    obtain ⟨hc', hd'⟩ := compl_mem hT
    have hsum := sum_split hab hcd hT
    -- the determinant
    obtain ⟨p0, p1, p2, p3⟩ := rowPerm_vals
    set X' := X.submatrix rowPerm id
    have hX' : |X'.det| = |X.det| := by
      rw [det_permute, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign rowPerm) with h | h <;> rw [h] <;> simp
    have hdet := det_axis (X := X') (a := a) (b := b) (c := c) (d := d)
      (fun k hk => by simp [X', p2, z1 k hk]) (fun k hk => by simp [X', p3, z2 k hk])
      (by simpa [X', p2] using n1) (by simpa [X', p3] using n2) (by simpa [X', p2] using a1)
      (by simpa [X', p3] using a2) hab hcd hT
    simp only [X', submatrix_apply, id, p0, p1] at hdet
    set m := X 0 c * X 3 d - X 0 d * X 3 c
    have hXm : |X.det| = 4 * |m| := by
      rw [← hX']
      have : |X'.det| ^ 2 = (4 * |m|) ^ 2 := by rw [sq_abs, hdet, mul_pow, sq_abs]; ring
      exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 this
    rw [hXm]
    by_contra hcon
    push Not at hcon
    -- row 3 on the columns `c, d`
    have hl3 : |X 3 c| + |X 3 d| = 2 := by
      have := (hX.2 3).2; unfold l1 at this; rw [hsum, x3a, x3b] at this; simpa using this
    set Yc := |X 3 c|
    set Yd := |X 3 d|
    have hYd : 0 < Yd := abs_pos.2 nd
    obtain ⟨εc, hεc, hXc⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ X 3 c = ε * Yc := by
      rcases abs_cases (X 3 c) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨1, Or.inl rfl, by simp only [Yc, h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by simp only [Yc, h]; ring⟩
    obtain ⟨εd, hεd, hXd⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ X 3 d = ε * Yd := by
      rcases abs_cases (X 3 d) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨1, Or.inl rfl, by simp only [Yd, h]; ring⟩
      · exact ⟨-1, Or.inr rfl, by simp only [Yd, h]; ring⟩
    -- the coordinates of `cX`
    set A0 := ρ * X 0 a + γ0 1 * X 1 a
    set B0 := ρ * X 0 b + γ0 2 * X 2 b
    set g : ℤ → ℝ := fun k =>
      |ρ * X 0 c + (γ0 3 + k / 4) * X 3 c| + |ρ * X 0 d + (γ0 3 + k / 4) * X 3 d|
    have adm : ∀ k n1 n2 : ℤ, 2 ≤ |A0 + k * εa + 2 * εa * n1| + |B0 + k * εb / 2 + 2 * εb * n2| + g k := by
      intro k n1 n2
      have hv := mem k n1 n2
      have h0 : γ0 + (k : ℝ) • γ1 + (n1 : ℝ) • (Pi.single 1 1 : V) + (n2 : ℝ) • (Pi.single 2 1 : V) ≠ 0 := by
        intro h0; have := congrFun h0 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, γ1, Pi.single_apply, hγ00, Pi.zero_apply] at this
        norm_num at this; linarith
      have h2' := hB.two_le hv (vecMul_ne_zero hX.1 h0)
      have hco : ∀ j, ((γ0 + (k : ℝ) • γ1 + (n1 : ℝ) • (Pi.single 1 1 : V) + (n2 : ℝ) • (Pi.single 2 1 : V))
          ᵥ* X) j = (γ0 0) * X 0 j + (γ0 1 + k / 2 + n1) * X 1 j + (γ0 2 + k / 4 + n2) * X 2 j +
            (γ0 3 + k / 4) * X 3 j := by
        intro j
        simp only [γ1, vecMul, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        norm_num; ring
      unfold l1 at h2'
      rw [hsum, hco, hco, hco, hco, hγ00, z1 b hab.symm, z1 c hc'.1, z1 d hd'.1, z2 a hab, z2 c hc'.2,
        z2 d hd'.2, x3a, x3b] at h2'
      have ea : ρ * X 0 a + (γ0 1 + k / 2 + n1) * X 1 a + (γ0 2 + k / 4 + n2) * 0 + (γ0 3 + k / 4) * 0 =
          A0 + k * εa + 2 * εa * n1 := by simp only [A0, hXa]; ring
      have eb : ρ * X 0 b + (γ0 1 + k / 2 + n1) * 0 + (γ0 2 + k / 4 + n2) * X 2 b + (γ0 3 + k / 4) * 0 =
          B0 + k * εb / 2 + 2 * εb * n2 := by simp only [B0, hXb]; ring
      rw [ea, eb] at h2'
      simp only [g, mul_zero, add_zero] at h2' ⊢
      linarith
    have h4 : ∀ k, 4 ≤ g k + g (k + 1) + g (k + 2) + g (k + 3) := by
      intro k
      obtain ⟨na, ma, hA1⟩ := pair_cover_eps hεa (A0 + k * εa)
      obtain ⟨na', ma', hA2⟩ := pair_cover_eps hεa (A0 + (k + 2) * εa)
      obtain ⟨nb, mb, hB1⟩ := pair_cover_eps hεb (B0 + k * εb / 2)
      obtain ⟨nb', mb', hB2⟩ := pair_cover_eps hεb (B0 + (k + 1) * εb / 2)
      have q0 := adm k na nb
      have q1 := adm (k + 1) ma nb'
      have q2 := adm (k + 2) na' mb
      have q3 := adm (k + 3) ma' mb'
      push_cast at q0 q1 q2 q3
      have r1 : A0 + (k + 1) * εa = A0 + k * εa + εa := by ring
      have r3 : A0 + (k + 3) * εa = A0 + (k + 2) * εa + εa := by ring
      have s2 : B0 + (k + 2) * εb / 2 = B0 + k * εb / 2 + εb := by ring
      have s3 : B0 + (k + 3) * εb / 2 = B0 + (k + 1) * εb / 2 + εb := by ring
      rw [r1] at q1; rw [r3] at q3; rw [s2] at q2; rw [s3] at q3
      linarith
    -- `g_k = g(±s_k)`
    set θ := (Yc - Yd) / 2
    set xc := εc * X 0 c
    set xd := εd * X 0 d
    set D2 := xc * Yd - xd * Yc
    set base := 2 * ρ * (xc + xd) + 4 * γ0 3
    have hm : |m| = |D2| := by
      have : m = εc * εd * D2 := by
        simp only [m, D2, xc, xd, hXc, hXd]
        linear_combination (-(X 0 c * εd * Yd)) * eps_sq hεc + (X 0 d * εc * Yc) * eps_sq hεd
      rw [this, abs_mul, abs_mul]
      rcases hεc with h | h <;> rcases hεd with h' | h' <;> simp [h, h']
    have hg : ∀ k : ℤ, g k = max (|base + k| / 2) |ρ * D2 + θ * (base + k) / 2| := by
      intro k
      set c3 : ℝ := γ0 3 + k / 4
      have e1 : |ρ * X 0 c + c3 * X 3 c| = |ρ * xc + c3 * Yc| := by
        rw [← abs_eps_mul hεc]; congr 1; simp only [xc, hXc]; linear_combination (c3 * Yc) * eps_sq hεc
      have e2 : |ρ * X 0 d + c3 * X 3 d| = |ρ * xd + c3 * Yd| := by
        rw [← abs_eps_mul hεd]; congr 1; simp only [xd, hXd]; linear_combination (c3 * Yd) * eps_sq hεd
      change |ρ * X 0 c + c3 * X 3 c| + |ρ * X 0 d + c3 * X 3 d| = _
      rw [e1, e2, abs_add_abs]
      congr 1
      · rw [show ρ * xc + c3 * Yc + (ρ * xd + c3 * Yd) = (base + k) / 2 by
          simp only [base, c3]; linear_combination (γ0 3 + k / 4) * hl3]
        rw [abs_div, abs_two]
      · congr 1
        simp only [base, c3, θ, D2]; linear_combination (ρ * xd - ρ * xc) * hl3 / 2
    have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by simp only [θ]; linarith [abs_nonneg (X 3 c)]
    rcases le_or_gt 0 D2 with hD | hD
    · refine window_contra g h4 (D := ρ * D2) (θ := θ) (base := base) (by positivity) ?_ hθ0 hθ1
        (Or.inl fun k => by rw [hg k, gW])
      rw [hm, abs_of_nonneg hD] at hcon; linarith
    · refine window_contra g h4 (D := -(ρ * D2)) (θ := θ) (base := base) (by nlinarith) ?_ hθ0 hθ1
        (Or.inr fun k => by
          rw [hg k, gW, abs_neg]
          congr 1
          rw [← abs_neg]; ring_nf)
      rw [hm, abs_of_neg hD] at hcon; linarith
  -- choose the order of `c, d`
  obtain ⟨c, d, hcd, hT⟩ := compl_pair hab
  obtain ⟨hc', hd'⟩ := compl_mem hT
  have hsub : supp (X 3) ⊆ {c, d} := by
    intro k hk
    have hk0 := mem_supp.1 hk
    rcases compl_cases (k := k) hT with h | h | h | h
    · exact absurd (h ▸ x3a) hk0
    · exact absurd (h ▸ x3b) hk0
    · simp [h]
    · simp [h]
  have heq : supp (X 3) = {c, d} := Finset.eq_of_subset_of_card_le hsub (by rw [h3, Finset.card_pair hcd])
  have nc : X 3 c ≠ 0 := mem_supp.1 (by rw [heq]; simp)
  have nd : X 3 d ≠ 0 := mem_supp.1 (by rw [heq]; simp)
  rcases le_total |X 3 d| |X 3 c| with h | h
  · exact key c d hcd hT nc nd h
  · exact key d c hcd.symm (by rw [hT, Finset.pair_comm]) nd nc h

/-! ## Proposition C-7-25 -/

/-- The common argument for strata `7` and `25`, from their data. -/
theorem c725_common {s : Fin 39} {B X : Mat} (hB : Admissible B) (hX : IsFrame B X) (hst : InStratum B X s)
    {α β γ0 : V} {ρ p dP : ℝ} (hpP : (stP s : ℝ) = p) (hρ : 0 < ρ) (hρp : ρ * p = 4)
    (hα : α ∈ stratumLat s) (hβ : β ∈ stratumLat s) (hγ0 : γ0 ∈ stratumLat s) (hγ00 : γ0 0 = ρ)
    (hγ1 : (![0, 1 / 2, 1 / 4, 1 / 4] : V) ∈ stratumLat s) (hh : (![0, 0, 1 / 2, 1 / 2] : V) ∈ stratumLat s)
    (hdP : α 0 * β 1 - α 1 * β 0 = dP) (hdP0 : 0 < dP) (haxis : 81 / 100 < 2 / (dP * p))
    (hsym : symOK s 1 = true) (wit : witOK s 1 2 = true ∧ witOK s 1 3 = true ∧ witOK s 2 3 = true) :
    81 / 100 < |B.det| := by
  obtain ⟨Y, hY, he⟩ := inStratum_normal hX hst
  have hdetY := abs_det_frame hB.1 hY he
  rw [hpP] at hdetY
  have hp : 0 < p := by nlinarith
  have w : ∀ i j : Fin 4, witOK s i j = true → ∀ k, Y i k * Y j k = 0 :=
    fun i j h k => forced_disjoint hB hY he h k
  have d12 := supp_disjoint (w 1 2 wit.1)
  have d13 := supp_disjoint (w 1 3 wit.2.1)
  have d23 := supp_disjoint (w 2 3 wit.2.2)
  have n1 := (supp_nonempty (hY.2 1).2).card_pos
  have n2 := (supp_nonempty (hY.2 2).2).card_pos
  have n3 := (supp_nonempty (hY.2 3).2).card_pos
  have hsum : (supp (Y 1)).card + (supp (Y 2)).card + (supp (Y 3)).card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨d13, d23⟩)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hwin : ∀ Z : Mat, IsFrame B Z → frameLat B Z = stratumLat s → |Z.det| = |Y.det| →
      (supp (Z 1)).card = 1 → (supp (Z 2)).card = 1 → (supp (Z 3)).card = 2 → (∀ k, Z 1 k * Z 2 k = 0) →
      (∀ k, Z 1 k * Z 3 k = 0) → (∀ k, Z 2 k * Z 3 k = 0) → 81 / 100 < |B.det| := by
    intro Z hZ heZ hdZ c1 c2 c3 e12 e13 e23
    have := window_case hB hZ hρ (heZ ▸ hγ0) hγ00 (heZ ▸ hγ1) c1 c2 c3 e12 e13 e23
    rw [hdZ, hdetY] at this
    have : ρ * (p * |B.det|) / 4 = |B.det| := by
      rw [show ρ * (p * |B.det|) / 4 = (ρ * p) * |B.det| / 4 by ring, hρp]; ring
    linarith
  by_cases c2 : (supp (Y 2)).card = 1
  · by_cases c3 : (supp (Y 3)).card = 1
    · have := axis_core hB hY (he ▸ hα) (he ▸ hβ) (he ▸ hh) (by rw [hdP]; exact hdP0.ne') c2 c3 (w 2 3 wit.2.2)
      rw [hdP, abs_of_pos hdP0, hdetY] at this
      have : 2 / (dP * p) ≤ |B.det| := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    · exact hwin Y hY he rfl (by omega) c2 (by omega) (w 1 2 wit.1) (w 1 3 wit.2.1) (w 2 3 wit.2.2)
  · -- exchange rows `2, 3`
    have hP := spermZ_signed 1 0
    obtain ⟨hZ, heZ⟩ := frame_perm hY hP (he.trans (stratum_sym hsym))
    have pv : permFun 1 = ![0, 1, 3, 2] := by decide
    have r1 := spermZ_mul_row 1 Y 1
    have r2 := spermZ_mul_row 1 Y 2
    have r3 := spermZ_mul_row 1 Y 3
    rw [pv] at r1 r2 r3
    simp only [cons_val] at r1 r2 r3
    refine hwin _ hZ heZ (by rw [det_mul, abs_mul, hP.abs_det, one_mul]) (by rw [r1]; omega) (by rw [r2]; omega)
      (by rw [r3]; omega) (fun k => by rw [r1, r2]; exact w 1 3 wit.2.1 k)
      (fun k => by rw [r1, r3]; exact w 1 2 wit.1 k) (fun k => by rw [r2, r3, mul_comm]; exact w 2 3 wit.2.2 k)

theorem c725_data :
    memOK 7 ![4, 0, 0, 0] = true ∧ memOK 7 ![0, 2, 1, 1] = true ∧ memOK 7 ![0, 0, 2, 2] = true ∧
    memOK 25 ![4, 2, 1, 5] = true ∧ memOK 25 ![0, 4, 2, 2] = true ∧ memOK 25 ![4, 10, 5, 1] = true ∧
    memOK 25 ![0, 0, 4, 4] = true ∧ stP 7 = 4 ∧ stP 25 = 8 ∧ symOK 7 1 = true ∧ symOK 25 1 = true ∧
    (witOK 7 1 2 = true ∧ witOK 7 1 3 = true ∧ witOK 7 2 3 = true) ∧
    (witOK 25 1 2 = true ∧ witOK 25 1 3 = true ∧ witOK 25 2 3 = true) := by
  decide +kernel

/-- **Proposition C-7-25** [Lean]: every admissible lattice with a frame in stratum `7` or `25` has determinant
greater than `81/100`. -/
theorem prop_C7_25 {s : Fin 39} (hs : s = 7 ∨ s = 25) {B X : Mat} (hB : Admissible B) (hX : IsFrame B X)
    (hst : InStratum B X s) : 81 / 100 < |B.det| := by
  obtain ⟨m7a, m7b, m7h, m25a, m25b, m25c, m25h, p7, p25, sy7, sy25, w7, w25⟩ := c725_data
  have mem : ∀ {s : Fin 39} {p : ℝ} {r : Fin 4 → ℤ} {v : V}, (stP s : ℝ) = p → p ≠ 0 → memOK s r = true →
      (∀ i, (r i : ℝ) = p * v i) → v ∈ stratumLat s := fun hp hp0 hr hv => by
    have := memOK_sound hr
    rwa [hp, vec_eq _ _ _ hv hp0] at this
  rcases hs with rfl | rfl
  · have hp : (stP 7 : ℝ) = 4 := by rw [p7]; norm_num
    exact c725_common hB hX hst (α := ![1, 0, 0, 0]) (β := ![0, 1 / 2, 1 / 4, 1 / 4]) (γ0 := ![1, 0, 0, 0])
      (ρ := 1) (dP := 1 / 2) hp one_pos (by norm_num)
      (mem hp (by norm_num) m7a fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m7b fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m7a fun i => by fin_cases i <;> norm_num) (by norm_num)
      (mem hp (by norm_num) m7b fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m7h fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
      sy7 w7
  · have hp : (stP 25 : ℝ) = 8 := by rw [p25]; norm_num
    exact c725_common hB hX hst (α := ![1 / 2, 1 / 4, 1 / 8, 5 / 8]) (β := ![0, 1 / 2, 1 / 4, 1 / 4])
      (γ0 := ![1 / 2, 5 / 4, 5 / 8, 1 / 8]) (ρ := 1 / 2) (dP := 1 / 4) hp (by norm_num) (by norm_num)
      (mem hp (by norm_num) m25a fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m25b fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m25c fun i => by fin_cases i <;> norm_num) (by norm_num)
      (mem hp (by norm_num) m25b fun i => by fin_cases i <;> norm_num)
      (mem hp (by norm_num) m25h fun i => by fin_cases i <;> norm_num) (by norm_num) (by norm_num) (by norm_num)
      sy25 w25

end CrossPolytope
