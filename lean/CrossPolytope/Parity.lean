import CrossPolytope.Basic

/-!
# Lemma E1-parity (paper §6.1; Aurich [Au, Lemma 6.1])

Let `m` and `n` be minimal vectors of an admissible lattice `Λ` with `m ≠ ±n` and `m − n ∈ 2Λ`. Then `m` and
`n` have disjoint supports: `m_k n_k = 0` for `k = 1, …, 4`.
-/

namespace CrossPolytope

/-- Equality in the triangle inequality, coordinatewise: if `‖x + y‖ ≥ ‖x‖ + ‖y‖`, then
`|x_k + y_k| = |x_k| + |y_k|` for every `k`. -/
lemma abs_add_eq_of_l1 {x y : V} (h : l1 x + l1 y ≤ l1 (x + y)) (k : Fin 4) :
    |x k + y k| = |x k| + |y k| := by
  have hle : ∀ i ∈ Finset.univ, |(x + y) i| ≤ |x i| + |y i| := fun i _ => abs_add_le _ _
  have heq : ∑ i, |(x + y) i| = ∑ i, (|x i| + |y i|) := by
    apply le_antisymm (Finset.sum_le_sum hle)
    rw [Finset.sum_add_distrib]
    exact h
  exact (Finset.sum_eq_sum_iff_of_le hle).1 heq k (Finset.mem_univ k)

lemma mul_eq_zero_of_abs {a b : ℝ} (h1 : |a + b| = |a| + |b|) (h2 : |a + -b| = |a| + |-b|) :
    a * b = 0 := by
  rw [abs_neg] at h2
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rcases abs_cases (a + b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases (a + -b) with ⟨hab', _⟩ | ⟨hab', _⟩ <;> nlinarith

/-- **Lemma E1-parity.** -/
theorem parity {B : Mat} (hB : Admissible B) {m n : V} (hm : m ∈ minVecs B) (hn : n ∈ minVecs B)
    (h1 : m ≠ n) (h2 : m ≠ -n) (h : ∃ w ∈ lat B, m - n = (2 : ℝ) • w) (k : Fin 4) :
    m k * n k = 0 := by
  obtain ⟨w, hw, hmn⟩ := h
  have hm' : m = (2 : ℝ) • w + n := by rw [← hmn]; abel
  have hw0 : w ≠ 0 := by rintro rfl; apply h1; simpa using hm'
  have hwn0 : w + n ≠ 0 := by
    intro h0
    apply h2
    have : w = -n := eq_neg_of_add_eq_zero_left h0
    rw [hm', this]
    funext i; simp; ring
  have hsum : m + n = (2 : ℝ) • (w + n) := by
    rw [hm']; funext i; simp; ring
  -- `‖m − n‖ ≥ 4` and `‖m + n‖ ≥ 4`
  have hA : 4 ≤ l1 (m + -n) := by
    rw [← sub_eq_add_neg, hmn, l1_smul]
    have := hB.two_le hw hw0
    norm_num; linarith
  have hS : 4 ≤ l1 (m + n) := by
    rw [hsum, l1_smul]
    have := hB.two_le (add_mem_lat hw hn.1) hwn0
    norm_num; linarith
  have hm2 := hm.2
  have hn2 := hn.2
  have e1 := abs_add_eq_of_l1 (x := m) (y := n) (by linarith) k
  have e2 := abs_add_eq_of_l1 (x := m) (y := -n) (by rw [l1_neg]; linarith) k
  simp only [Pi.neg_apply] at e2
  exact mul_eq_zero_of_abs e1 e2

end CrossPolytope
