import Mathlib

/-! Kernel check of the grid of Lemma C-window (paper §5.4): at every point `(D, θ, δ) = (Di, Ti, d)/40` with
`0 ≤ Di ≤ 33`, `0 ≤ Ti, d ≤ 40`, some window `j ∈ {−4, …, 1}` has `3200 · W_j ≤ 11806`, i.e. `W_j ≤ 5903/1600`
(`3200 g(s) = max(40|S|, |80 Di + Ti S|)` with `S = 40 s`). About 3 minutes of kernel time. -/
namespace CrossPolytope
/-- `3200 g(S/40)` at the grid point. -/
def wterm (Di Ti S : ℤ) : ℤ := max (40 * |S|) |80 * Di + Ti * S|
def wsum (Di Ti d j : ℤ) : ℤ :=
  wterm Di Ti (d + 40 * j) + wterm Di Ti (d + 40 * (j + 1)) + wterm Di Ti (d + 40 * (j + 2)) +
    wterm Di Ti (d + 40 * (j + 3))
def gridOK : Bool :=
  (List.range 34).all fun Di => (List.range 41).all fun Ti => (List.range 41).all fun d =>
    (List.range 6).any fun j => decide (wsum Di Ti d ((j : ℤ) - 4) ≤ 11806)
set_option maxHeartbeats 0 in
theorem gridOK_true : gridOK = true := by decide +kernel
end CrossPolytope
