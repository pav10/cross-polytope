import Mathlib
import CrossPolytope.MassAffine
import CrossPolytope.BoxSound

/-!
# The algebra of Lemma D2-affine

For real `4 × 4` tables `X` (the midpoint) and `D` (the error) with `|D| ≤ E` entrywise:
`det (X + D) = det X + Σ cof(X)_ij D_ij + Q`, where `Q` collects the Laplace terms with two, three or four rows from
`D`, grouped as in `verify/determinant14.hpp`, and `|Q| ≤ errR X E`, the real form of `MassBox.errT`.
-/

open Finset

namespace MassBox

/-- The cofactor of `MassBox.cof`, for any table. -/
def cofG {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (i j : ℕ) : R :=
  let a := (i + 1) % 4; let b := (i + 2) % 4; let c := (i + 3) % 4
  let p := (j + 1) % 4; let q := (j + 2) % 4; let r := (j + 3) % 4
  let v := A a p * (A b q * A c r - A b r * A c q) +
    A a q * (A b r * A c p - A b p * A c r) +
    A a r * (A b p * A c q - A b q * A c p)
  if (i + j) % 2 = 1 then -v else v

lemma cof_eq (x : Array Int) (i j : ℕ) : cof x i j = cofG (at4 x) i j := rfl

lemma cofG_cast (A : ℕ → ℕ → ℤ) (i j : ℕ) : ((cofG A i j : ℤ) : ℝ) = cofG (fun a b => (A a b : ℝ)) i j := by
  unfold cofG; split_ifs <;> push_cast <;> ring

/-- A `2 × 2` minor. -/
def m2 (A : ℕ → ℕ → ℝ) (a b i j : ℕ) : ℝ := A a i * A b j - A a j * A b i

/-- `(-1)^n`. -/
def sgn2 (n : ℕ) : ℝ := if n % 2 = 1 then -1 else 1

/-- The Laplace terms with two rows (and, for rows `0, 1`, four rows) from `D`, in the grouping of `errT`. -/
noncomputable def q2 (X D : ℕ → ℕ → ℝ) : ℝ :=
  pairs4.foldl (fun acc (q : ℕ × ℕ × ℕ × ℕ) =>
    let (a, b, c, d) := q
    pairs4.foldl (fun acc (t : ℕ × ℕ × ℕ × ℕ) =>
      let (i, j, k, m) := t
      let acc := acc + sgn2 (a + b + i + j) * (m2 D a b i j * m2 X c d k m)
      if a = 0 ∧ b = 1 then acc + sgn2 (a + b + i + j) * (m2 D a b i j * m2 D c d k m) else acc) acc) 0

/-- All terms with at least two rows from `D`: `q2` and the three-row terms `Σ X_ij cof(D)_ij`. -/
noncomputable def qall (X D : ℕ → ℕ → ℝ) : ℝ :=
  (List.range 4).foldl (fun acc i => (List.range 4).foldl (fun acc j => acc + X i j * cofG D i j) acc) (q2 X D)

/-- The linear term. -/
noncomputable def linT (X D : ℕ → ℕ → ℝ) : ℝ :=
  (List.range 4).foldl (fun acc i => (List.range 4).foldl (fun acc j => acc + cofG X i j * D i j) acc) 0

/-- `errT` over the reals. -/
noncomputable def errR (x e : ℕ → ℕ → ℝ) : ℝ :=
  let two := pairs4.foldl (fun acc (q : ℕ × ℕ × ℕ × ℕ) =>
    let (a, b, c, d) := q
    pairs4.foldl (fun acc (t : ℕ × ℕ × ℕ × ℕ) =>
      let (i, j, k, m) := t
      let E := e a i * e b j + e a j * e b i
      let acc := acc + E * |x c k * x d m - x c m * x d k|
      if a = 0 ∧ b = 1 then acc + E * (e c k * e d m + e c m * e d k) else acc) acc) 0
  (List.range 4).foldl (fun acc i => (List.range 4).foldl (fun acc j =>
    let a := (i + 1) % 4; let b := (i + 2) % 4; let c := (i + 3) % 4
    (List.range 4).foldl (fun acc p =>
      if p = j then acc else
      let rest := (List.range 4).filter fun t => t ≠ j ∧ t ≠ p
      let q := rest.getD 0 0; let r := rest.getD 1 0
      acc + |x i j| * e a p * (e b q * e c r + e b r * e c q)) acc) acc) two

lemma iabs_eq (x : ℤ) : ((iabs x : ℤ) : ℝ) = |(x : ℝ)| := by
  unfold iabs; split_ifs with h
  · have : (x : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg this]; push_cast; ring
  · have : (0 : ℝ) ≤ x := by exact_mod_cast not_lt.mp h
    rw [abs_of_nonneg this]

/-! ## Folds -/

/-- A fold bound: steps that keep `|acc| ≤ acc'`. -/
lemma fold_bound {α : Type*} (F G : ℝ → α → ℝ) : ∀ (L : List α),
    (∀ t ∈ L, ∀ a a', |a| ≤ a' → |F a t| ≤ G a' t) → ∀ (a a' : ℝ), |a| ≤ a' → |L.foldl F a| ≤ L.foldl G a'
  | [], _, _, _, h => h
  | t :: L, hFG, a, a', h => fold_bound F G L (fun t' ht' => hFG t' (List.mem_cons_of_mem _ ht')) _ _
      (hFG t (List.mem_cons_self ..) a a' h)

/-- A fold of casts. -/
lemma fold_cast {α : Type*} (F : ℤ → α → ℤ) (G : ℝ → α → ℝ) (hFG : ∀ t a, ((F a t : ℤ) : ℝ) = G a t) :
    ∀ (L : List α) (a : ℤ), ((L.foldl F a : ℤ) : ℝ) = L.foldl G (a : ℝ)
  | [], _ => rfl
  | t :: L, a => by rw [List.foldl_cons, List.foldl_cons, fold_cast F G hFG L, hFG]

/-- A fold that adds `f t` is `a + Σ f`. -/
lemma fold_add {α : Type*} (f : α → ℝ) : ∀ (L : List α) (a : ℝ), L.foldl (fun acc t => acc + f t) a = a + (L.map f).sum
  | [], a => by simp
  | t :: L, a => by rw [List.foldl_cons, fold_add f L, List.map_cons, List.sum_cons]; ring

lemma fold_mono {α : Type*} (F G : ℝ → α → ℝ) (hFG : ∀ t a a', a ≤ a' → F a t ≤ G a' t) :
    ∀ (L : List α) (a a' : ℝ), a ≤ a' → L.foldl F a ≤ L.foldl G a'
  | [], _, _, h => h
  | t :: L, a, a', h => fold_mono F G hFG L _ _ (hFG t a a' h)

/-! ## The bounds -/

variable {D E : ℕ → ℕ → ℝ}

lemma m2_bound (hD : ∀ i < 4, ∀ j < 4, |D i j| ≤ E i j) {a b i j : ℕ} (ha : a < 4) (hb : b < 4) (hi : i < 4)
    (hj : j < 4) : |m2 D a b i j| ≤ E a i * E b j + E a j * E b i := by
  unfold m2
  have h1 := hD a ha i hi; have h2 := hD b hb j hj; have h3 := hD a ha j hj; have h4 := hD b hb i hi
  calc |D a i * D b j - D a j * D b i| ≤ |D a i * D b j| + |D a j * D b i| := abs_sub _ _
    _ = |D a i| * |D b j| + |D a j| * |D b i| := by rw [abs_mul, abs_mul]
    _ ≤ _ := add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
        (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3))

lemma sgn2_abs (n : ℕ) (y : ℝ) : |sgn2 n * y| = |y| := by
  unfold sgn2; split_ifs <;> simp

theorem pairs4_lt : ∀ q ∈ pairs4, q.1 < 4 ∧ q.2.1 < 4 ∧ q.2.2.1 < 4 ∧ q.2.2.2 < 4 := by decide

lemma q2_bound (X : ℕ → ℕ → ℝ) (hD : ∀ i < 4, ∀ j < 4, |D i j| ≤ E i j) :
    |q2 X D| ≤ pairs4.foldl (fun acc (q : ℕ × ℕ × ℕ × ℕ) =>
    let (a, b, c, d) := q
    pairs4.foldl (fun acc (t : ℕ × ℕ × ℕ × ℕ) =>
      let (i, j, k, m) := t
      let E' := E a i * E b j + E a j * E b i
      let acc := acc + E' * |X c k * X d m - X c m * X d k|
      if a = 0 ∧ b = 1 then acc + E' * (E c k * E d m + E c m * E d k) else acc) acc) 0 := by
  unfold q2
  refine fold_bound _ _ _ (fun q hq a a' h => ?_) _ _ (by simp)
  obtain ⟨a0, b0, c0, d0⟩ := q
  obtain ⟨ha, hb, hc, hd⟩ := pairs4_lt _ hq
  refine fold_bound _ _ _ (fun t ht a a' h => ?_) _ _ h
  obtain ⟨i, j, k, m⟩ := t
  obtain ⟨hi, hj, hk, hm'⟩ := pairs4_lt _ ht
  simp only at ha hb hc hd hi hj hk hm' ⊢
  have hm := m2_bound hD ha hb hi hj
  have hE : 0 ≤ E a0 i * E b0 j + E a0 j * E b0 i := (abs_nonneg _).trans hm
  have t1 : |sgn2 (a0 + b0 + i + j) * (m2 D a0 b0 i j * m2 X c0 d0 k m)| ≤
      (E a0 i * E b0 j + E a0 j * E b0 i) * |X c0 k * X d0 m - X c0 m * X d0 k| := by
    rw [sgn2_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have base := (abs_add_le _ _).trans (add_le_add h t1)
  split_ifs
  · have t2 : |sgn2 (a0 + b0 + i + j) * (m2 D a0 b0 i j * m2 D c0 d0 k m)| ≤
        (E a0 i * E b0 j + E a0 j * E b0 i) * (E c0 k * E d0 m + E c0 m * E d0 k) := by
      rw [sgn2_abs, abs_mul]
      exact mul_le_mul hm (m2_bound hD hc hd hk hm') (abs_nonneg _) hE
    exact (abs_add_le _ _).trans (add_le_add base t2)
  · exact base

lemma t3 {d1 d2 d3 d4 d5 e1 e2 e3 e4 e5 : ℝ} (h1 : |d1| ≤ e1) (h2 : |d2| ≤ e2) (h3 : |d3| ≤ e3) (h4 : |d4| ≤ e4)
    (h5 : |d5| ≤ e5) : |d1 * (d2 * d3 - d4 * d5)| ≤ e1 * (e2 * e3 + e4 * e5) := by
  have : |d2 * d3 - d4 * d5| ≤ e2 * e3 + e4 * e5 := by
    calc |d2 * d3 - d4 * d5| ≤ |d2 * d3| + |d4 * d5| := abs_sub _ _
      _ = |d2| * |d3| + |d4| * |d5| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2))
          (mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4))
  rw [abs_mul]; exact mul_le_mul h1 this (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The permanent bound on a `3 × 3` cofactor. -/
lemma cofG_bound (hD : ∀ i < 4, ∀ j < 4, |D i j| ≤ E i j) (i j : ℕ) (hj : j < 4) :
    |cofG D i j| ≤ (List.range 4).foldl (fun acc p =>
      if p = j then acc else
      let rest := (List.range 4).filter fun t => t ≠ j ∧ t ≠ p
      acc + E ((i + 1) % 4) p * (E ((i + 2) % 4) (rest.getD 0 0) * E ((i + 3) % 4) (rest.getD 1 0) +
        E ((i + 2) % 4) (rest.getD 1 0) * E ((i + 3) % 4) (rest.getD 0 0))) 0 := by
  unfold cofG; simp only
  have ha : (i + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : (i + 2) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hc : (i + 3) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize (i + 1) % 4 = a at ha ⊢; generalize (i + 2) % 4 = b at hb ⊢; generalize (i + 3) % 4 = c at hc ⊢
  have K : ∀ p q r : ℕ, p < 4 → q < 4 → r < 4 →
      -(E a p * (E b q * E c r + E b r * E c q)) ≤ D a p * (D b q * D c r - D b r * D c q) ∧
      D a p * (D b q * D c r - D b r * D c q) ≤ E a p * (E b q * E c r + E b r * E c q) :=
    fun p q r hp hq hr => abs_le.mp (t3 (hD a ha p hp) (hD b hb q hq) (hD c hc r hr) (hD b hb r hr) (hD c hc q hq))
  have k0 := K 1 2 3 (by norm_num) (by norm_num) (by norm_num); have k1 := K 2 3 1 (by norm_num) (by norm_num) (by norm_num); have k2 := K 3 1 2 (by norm_num) (by norm_num) (by norm_num); have k3 := K 2 3 0 (by norm_num) (by norm_num) (by norm_num); have k4 := K 3 0 2 (by norm_num) (by norm_num) (by norm_num); have k5 := K 0 2 3 (by norm_num) (by norm_num) (by norm_num); have k6 := K 3 0 1 (by norm_num) (by norm_num) (by norm_num); have k7 := K 0 1 3 (by norm_num) (by norm_num) (by norm_num); have k8 := K 1 3 0 (by norm_num) (by norm_num) (by norm_num); have k9 := K 0 1 2 (by norm_num) (by norm_num) (by norm_num); have k10 := K 1 2 0 (by norm_num) (by norm_num) (by norm_num); have k11 := K 2 0 1 (by norm_num) (by norm_num) (by norm_num)
  interval_cases j <;> simp [List.range_succ] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **The remainder bound** of Lemma D2-affine. -/
theorem qall_bound (X : ℕ → ℕ → ℝ) (hD : ∀ i < 4, ∀ j < 4, |D i j| ≤ E i j) : |qall X D| ≤ errR X E := by
  unfold qall errR; simp only
  refine fold_bound _ _ _ (fun i _ a a' h => ?_) _ _ (q2_bound X hD)
  refine fold_bound _ _ _ (fun j hj a a' h => ?_) _ _ h
  have hj : j < 4 := List.mem_range.mp hj
  have hB := cofG_bound hD i j hj
  set B := (List.range 4).foldl (fun acc p =>
      if p = j then acc else
      let rest := (List.range 4).filter fun t => t ≠ j ∧ t ≠ p
      acc + E ((i + 1) % 4) p * (E ((i + 2) % 4) (rest.getD 0 0) * E ((i + 3) % 4) (rest.getD 1 0) +
        E ((i + 2) % 4) (rest.getD 1 0) * E ((i + 3) % 4) (rest.getD 0 0))) 0 with hBdef
  have e : (List.range 4).foldl (fun acc p =>
      if p = j then acc else
      let rest := (List.range 4).filter fun t => t ≠ j ∧ t ≠ p
      let q := rest.getD 0 0; let r := rest.getD 1 0
      acc + |X i j| * E ((i + 1) % 4) p * (E ((i + 2) % 4) q * E ((i + 3) % 4) r +
        E ((i + 2) % 4) r * E ((i + 3) % 4) q)) a' = a' + |X i j| * B := by
    rw [hBdef]; interval_cases j <;> simp [List.range_succ] <;> ring
  simp only at e ⊢
  rw [e]
  calc |a + X i j * cofG D i j| ≤ |a| + |X i j| * |cofG D i j| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ a' + |X i j| * B := add_le_add h (mul_le_mul_of_nonneg_left hB (abs_nonneg _))

/-- **The identity** of Lemma D2-affine: `det (X + D) = det X + Σ cof(X)_ij D_ij + Q`. -/
theorem det_expand (X D : ℕ → ℕ → ℝ) :
    BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j + D i j) =
      BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j) + linT X D + qall X D := by
  unfold qall q2 linT
  simp [pairs4, List.range_succ, cofG, m2, sgn2, BoxSearch.det4]
  ring

lemma linT_sub (X D D' : ℕ → ℕ → ℝ) : linT X (fun a b => D a b - D' a b) = linT X D - linT X D' := by
  unfold linT; simp [List.range_succ]; ring

/-- Nested folds over `range 4` as double sums. -/
lemma fold2 (f : ℕ → ℕ → ℝ) (a : ℝ) :
    (List.range 4).foldl (fun acc i => (List.range 4).foldl (fun acc j => acc + f i j) acc) a =
      a + ∑ i : Fin 4, ∑ j : Fin 4, f i j := by
  simp [List.range_succ, Fin.sum_univ_four]; ring

/-- Euler: `Σ cof(X)_ij X_ij = 4 det X`. -/
theorem euler (X : ℕ → ℕ → ℝ) : linT X X = 4 * BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j) := by
  unfold linT
  simp [List.range_succ, cofG, BoxSearch.det4]
  ring

/-- The expansion along row `0`. -/
theorem row0 (X : ℕ → ℕ → ℝ) :
    (List.range 4).foldl (fun acc j => acc + cofG X 0 j * X 0 j) 0 = BoxSearch.det4 (Matrix.of fun i j : Fin 4 => X i j) := by
  simp [List.range_succ, cofG, BoxSearch.det4]
  ring

lemma fold_cast' {α : Type*} {F : ℤ → α → ℤ} {G : ℝ → α → ℝ} {L : List α} {a : ℤ} {b : ℝ}
    (hab : (a : ℝ) = b) (hFG : ∀ t a, ((F a t : ℤ) : ℝ) = G a t) : ((L.foldl F a : ℤ) : ℝ) = L.foldl G b := by
  rw [← hab]; exact fold_cast F G hFG L a

/-- `errT` is `errR` of the casts. -/
theorem errT_cast (x e : Array Int) :
    ((errT x e : ℤ) : ℝ) = errR (fun a b => (at4 x a b : ℝ)) (fun a b => (at4 e a b : ℝ)) := by
  unfold errT errR
  simp only
  refine fold_cast' ?_ fun i a => ?_
  · refine fold_cast' (by simp) fun q a => ?_
    obtain ⟨a0, b0, c0, d0⟩ := q
    refine fold_cast' rfl fun t a => ?_
    obtain ⟨i, j, k, m⟩ := t
    simp only
    split_ifs <;> push_cast [iabs_eq] <;> rfl
  · refine fold_cast' rfl fun j a => ?_
    refine fold_cast' rfl fun p a => ?_
    split_ifs <;> push_cast [iabs_eq] <;> rfl

end MassBox
