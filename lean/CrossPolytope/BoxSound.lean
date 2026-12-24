import Mathlib
import CrossPolytope.BoxSearch

/-!
# Soundness of the box checker (paper §5.5, Lemmas D1-vertex and D1-closed)
-/

namespace BoxSearch

/-! ## Real multilinear polynomials -/

/-- The value of a multilinear polynomial with real coefficients (same recursion as `peval`). -/
noncomputable def polyR : List ℝ → List ℝ → ℝ
  | a, x :: xs => polyR (List.zipWith (fun p q => p + x * q) (a.take (a.length / 2)) (a.drop (a.length / 2))) xs
  | a, [] => a.headD 0

/-- The vertex values (same recursion as `evals`). -/
noncomputable def evalsR : List ℝ → List ℝ → List ℝ → List ℝ
  | a, l :: ls, h :: hs =>
    evalsR (List.zipWith (fun x y => x + l * y) (a.take (a.length / 2)) (a.drop (a.length / 2))) ls hs ++
      evalsR (List.zipWith (fun x y => x + h * y) (a.take (a.length / 2)) (a.drop (a.length / 2))) ls hs
  | a, _, _ => a

/-- `v` lies in the box `[lo, hi]` (coordinatewise; lengths are tracked separately). -/
def boxR : List ℝ → List ℝ → List ℝ → Prop
  | l :: ls, h :: hs, x :: xs => l ≤ x ∧ x ≤ h ∧ boxR ls hs xs
  | _, _, _ => True

theorem zw_swap (α β y : ℝ) : ∀ (a b c d : List ℝ),
    List.zipWith (fun u w => u + y * w) (List.zipWith (fun p q => α * p + β * q) a b)
        (List.zipWith (fun p q => α * p + β * q) c d) =
      List.zipWith (fun p q => α * p + β * q) (List.zipWith (fun u w => u + y * w) a c)
        (List.zipWith (fun u w => u + y * w) b d)
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | _ :: _, _ :: _, [], _ => by simp
  | _ :: _, _ :: _, _ :: _, [] => by simp
  | a :: as, b :: bs, c :: cs, d :: ds => by
    simp only [List.zipWith_cons_cons, List.cons.injEq]
    exact ⟨by ring, zw_swap α β y as bs cs ds⟩

/-- `polyR` is linear in the coefficients. -/
theorem polyR_comb (α β : ℝ) : ∀ (v b0 b1 : List ℝ), b0.length = b1.length →
    polyR (List.zipWith (fun p q => α * p + β * q) b0 b1) v = α * polyR b0 v + β * polyR b1 v
  | [], b0, b1, h => by
    cases b0 <;> cases b1 <;> simp_all [polyR]
  | y :: ys, b0, b1, h => by
    simp only [polyR, List.length_zipWith, h, min_self, List.take_zipWith, List.drop_zipWith]
    rw [zw_swap α β y]
    exact polyR_comb α β ys _ _ (by simp [h])

theorem polyR_lin (x : ℝ) (v b0 b1 : List ℝ) (h : b0.length = b1.length) :
    polyR (List.zipWith (fun p q => p + x * q) b0 b1) v = polyR b0 v + x * polyR b1 v := by
  have := polyR_comb 1 x v b0 b1 h
  simp only [one_mul] at this
  exact this

theorem mem_uIcc_affine {P0 P1 l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    P0 + x * P1 ∈ Set.uIcc (P0 + l * P1) (P0 + h * P1) := by
  rcases le_total 0 P1 with hp | hp
  · exact Set.mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)
  · exact Set.mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)

/-- **Lemma D1-vertex (1)** for multilinear polynomials: if all vertex values lie in an interval `S`,
so does the value at every point of the box. -/
theorem polyR_mem {S : Set ℝ} (hS : S.OrdConnected) : ∀ (lo hi v b : List ℝ),
    hi.length = lo.length → v.length = lo.length → b.length = 2 ^ lo.length → boxR lo hi v →
    (∀ y ∈ evalsR b lo hi, y ∈ S) → polyR b v ∈ S
  | [], hi, v, b, h1, h2, h3, _, hS' => by
    simp only [List.length_eq_zero_iff, List.length_nil, pow_zero] at h1 h2 h3
    subst h1 h2
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h3
    simpa [polyR, evalsR] using hS'
  | l :: ls, [], _, _, h1, _, _, _, _ => by simp at h1
  | l :: ls, _ :: _, [], _, _, h2, _, _, _ => by simp at h2
  | l :: ls, h :: hs, x :: xs, b, h1, h2, h3, hb, hS' => by
    simp only [List.length_cons, add_left_inj] at h1 h2
    obtain ⟨hl, hh, hb⟩ := hb
    have hk : b.length / 2 = 2 ^ ls.length := by rw [h3]; simp [pow_succ]
    have e0 : (b.take (b.length / 2)).length = 2 ^ ls.length := by simp [h3, pow_succ]
    have e1 : (b.drop (b.length / 2)).length = 2 ^ ls.length := by
      simp [h3, pow_succ]; omega
    simp only [evalsR, List.mem_append] at hS'
    have IH := fun (z : ℝ) (hz : ∀ y ∈ evalsR (List.zipWith (fun p q => p + z * q) (b.take (b.length / 2))
        (b.drop (b.length / 2))) ls hs, y ∈ S) =>
      polyR_mem hS ls hs xs _ h1 h2 (by simp [e0, e1]) hb hz
    have Al := IH l fun y hy => hS' y (Or.inl hy)
    have Ah := IH h fun y hy => hS' y (Or.inr hy)
    simp only [polyR]
    rw [polyR_lin _ _ _ _ (by rw [e0, e1])] at Al Ah ⊢
    exact hS.uIcc_subset Al Ah (mem_uIcc_affine hl hh)

/-! ## From integer to real values -/

theorem map_zw (f : ℤ → ℤ → ℤ) (g : ℝ → ℝ → ℝ) (hfg : ∀ a b, ((f a b : ℤ) : ℝ) = g a b) :
    ∀ (a b : List ℤ), (List.zipWith f a b).map (Int.cast : ℤ → ℝ) =
      List.zipWith g (a.map Int.cast) (b.map Int.cast)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by simp [hfg, map_zw f g hfg as bs]

theorem evals_cast : ∀ (lo hi a : List ℤ), (evals a lo hi).map (Int.cast : ℤ → ℝ) =
    evalsR (a.map Int.cast) (lo.map Int.cast) (hi.map Int.cast)
  | l :: ls, h :: hs, a => by
    simp only [evals, evalsR, List.map_append, List.map_cons, List.length_map, ← List.map_take,
      ← List.map_drop]
    rw [evals_cast ls hs, evals_cast ls hs, map_zw _ (fun x y => x + (l : ℝ) * y) (by intros; push_cast; ring),
      map_zw _ (fun x y => x + (h : ℝ) * y) (by intros; push_cast; ring)]
  | [], _, a => by simp [evals, evalsR]
  | _ :: _, [], a => by simp [evals, evalsR]

theorem peval_cast : ∀ (v a : List ℤ), ((peval a v : ℤ) : ℝ) = polyR (a.map Int.cast) (v.map Int.cast)
  | x :: xs, a => by
    simp only [peval, polyR, List.map_cons, List.length_map, ← List.map_take, ← List.map_drop]
    rw [peval_cast xs, map_zw _ (fun p q => p + (x : ℝ) * q) (by intros; push_cast; ring)]
  | [], a => by cases a <;> simp [peval, polyR]

/-! ## The determinant as a multilinear polynomial -/

/-- The explicit 4 × 4 determinant (the kernel evaluates it in `polyOK`). -/
def det4 {R : Type*} [CommRing R] (a : Matrix (Fin 4) (Fin 4) R) : R :=
  a 0 0 * (a 1 1 * (a 2 2 * a 3 3 - a 2 3 * a 3 2) - a 1 2 * (a 2 1 * a 3 3 - a 2 3 * a 3 1)
      + a 1 3 * (a 2 1 * a 3 2 - a 2 2 * a 3 1))
    - a 0 1 * (a 1 0 * (a 2 2 * a 3 3 - a 2 3 * a 3 2) - a 1 2 * (a 2 0 * a 3 3 - a 2 3 * a 3 0)
      + a 1 3 * (a 2 0 * a 3 2 - a 2 2 * a 3 0))
    + a 0 2 * (a 1 0 * (a 2 1 * a 3 3 - a 2 3 * a 3 1) - a 1 1 * (a 2 0 * a 3 3 - a 2 3 * a 3 0)
      + a 1 3 * (a 2 0 * a 3 1 - a 2 1 * a 3 0))
    - a 0 3 * (a 1 0 * (a 2 1 * a 3 2 - a 2 2 * a 3 1) - a 1 1 * (a 2 0 * a 3 2 - a 2 2 * a 3 0)
      + a 1 2 * (a 2 0 * a 3 1 - a 2 1 * a 3 0))

theorem det4_eq {R : Type*} [CommRing R] (a : Matrix (Fin 4) (Fin 4) R) : det4 a = a.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, det4]
  simp
  ring

/-- Real dot product with real coefficients. -/
noncomputable def dotRR (a v : List ℝ) : ℝ := (List.zipWith (· * ·) a v).sum

/-- The matrix with entries `c + a·v`, real data. -/
noncomputable def XR (E : Fin 4 → Fin 4 → ℝ × List ℝ) (v : List ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r k => (E r k).1 + dotRR (E r k).2 v

/-- Multi-affine functions of `n` real variables. -/
def MA : ℕ → (List ℝ → ℝ) → Prop
  | 0, _ => True
  | n + 1, F => (∀ x xs, F (x :: xs) = (1 - x) * F (0 :: xs) + x * F (1 :: xs)) ∧
      MA n (fun xs => F (0 :: xs)) ∧ MA n (fun xs => F (1 :: xs))

/-- The points of `{0,1}ⁿ`. -/
def verts01 {R : Type*} [Zero R] [One R] : ℕ → List (List R)
  | 0 => [[]]
  | n + 1 => (verts01 n).map (0 :: ·) ++ (verts01 n).map (1 :: ·)

/-- Multilinear interpolation: a multi-affine function is the polynomial of its values on `{0,1}ⁿ`. -/
theorem interp : ∀ (n : ℕ) (F : List ℝ → ℝ) (b : List ℝ), b.length = 2 ^ n → MA n F →
    (∀ w ∈ (verts01 n : List (List ℝ)), F w = polyR b w) → ∀ v : List ℝ, v.length = n → F v = polyR b v
  | 0, F, b, _, _, hw, v, hv => by
    rw [List.length_eq_zero_iff.1 hv]; exact hw [] (by simp [verts01])
  | n + 1, F, b, hb, hF, hw, x :: xs, hv => by
    obtain ⟨hF1, hF0', hF1'⟩ := hF
    have hk : b.length / 2 = 2 ^ n := by rw [hb]; simp [pow_succ]
    have e0 : (b.take (b.length / 2)).length = 2 ^ n := by simp [hb, pow_succ]
    have e1 : (b.drop (b.length / 2)).length = 2 ^ n := by simp [hb, pow_succ]; omega
    have hv' : xs.length = n := by simpa using hv
    have A0 := interp n _ _ e0 hF0' (fun w hw' => by
      have := hw (0 :: w) (by simp [verts01, hw'])
      rw [this]; simp only [polyR]; rw [polyR_lin _ _ _ _ (by rw [e0, e1])]; ring) xs hv'
    have A1 := interp n _ (List.zipWith (fun p q => p + 1 * q) (b.take (b.length / 2)) (b.drop (b.length / 2)))
      (by simp [e0, e1]) hF1' (fun w hw' => by
      have := hw (1 :: w) (by simp [verts01, hw'])
      rw [this]; simp only [polyR]) xs hv'
    rw [hF1, A0, A1]; simp only [polyR]
    rw [polyR_lin _ _ _ _ (by rw [e0, e1]), polyR_lin _ _ _ _ (by rw [e0, e1])]; ring

/-- Each coordinate occurs in at most one row. -/
def RowP (n : ℕ) (E : Fin 4 → Fin 4 → ℝ × List ℝ) : Prop :=
  ∀ j < n, ∃ r0 : Fin 4, ∀ r, r ≠ r0 → ∀ k, (E r k).2.getD j 0 = 0

theorem dotRR_cons (a : ℝ) (as : List ℝ) (x : ℝ) (xs : List ℝ) :
    dotRR (a :: as) (x :: xs) = a * x + dotRR as xs := by simp [dotRR]

/-- The data with the first parameter fixed to `x`. -/
noncomputable def fix1 (E : Fin 4 → Fin 4 → ℝ × List ℝ) (x : ℝ) : Fin 4 → Fin 4 → ℝ × List ℝ :=
  fun r k => ((E r k).1 + (E r k).2.headD 0 * x, (E r k).2.tail)

theorem XR_cons (E : Fin 4 → Fin 4 → ℝ × List ℝ) (hE : ∀ r k, (E r k).2 ≠ []) (x : ℝ) (xs : List ℝ) :
    XR E (x :: xs) = XR (fix1 E x) xs := by
  ext r k
  obtain ⟨a, as, h⟩ := List.exists_cons_of_ne_nil (hE r k)
  simp [XR, fix1, h, dotRR_cons]; ring

theorem det_XR_affine (E : Fin 4 → Fin 4 → ℝ × List ℝ) (hE : ∀ r k, (E r k).2 ≠ [])
    (r0 : Fin 4) (h0 : ∀ r, r ≠ r0 → ∀ k, (E r k).2.headD 0 = 0) (x : ℝ) (xs : List ℝ) :
    (XR E (x :: xs)).det = (1 - x) * (XR E (0 :: xs)).det + x * (XR E (1 :: xs)).det := by
  set M0 := XR E (0 :: xs)
  set D : Fin 4 → ℝ := fun k => (E r0 k).2.headD 0
  have hx : ∀ y, XR E (y :: xs) = M0.updateRow r0 (M0 r0 + y • D) := by
    intro y; ext r k
    obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil (hE r k)
    by_cases hr : r = r0
    · subst hr; simp [Matrix.updateRow_self, M0, XR, D, he, dotRR_cons]; ring
    · have := h0 r hr k
      simp only [he, List.headD_cons] at this
      simp [Matrix.updateRow_ne hr, M0, XR, he, dotRR_cons, this]
  rw [hx x, hx 1, Matrix.det_updateRow_add, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

theorem MA_det : ∀ (n : ℕ) (E : Fin 4 → Fin 4 → ℝ × List ℝ), (∀ r k, (E r k).2.length = n) → RowP n E →
    MA n (fun v => (XR E v).det)
  | 0, _, _, _ => trivial
  | n + 1, E, hl, hR => by
    have hE : ∀ r k, (E r k).2 ≠ [] := fun r k h => by simpa [h] using hl r k
    have hl' : ∀ x r k, (fix1 E x r k).2.length = n := fun x r k => by simp [fix1, hl r k]
    have hR' : ∀ x, RowP n (fix1 E x) := fun x j hj => by
      obtain ⟨r0, h⟩ := hR (j + 1) (by omega)
      refine ⟨r0, fun r hr k => ?_⟩
      have := h r hr k
      obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil (hE r k)
      simpa [fix1, he] using this
    obtain ⟨r0, h0⟩ := hR 0 (by omega)
    refine ⟨fun x xs => det_XR_affine E hE r0 (fun r hr k => ?_) x xs, ?_, ?_⟩
    · have := h0 r hr k
      obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil (hE r k)
      simpa [he] using this
    · simp only [XR_cons E hE]; exact MA_det n _ (hl' 0) (hR' 0)
    · simp only [XR_cons E hE]; exact MA_det n _ (hl' 1) (hR' 1)

/-! ## Linear forms on a box -/

/-- Real dot product of an integer list with a real list. -/
noncomputable def dotR (a : List ℤ) (v : List ℝ) : ℝ := dotRR (a.map Int.cast) v

theorem dotR_cons (a : ℤ) (as : List ℤ) (x : ℝ) (xs : List ℝ) :
    dotR (a :: as) (x :: xs) = a * x + dotR as xs := by simp [dotR, dotRR]

theorem lmin_le : ∀ (a lo hi : List ℤ) (v : List ℝ), lo.length = a.length → hi.length = a.length →
    v.length = a.length → boxR (lo.map Int.cast) (hi.map Int.cast) v →
    (lmin a lo hi : ℝ) ≤ dotR a v ∧ dotR a v ≤ lmax a lo hi
  | [], lo, hi, v, h1, h2, h3, _ => by
    simp only [List.length_nil, List.length_eq_zero_iff] at h1 h2 h3; subst h1 h2 h3
    simp [lmin, lmax, dotR, dotRR]
  | x :: as, l :: ls, h :: hs, y :: ys, h1, h2, h3, hb => by
    simp only [List.length_cons, add_left_inj] at h1 h2 h3
    obtain ⟨hl, hh, hb⟩ := hb
    obtain ⟨i1, i2⟩ := lmin_le as ls hs ys h1 h2 h3 hb
    have e1 : lmin (x :: as) (l :: ls) (h :: hs) = min (x * l) (x * h) + lmin as ls hs := by simp [lmin]
    have e2 : lmax (x :: as) (l :: ls) (h :: hs) = max (x * l) (x * h) + lmax as ls hs := by simp [lmax]
    rw [e1, e2, dotR_cons]; push_cast
    have hl' : (l : ℝ) ≤ y := hl
    have hh' : y ≤ (h : ℝ) := hh
    constructor
    · rcases le_total 0 (x : ℝ) with hx | hx
      · have : (x : ℝ) * l ≤ x * y := mul_le_mul_of_nonneg_left hl' hx
        linarith [min_le_left ((x : ℝ) * l) (x * h)]
      · have : (x : ℝ) * h ≤ x * y := mul_le_mul_of_nonpos_left hh' hx
        linarith [min_le_right ((x : ℝ) * l) (x * h)]
    · rcases le_total 0 (x : ℝ) with hx | hx
      · have : (x : ℝ) * y ≤ x * h := mul_le_mul_of_nonneg_left hh' hx
        linarith [le_max_right ((x : ℝ) * l) (x * h)]
      · have : (x : ℝ) * y ≤ x * l := mul_le_mul_of_nonpos_left hl' hx
        linarith [le_max_left ((x : ℝ) * l) (x * h)]
  | _ :: _, [], _, _, h1, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h2, _, _ => by simp at h2
  | _ :: _, _ :: _, _ :: _, [], _, _, h3, _ => by simp at h3

theorem dotR_add : ∀ (a b : List ℤ) (v : List ℝ), a.length = b.length →
    dotR (List.zipWith (· + ·) a b) v = dotR a v + dotR b v
  | [], [], v, _ => by simp [dotR, dotRR]
  | x :: as, y :: bs, [], _ => by simp [dotR, dotRR]
  | x :: as, y :: bs, z :: zs, h => by
    simp only [List.zipWith_cons_cons, dotR_cons]
    rw [dotR_add as bs zs (by simpa using h)]; push_cast; ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem dotR_smul (c : ℤ) : ∀ (a : List ℤ) (v : List ℝ), dotR (a.map (c * ·)) v = c * dotR a v
  | [], v => by simp [dotR, dotRR]
  | x :: as, [] => by simp [dotR, dotRR]
  | x :: as, z :: zs => by
    simp only [List.map_cons, dotR_cons]; rw [dotR_smul c as zs]; push_cast; ring

theorem dotR_replicate : ∀ (m : ℕ) (v : List ℝ), dotR (List.replicate m 0) v = 0
  | 0, v => by simp [dotR, dotRR]
  | m + 1, [] => by simp [dotR, dotRR]
  | m + 1, z :: zs => by simp only [List.replicate_succ, dotR_cons, dotR_replicate m zs]; simp

/-! ## The problem in real terms -/

/-- The real data of `E`. -/
def castE (E : Fin 4 → Fin 4 → ℤ × List ℤ) : Fin 4 → Fin 4 → ℝ × List ℝ :=
  fun r k => ((E r k).1, (E r k).2.map Int.cast)

/-- The scaled frame `Xs(v)`. -/
noncomputable def Xs (p : Prob) (v : List ℝ) : Matrix (Fin 4) (Fin 4) ℝ := XR (castE p.E) v

/-- The feasibility conditions of the box problem. -/
def Feas (p : Prob) (v : List ℝ) : Prop :=
  (∀ ab ∈ p.A, dotR ab.1 v ≤ ab.2) ∧
    ∀ c ∈ p.C, (p.bnd : ℝ) ≤ ∑ k : Fin 4, |∑ r : Fin 4, (c r : ℝ) * Xs p v r k|

/-- All coefficient lists of `E` have length `n`. -/
def ELen (E : Fin 4 → Fin 4 → ℤ × List ℤ) (n : ℕ) : Prop := ∀ r k, (E r k).2.length = n

theorem form_len {E : Fin 4 → Fin 4 → ℤ × List ℤ} {n : ℕ} (hE : ELen E n) (c : Fin 4 → ℤ) (k : Fin 4) :
    (form E c k).2.length = n := by
  simp [form, hE 0 k, hE 1 k, hE 2 k, hE 3 k]

theorem form_val {p : Prob} {n : ℕ} (hE : ELen p.E n) (c : Fin 4 → ℤ) (k : Fin 4) (v : List ℝ) :
    ∑ r : Fin 4, (c r : ℝ) * Xs p v r k = (form p.E c k).1 + dotR (form p.E c k).2 v := by
  simp only [form, Fin.sum_univ_four, Xs, XR, castE]
  have h0 := hE 0 k; have h1 := hE 1 k; have h2 := hE 2 k; have h3 := hE 3 k
  rw [dotR_add _ _ _ (by simp [h0, h1, h2, h3]), dotR_add _ _ _ (by simp [h0, h1]),
    dotR_add _ _ _ (by simp [h2, h3]),
    dotR_smul, dotR_smul, dotR_smul, dotR_smul]
  simp only [dotR]; push_cast; ring

/-- On the box, `fLo ≤ ℓ ≤ fHi` for the form `ℓ = f.1 + f.2·v`. -/
theorem f_bounds {f : ℤ × List ℤ} {lo hi : List ℤ} {v : List ℝ} {n : ℕ} (hf : f.2.length = n)
    (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) :
    (fLo f lo hi : ℝ) ≤ f.1 + dotR f.2 v ∧ f.1 + dotR f.2 v ≤ fHi f lo hi := by
  obtain ⟨h1, h2⟩ := lmin_le f.2 lo hi v (by omega) (by omega) (by omega) hb
  simp only [fLo, fHi]; push_cast; constructor <;> linarith

theorem relaxStep_sound {p : Prob} {n : ℕ} (hE : ELen p.E n) (c : Fin 4 → ℤ) {lo hi : List ℤ}
    {v : List ℝ} (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (acc : List ℤ × ℤ) (ha : acc.1.length = n)
    (k : Fin 4) :
    (relaxStep p c lo hi acc k).1.length = n ∧
      dotR acc.1 v - acc.2 + |(form p.E c k).1 + dotR (form p.E c k).2 v| ≤
        dotR (relaxStep p c lo hi acc k).1 v - (relaxStep p c lo hi acc k).2 := by
  have hf := form_len hE c k
  obtain ⟨hL, hU⟩ := f_bounds hf hlo hhi hv hb
  dsimp only [relaxStep, tau]
  generalize form p.E c k = f at hf hL hU ⊢
  by_cases h1 : 0 ≤ fLo f lo hi
  · simp only [h1, ite_true, one_ne_zero, ite_false]
    refine ⟨by simp [ha, hf], ?_⟩
    rw [dotR_add _ _ _ (by simp [ha, hf]), dotR_smul]; push_cast
    have h0 : (0 : ℝ) ≤ fLo f lo hi := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith)]; linarith
  · by_cases h2 : fHi f lo hi ≤ 0
    · simp only [h1, h2, ite_true, ite_false, neg_eq_zero, one_ne_zero]
      refine ⟨by simp [ha, hf], ?_⟩
      rw [dotR_add _ _ _ (by simp [ha, hf]), dotR_smul]; push_cast
      have h0 : (fHi f lo hi : ℝ) ≤ 0 := by exact_mod_cast h2
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [h1, h2, ite_true, ite_false]
      refine ⟨ha, ?_⟩
      push_cast
      have : |(f.1 : ℝ) + dotR f.2 v| ≤ max (-(fLo f lo hi : ℝ)) (fHi f lo hi) :=
        abs_le.2 ⟨by linarith [le_max_left (-(fLo f lo hi : ℝ)) (fHi f lo hi)],
          by linarith [le_max_right (-(fLo f lo hi : ℝ)) (fHi f lo hi)]⟩
      linarith

/-- The relaxation row (D1-relax) holds at every feasible point of the box. -/
theorem relax_sound {p : Prob} {n : ℕ} (hE : ELen p.E n) (c : Fin 4 → ℤ) {lo hi : List ℤ}
    {v : List ℝ} (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v)
    (hc : (p.bnd : ℝ) ≤ ∑ k : Fin 4, |∑ r : Fin 4, (c r : ℝ) * Xs p v r k|) :
    (relax p c lo hi).1.length = n ∧ ((relax p c lo hi).2 : ℝ) ≤ dotR (relax p c lo hi).1 v := by
  have S := fun acc ha k => relaxStep_sound hE c hlo hhi hv hb acc ha k
  obtain ⟨l0, s0⟩ := S (List.replicate lo.length 0, p.bnd) (by simp [hlo]) 0
  obtain ⟨l1, s1⟩ := S _ l0 1
  obtain ⟨l2, s2⟩ := S _ l1 2
  obtain ⟨l3, s3⟩ := S _ l2 3
  refine ⟨l3, ?_⟩
  simp only [Fin.sum_univ_four, form_val hE] at hc
  simp only [dotR_replicate] at s0
  simp only [relax]
  linarith

/-! ## Rows and their combinations -/

/-- Length conditions of a box problem in `n` parameters. -/
structure WF (p : Prob) (n : ℕ) : Prop where
  E : ELen p.E n
  A : ∀ ab ∈ p.A, ab.1.length = n
  P : p.P.length = 2 ^ n

theorem dotR_neg (a : List ℤ) (v : List ℝ) : dotR (a.map (- ·)) v = - dotR a v := by
  have := dotR_smul (-1) a v
  simp only [neg_mul, one_mul, Int.cast_neg, Int.cast_one] at this
  exact this

theorem row_sound {p : Prob} {n : ℕ} (hw : WF p n) {lo hi : List ℤ} {v : List ℝ}
    (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (hF : Feas p v) {i : ℕ} {r : List ℤ} {ρ : ℤ}
    (h : row p lo hi i = some (r, ρ)) : r.length = n ∧ (ρ : ℝ) ≤ dotR r v := by
  unfold row at h
  split_ifs at h with hi'
  · obtain ⟨ab, hab, he⟩ := Option.map_eq_some_iff.1 h
    have hm : ab ∈ p.A := List.mem_of_getElem? hab
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨by simp [hw.A ab hm], ?_⟩
    rw [dotR_neg]; push_cast; linarith [hF.1 ab hm]
  · obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
    have hm : c ∈ p.C := List.mem_of_getElem? hc
    have := relax_sound hw.E c hlo hhi hv hb (hF.2 c hm)
    rw [he] at this; exact this

theorem comb_sound {p : Prob} {n : ℕ} (hw : WF p n) {lo hi : List ℤ} {v : List ℝ}
    (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (hF : Feas p v) :
    ∀ (ys : List (ℕ × ℤ)) {r : List ℤ} {ρ : ℤ}, comb p lo hi ys = some (r, ρ) →
      r.length = n ∧ (ρ : ℝ) ≤ dotR r v
  | [], r, ρ, h => by
    simp only [comb, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hlo, dotR_replicate]
  | (i, l) :: ys, r, ρ, h => by
    simp only [comb] at h
    split at h
    · rename_i r1 ρ1 s1 σ1 h1 h2
      split_ifs at h with hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨a1, b1⟩ := row_sound hw hlo hhi hv hb hF h1
      obtain ⟨a2, b2⟩ := comb_sound hw hlo hhi hv hb hF ys h2
      refine ⟨by simp [a1, a2], ?_⟩
      rw [dotR_add _ _ _ (by simp [a1, a2]), dotR_smul]; push_cast
      have : (0 : ℝ) ≤ l := by exact_mod_cast hl
      nlinarith
    · simp at h

/-! ## The affine part of (C5) -/

theorem affCoef_len : ∀ (G : List ℤ) (c : ℤ), (affCoef G c).length = 2 ^ G.length
  | [], c => by simp [affCoef]
  | g :: gs, c => by
    simp only [affCoef, List.length_append, affCoef_len gs, List.length_cons, List.length_replicate]
    have := Nat.one_le_two_pow (n := gs.length)
    simp [pow_succ]; omega

theorem polyR_single : ∀ (xs : List ℝ) (y : ℝ), polyR (y :: List.replicate (2 ^ xs.length - 1) 0) xs = y
  | [], y => by simp [polyR]
  | x :: xt, y => by
    have h1 := Nat.one_le_two_pow (n := xt.length)
    have hL : (y :: List.replicate (2 ^ (xt.length + 1) - 1) (0 : ℝ)) =
        (y :: List.replicate (2 ^ xt.length - 1) 0) ++ List.replicate (2 ^ xt.length) 0 := by
      rw [List.cons_append, List.replicate_append_replicate]; congr 2; rw [pow_succ]; omega
    simp only [List.length_cons]
    rw [hL, polyR]
    have hlen : ((y :: List.replicate (2 ^ xt.length - 1) (0 : ℝ)) ++
        List.replicate (2 ^ xt.length) 0).length / 2 = 2 ^ xt.length := by
      simp; rw [pow_succ] at *; omega
    rw [hlen, List.take_left' (by simp; omega), List.drop_left' (by simp; omega),
      polyR_lin _ _ _ _ (by simp; omega)]
    rw [polyR_single xt y]
    suffices polyR (List.replicate (2 ^ xt.length) 0) xt = 0 by rw [this]; ring
    have := polyR_comb 0 0 xt (List.replicate (2 ^ xt.length) 0) (List.replicate (2 ^ xt.length) 0) rfl
    have hz : List.zipWith (fun p q => (0 : ℝ) * p + 0 * q) (List.replicate (2 ^ xt.length) 0)
        (List.replicate (2 ^ xt.length) 0) = List.replicate (2 ^ xt.length) 0 := by
      apply List.ext_getElem <;> simp
    rw [hz] at this; simpa using this

theorem polyR_aff : ∀ (G : List ℤ) (c : ℤ) (v : List ℝ), G.length = v.length →
    polyR ((affCoef G c).map Int.cast) v = c + dotR G v
  | [], c, [], _ => by simp [affCoef, polyR, dotR, dotRR]
  | g :: gs, c, x :: xs, h => by
    simp only [List.length_cons, add_left_inj] at h
    have hA : ((affCoef gs c).map (Int.cast : ℤ → ℝ)).length = 2 ^ xs.length := by
      simp [affCoef_len, h]
    have hB : ((g :: List.replicate (2 ^ gs.length - 1) 0).map (Int.cast : ℤ → ℝ)).length =
        2 ^ xs.length := by
      have := Nat.one_le_two_pow (n := xs.length)
      simp [h]; omega
    simp only [affCoef, List.map_append, polyR, List.length_append, hA, hB]
    rw [show (2 ^ xs.length + 2 ^ xs.length) / 2 = 2 ^ xs.length by omega,
      List.take_left' hA, List.drop_left' hA, polyR_lin _ _ _ _ (by rw [hA, hB]),
      polyR_aff gs c xs h, dotR_cons]
    simp only [List.map_cons, List.map_replicate, Int.cast_zero, h]
    rw [polyR_single]; ring
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h

/-! ## The leaf tests -/

theorem polyR_box {S : Set ℝ} (hS : S.OrdConnected) {n : ℕ} {a lo hi : List ℤ} {v : List ℝ}
    (ha : a.length = 2 ^ n) (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (h : ∀ z ∈ evals a lo hi, (z : ℝ) ∈ S) :
    polyR (a.map Int.cast) v ∈ S := by
  refine polyR_mem hS _ _ v _ (by simp [hlo, hhi]) (by simp [hlo, hv]) (by simp [ha, hlo]) hb ?_
  intro y hy
  rw [← evals_cast] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact h z hz

theorem le_foldl_max : ∀ (l : List ℤ) (b : ℤ), b ≤ l.foldl max b ∧ ∀ x ∈ l, x ≤ l.foldl max b
  | [], b => by simp
  | y :: ys, b => by
    obtain ⟨h1, h2⟩ := le_foldl_max ys (max b y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem dotR_sub : ∀ (a b : List ℤ) (v : List ℝ), a.length = b.length →
    dotR (List.zipWith (· - ·) a b) v = dotR a v - dotR b v
  | [], [], v, _ => by simp [dotR, dotRR]
  | x :: as, y :: bs, [], _ => by simp [dotR, dotRR]
  | x :: as, y :: bs, z :: zs, h => by
    simp only [List.zipWith_cons_cons, dotR_cons]
    rw [dotR_sub as bs zs (by simpa using h)]; push_cast; ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- **Lemma D1-closed**: a box closed by one of (C1)–(C5) holds no feasible point with
`|f| ≤ th`. -/
theorem leaf_sound {p : Prob} {n : ℕ} (hw : WF p n) {lo hi : List ℤ} {v : List ℝ}
    (hlo : lo.length = n) (hhi : hi.length = n) (hv : v.length = n)
    (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (hF : Feas p v) :
    ∀ t : Tag, leaf p lo hi t = true → (p.th : ℝ) < |polyR (p.P.map Int.cast) v|
  | .cut _, h => by simp [leaf] at h
  | .c1 i, h => by
    exfalso
    simp only [leaf] at h
    split at h
    · rename_i a b hab
      have hm : (a, b) ∈ p.A := List.mem_of_getElem? hab
      have h1 := hF.1 _ hm
      have h2 := (lmin_le a lo hi v (by rw [hlo, hw.A _ hm]) (by rw [hhi, hw.A _ hm])
        (by rw [hv, hw.A _ hm]) hb).1
      have h3 : ((b : ℤ) : ℝ) < lmin a lo hi := by exact_mod_cast of_decide_eq_true h
      simp only at h1; linarith
    · simp at h
  | .c2 true, h => by
    simp only [leaf, List.all_eq_true, decide_eq_true_eq] at h
    have := polyR_box Set.ordConnected_Ioi hw.P hlo hhi hv hb (S := Set.Ioi (p.th : ℝ))
      (fun z hz => by simpa using (show (p.th : ℝ) < z by exact_mod_cast h z hz))
    exact lt_of_lt_of_le this (le_abs_self _)
  | .c2 false, h => by
    simp only [leaf, List.all_eq_true, decide_eq_true_eq] at h
    have := polyR_box Set.ordConnected_Iio hw.P hlo hhi hv hb (S := Set.Iio (-(p.th : ℝ)))
      (fun z hz => by simpa using (show (z : ℝ) < -p.th by exact_mod_cast h z hz))
    simp only [Set.mem_Iio] at this
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  | .c3s i, h => by
    exfalso
    simp only [leaf] at h
    split at h
    · rename_i c hc
      have hm : c ∈ p.C := List.mem_of_getElem? hc
      have h1 := hF.2 c hm
      simp only [form_val hw.E] at h1
      have hk : ∀ k, |((form p.E c k).1 : ℝ) + dotR (form p.E c k).2 v| ≤
          ((max (fHi (form p.E c k) lo hi) (-fLo (form p.E c k) lo hi) : ℤ) : ℝ) := fun k => by
        obtain ⟨l1, l2⟩ := f_bounds (form_len hw.E c k) hlo hhi hv hb
        push_cast
        exact abs_le.2 ⟨by linarith [le_max_right ((fHi (form p.E c k) lo hi : ℝ)) (-(fLo (form p.E c k) lo hi : ℝ))],
          by linarith [le_max_left ((fHi (form p.E c k) lo hi : ℝ)) (-(fLo (form p.E c k) lo hi : ℝ))]⟩
      have h2 := of_decide_eq_true h
      have h3 := (Int.cast_lt (R := ℝ)).2 h2
      simp only [Fin.sum_univ_four] at h1
      have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3
      push_cast at k0 k1 k2 k3 h3
      linarith
    · simp at h
  | .c4 ys, h => by
    exfalso
    simp only [leaf] at h
    split at h
    · rename_i r ρ hc
      obtain ⟨hr, h1⟩ := comb_sound hw hlo hhi hv hb hF ys hc
      have h2 := (lmin_le r lo hi v (by rw [hlo, hr]) (by rw [hhi, hr]) (by rw [hv, hr]) hb).2
      have h3 : ((lmax r lo hi : ℤ) : ℝ) < ρ := by exact_mod_cast of_decide_eq_true h
      linarith
    · simp at h
  | .c5 pos M G ys, h => by
    simp only [leaf] at h
    split at h
    · rename_i r ρ hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hG, hM⟩, hmain⟩ := h
      obtain ⟨hr, hcomb⟩ := comb_sound hw hlo hhi hv hb hF ys hc
      set η : ℤ := if pos then 1 else -1 with hη
      set v0 := List.zipWith (fun l h => (l + h) / 2) lo hi
      set base := M * peval p.P v0 - dot G v0
      set Q := List.zipWith (fun x y => M * x - y) p.P (affCoef G 0)
      set R := ((evals Q lo hi).map fun w => iabs (w - base)).foldl max 0
      have hGn : G.length = n := by rw [hG, hlo]
      have hQ : Q.length = 2 ^ n := by simp [Q, hw.P, affCoef_len, hGn]
      have hQv : polyR (Q.map Int.cast) v = M * polyR (p.P.map Int.cast) v - dotR G v := by
        have e : Q.map (Int.cast : ℤ → ℝ) = List.zipWith (fun x y => (M : ℝ) * x + (-1) * y)
            (p.P.map Int.cast) ((affCoef G 0).map Int.cast) :=
          map_zw _ _ (fun a b => by push_cast; ring) _ _
        rw [e, polyR_comb _ _ _ _ _ (by simp [hw.P, affCoef_len, hGn]), polyR_aff G 0 v (by rw [hGn, hv])]
        push_cast; ring
      have hRb : polyR (Q.map Int.cast) v ∈ Set.Icc ((base : ℝ) - R) (base + R) := by
        refine polyR_box Set.ordConnected_Icc hQ hlo hhi hv hb (fun z hz => ?_)
        have hz' : iabs (z - base) ≤ R :=
          (le_foldl_max _ 0).2 _ (List.mem_map.2 ⟨z, hz, rfl⟩)
        have : |z - base| ≤ R := by
          unfold iabs at hz'; split_ifs at hz' with hneg
          · rw [abs_of_neg hneg]; exact hz'
          · rw [abs_of_nonneg (not_lt.1 hneg)]; exact hz'
        have : |(z : ℝ) - base| ≤ R := by exact_mod_cast this
        exact ⟨by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
      rw [hQv] at hRb
      obtain ⟨hR1, hR2⟩ := hRb
      have hl := (lmin_le (List.zipWith (· - ·) (G.map (η * ·)) r) lo hi v (by simp [hlo, hGn, hr])
        (by simp [hhi, hGn, hr]) (by simp [hv, hGn, hr]) hb).1
      rw [dotR_sub _ _ _ (by simp [hGn, hr]), dotR_smul] at hl
      have hmain' : ((M * p.th : ℤ) : ℝ) < ((η * base - R + lmin (List.zipWith (· - ·) (G.map (η * ·)) r) lo hi
          + ρ : ℤ) : ℝ) := by exact_mod_cast hmain
      push_cast at hmain'
      have hM' : (0 : ℝ) < M := by exact_mod_cast hM
      cases pos
      · simp only [hη, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hmain' hl
        have : (M : ℝ) * p.th < M * (-polyR (p.P.map Int.cast) v) := by nlinarith
        have := lt_of_mul_lt_mul_left this hM'.le
        exact lt_of_lt_of_le this (neg_le_abs _)
      · simp only [hη, ↓reduceIte, Int.cast_one, one_mul] at hmain' hl
        have : (M : ℝ) * p.th < M * polyR (p.P.map Int.cast) v := by nlinarith
        have := lt_of_mul_lt_mul_left this hM'.le
        exact lt_of_lt_of_le this (le_abs_self _)
    · simp at h

/-! ## The tree -/

theorem boxR_split : ∀ (lo hi v : List ℝ) (j : ℕ) (m : ℝ), boxR lo hi v →
    boxR lo (hi.set j m) v ∨ boxR (lo.set j m) hi v
  | l :: ls, h :: hs, x :: xs, 0, m, ⟨h1, h2, h3⟩ => by
    rcases le_total x m with hx | hx
    · exact Or.inl ⟨h1, hx, h3⟩
    · exact Or.inr ⟨hx, h2, h3⟩
  | l :: ls, h :: hs, x :: xs, j + 1, m, ⟨h1, h2, h3⟩ => by
    rcases boxR_split ls hs xs j m h3 with h | h
    · exact Or.inl ⟨h1, h2, h⟩
    · exact Or.inr ⟨h1, h2, h⟩
  | [], _, _, _, _, _ => by simp [boxR]
  | _ :: _, [], _, j, _, _ => by cases j <;> simp [boxR]
  | _ :: _, _ :: _, [], j, _, _ => by cases j <;> simp [boxR]

/-- Soundness of the tree replay: every feasible point of the root box has `|f| > th`. -/
theorem chk_sound {p : Prob} {n : ℕ} (hw : WF p n) : ∀ (fuel : ℕ) (lo hi : List ℤ) (ts ts' : List Tag),
    chk p fuel lo hi ts = some ts' → lo.length = n → hi.length = n → ∀ v : List ℝ, v.length = n →
      boxR (lo.map Int.cast) (hi.map Int.cast) v → Feas p v → (p.th : ℝ) < |polyR (p.P.map Int.cast) v|
  | 0, _, _, _, _, h, _, _, _, _, _, _ => by simp [chk] at h
  | _ + 1, _, _, [], _, h, _, _, _, _, _, _ => by simp [chk] at h
  | f + 1, lo, hi, t :: ts, ts', h, hlo, hhi, v, hv, hb, hF => by
    cases t with
    | cut j =>
      simp only [chk] at h
      split at h
      · rename_i ts1 h1
        have hm := boxR_split _ _ v j (((lo.getD j 0 + hi.getD j 0) / 2 : ℤ) : ℝ) hb
        rw [← List.map_set, ← List.map_set] at hm
        rcases hm with hm | hm
        · exact chk_sound hw f lo _ ts ts1 h1 hlo (by simp [hhi]) v hv hm hF
        · exact chk_sound hw f _ hi ts1 ts' h (by simp [hlo]) hhi v hv hm hF
      · simp at h
    | _ =>
      simp only [chk] at h
      split_ifs at h with hl
      exact leaf_sound hw hlo hhi hv hb hF _ hl

/-! ## The determinant -/

/-- The integer matrix `Xs(w)` at an integer point. -/
def XZ (E : Fin 4 → Fin 4 → ℤ × List ℤ) (w : List ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun r k => (E r k).1 + dot (E r k).2 w

/-- The integer row condition: every parameter occurs in at most one row. -/
def rowOK (E : Fin 4 → Fin 4 → ℤ × List ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun j => (List.finRange 4).any fun r0 => (List.finRange 4).all fun r =>
    r == r0 || (List.finRange 4).all fun k => (E r k).2.getD j 0 == 0

/-- `P` interpolates `det Xs` on `{0,1}ⁿ`. -/
def polyOK (p : Prob) (n : ℕ) : Bool :=
  (verts01 n : List (List ℤ)).all fun w => det4 (XZ p.E w) == peval p.P w

/-- The length conditions as a Boolean. -/
def wfB (p : Prob) (n : ℕ) : Bool :=
  (List.finRange 4).all (fun r => (List.finRange 4).all fun k => (p.E r k).2.length == n) &&
    p.A.all (fun ab => ab.1.length == n) && p.P.length == 2 ^ n && rowOK p.E n && polyOK p n

theorem dot_cast : ∀ (a w : List ℤ), ((dot a w : ℤ) : ℝ) = dotR a (w.map Int.cast)
  | [], w => by simp [dot, dotR, dotRR]
  | x :: as, [] => by simp [dot, dotR, dotRR]
  | x :: as, y :: ys => by
    have := dot_cast as ys
    simp only [dot, dotR, dotRR, List.zipWith_cons_cons, List.sum_cons, List.map_cons] at this ⊢
    push_cast at this ⊢; rw [this]

theorem verts01_cast : ∀ n, (verts01 n : List (List ℝ)) = (verts01 n : List (List ℤ)).map (List.map Int.cast)
  | 0 => by simp [verts01]
  | n + 1 => by simp [verts01, verts01_cast n, Function.comp_def]

theorem det_eq_poly {p : Prob} {n : ℕ} (h : wfB p n = true) :
    WF p n ∧ ∀ v : List ℝ, v.length = n → (Xs p v).det = polyR (p.P.map Int.cast) v := by
  simp only [wfB, polyOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_finRange,
    true_implies] at h
  obtain ⟨⟨⟨⟨hE, hA⟩, hP⟩, hR⟩, hpoly⟩ := h
  have hw : WF p n := ⟨fun r k => hE r k, hA, hP⟩
  refine ⟨hw, fun v hv => ?_⟩
  have hRow : RowP n (castE p.E) := by
    intro j hj
    simp only [rowOK, List.all_eq_true, List.mem_range, List.any_eq_true, List.mem_finRange, true_and,
      Bool.or_eq_true, beq_iff_eq] at hR
    obtain ⟨r0, h0⟩ := hR j hj
    refine ⟨r0, fun r hr k => ?_⟩
    rcases h0 r trivial with h | h
    · exact absurd h hr
    · have := h k trivial
      show ((p.E r k).2.map Int.cast).getD j (0 : ℝ) = 0
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, List.getD_map, this]
  refine interp n (fun v => (Xs p v).det) _ (by simp [hP]) (MA_det n _ (fun r k => by simp [castE, hE r k]) hRow)
    (fun w hw' => ?_) v hv
  rw [verts01_cast] at hw'
  obtain ⟨w', hw'', rfl⟩ := List.mem_map.1 hw'
  have e := hpoly w' hw''
  rw [← peval_cast, ← e, det4_eq]
  have : Xs p (w'.map Int.cast) = (XZ p.E w').map (Int.cast : ℤ → ℝ) := by
    ext r k; simp [Xs, XR, XZ, castE, dot_cast, dotR]
  rw [this]; exact (RingHom.map_det (Int.castRingHom ℝ) (XZ p.E w')).symm

/-- **Box problems are solved by a closed bisection tree** (paper, Lemma D1-closed and the
bisection argument): if the data are well formed and the tree checks, every feasible point of
the root box has `|det Xs(v)| > th`. -/
theorem run_sound {p : Prob} {n : ℕ} {lo hi : List ℤ} {T : List Tag} (hwf : wfB p n = true)
    (hrun : run p lo hi T = true) (hlo : lo.length = n) (hhi : hi.length = n) (v : List ℝ)
    (hv : v.length = n) (hb : boxR (lo.map Int.cast) (hi.map Int.cast) v) (hF : Feas p v) :
    (p.th : ℝ) < |(Xs p v).det| := by
  obtain ⟨hw, hdet⟩ := det_eq_poly hwf
  rw [hdet v hv]
  unfold run at hrun
  split at hrun
  · rename_i h; exact chk_sound hw 200 lo hi T [] h hlo hhi v hv hb hF
  · simp at hrun

end BoxSearch
