import DefinableSelector.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# DefinableSelector.PlanarAndDeep

Lean 4 + Mathlib (`v4.16.0`) formalization of the planar and deep-and-cheap
theorems from `POLYNOMIAL_DEFINABLE_LIPSCHITZ_SELECTION.md` /
`PLANAR_SELECTOR_AND_POLYNOMIAL_PROGRAM.md`:
* Lemma 1.1 (`planar_box_center_mem`): rotated box center lies in `K`
* Theorem 1.2 (`planar_rotated_selector_mem`, `planar_rotated_selector_lipschitz`,
  `planar_rotated_const_tendsto`): 0-definable planar selectors `rotSelector n`
  with Euclidean Lipschitz constant `1 / (n * sin(π / (4n))) → 4 / π`
* Theorem 11.2 (`r02_planar_minkowski_symmetry`, `r02_planar_depth_ge_quarter`):
  `r02`'s `selector θ K` on `Fin 2 → ℝ` satisfies Minkowski symmetry `≥ 1/3` and
  Euclidean depth `≥ r/4`, independent of aspect ratio
* Theorem 11.3 (`deep_selector_simplex_obstruction`): sharp `1/m` obstruction
  for any selector with depth `≥ c * r` on simplex families in `ℝ^{m+1}`
-/

open Set Finset

namespace DefinableSelector
namespace PlanarAndDeep

section Euclidean2D

/-- Standard 2D dot product on `Fin 2 → ℝ`. -/
def dot2 (x u : Fin 2 → ℝ) : ℝ := x 0 * u 0 + x 1 * u 1

/-- Squared Euclidean norm on `Fin 2 → ℝ`. -/
def eucNormSq2 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Euclidean norm on `Fin 2 → ℝ`. -/
noncomputable def eucNorm2 (x : Fin 2 → ℝ) : ℝ := Real.sqrt (eucNormSq2 x)

lemma eucNormSq2_nonneg (x : Fin 2 → ℝ) : 0 ≤ eucNormSq2 x := by
  unfold eucNormSq2; positivity

lemma eucNorm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ eucNorm2 x :=
  Real.sqrt_nonneg _

lemma eucNormSq2_eq_dot2 (x : Fin 2 → ℝ) : eucNormSq2 x = dot2 x x := by
  unfold eucNormSq2 dot2; ring

lemma dot2_add_left (x y u : Fin 2 → ℝ) : dot2 (x + y) u = dot2 x u + dot2 y u := by
  unfold dot2; simp only [Pi.add_apply]; ring

lemma dot2_sub_left (x y u : Fin 2 → ℝ) : dot2 (x - y) u = dot2 x u - dot2 y u := by
  unfold dot2; simp only [Pi.sub_apply]; ring

lemma dot2_smul_left (a : ℝ) (x u : Fin 2 → ℝ) : dot2 (a • x) u = a * dot2 x u := by
  unfold dot2; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma dot2_neg_right (x u : Fin 2 → ℝ) : dot2 x (-u) = -dot2 x u := by
  unfold dot2; simp only [Pi.neg_apply]; ring

lemma dot2_comm (x y : Fin 2 → ℝ) : dot2 x y = dot2 y x := by
  unfold dot2; ring

lemma eucNormSq2_smul (a : ℝ) (x : Fin 2 → ℝ) :
    eucNormSq2 (a • x) = a ^ 2 * eucNormSq2 x := by
  unfold eucNormSq2; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma eucNorm2_smul (a : ℝ) (x : Fin 2 → ℝ) :
    eucNorm2 (a • x) = |a| * eucNorm2 x := by
  unfold eucNorm2
  rw [eucNormSq2_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma dot2_eq_zero_of_eucNormSq2_eq_zero {x : Fin 2 → ℝ} (hx : eucNormSq2 x = 0) :
    x = 0 := by
  unfold eucNormSq2 at hx
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  funext i; fin_cases i <;> assumption

/-- Orthonormal basis expansion in `Fin 2 → ℝ`. -/
lemma orthonormal2_decomp {e f : Fin 2 → ℝ}
    (he : eucNormSq2 e = 1) (hf : eucNormSq2 f = 1) (hef : dot2 e f = 0)
    (x : Fin 2 → ℝ) :
    x = dot2 x e • e + dot2 x f • f := by
  set v : Fin 2 → ℝ := x - (dot2 x e • e + dot2 x f • f)
  have hve : v 0 * e 0 + v 1 * e 1 = 0 := by
    dsimp [v, dot2]
    unfold eucNormSq2 at he; unfold dot2 at hef
    linear_combination -(x 0 * e 0 + x 1 * e 1) * he - (x 0 * f 0 + x 1 * f 1) * hef
  have hvf : v 0 * f 0 + v 1 * f 1 = 0 := by
    dsimp [v, dot2]
    unfold eucNormSq2 at hf; unfold dot2 at hef
    linear_combination -(x 0 * e 0 + x 1 * e 1) * hef - (x 0 * f 0 + x 1 * f 1) * hf
  have hdet : (e 0 * f 1 - e 1 * f 0) ^ 2 = 1 := by
    unfold eucNormSq2 at he hf; unfold dot2 at hef
    nlinarith
  have hdet0 : e 0 * f 1 - e 1 * f 0 ≠ 0 := by
    intro h; rw [h] at hdet; norm_num at hdet
  have hv0 : v 0 = 0 := by
    apply mul_right_cancel₀ hdet0
    calc v 0 * (e 0 * f 1 - e 1 * f 0)
        = (v 0 * e 0 + v 1 * e 1) * f 1 - (v 0 * f 0 + v 1 * f 1) * e 1 := by ring
      _ = 0 := by rw [hve, hvf]; ring
      _ = 0 * (e 0 * f 1 - e 1 * f 0) := by ring
  have hv1 : v 1 = 0 := by
    apply mul_right_cancel₀ hdet0
    calc v 1 * (e 0 * f 1 - e 1 * f 0)
        = (v 0 * f 0 + v 1 * f 1) * e 0 - (v 0 * e 0 + v 1 * e 1) * f 0 := by ring
      _ = 0 := by rw [hve, hvf]; ring
      _ = 0 * (e 0 * f 1 - e 1 * f 0) := by ring
  funext i
  fin_cases i
  · have : v 0 = 0 := hv0
    dsimp [v] at this; exact sub_eq_zero.mp this
  · have : v 1 = 0 := hv1
    dsimp [v] at this; exact sub_eq_zero.mp this

/-- Support function `h_K(u)` on `CompactConvex 2`. -/
noncomputable def supp2 (K : CompactConvex 2) (u : Fin 2 → ℝ) : ℝ :=
  sSup ((fun x : Fin 2 → ℝ => dot2 x u) '' K.carrier)

lemma continuous_dot2_right (u : Fin 2 → ℝ) :
    Continuous (fun x : Fin 2 → ℝ => dot2 x u) := by
  unfold dot2
  exact ((continuous_apply 0).mul continuous_const).add
    ((continuous_apply 1).mul continuous_const)

lemma supp2Image_isCompact (K : CompactConvex 2) (u : Fin 2 → ℝ) :
    IsCompact ((fun x : Fin 2 → ℝ => dot2 x u) '' K.carrier) :=
  K.isCompact.image (continuous_dot2_right u)

lemma exists_mem_supp2 (K : CompactConvex 2) (u : Fin 2 → ℝ) :
    ∃ x ∈ K.carrier, dot2 x u = supp2 K u := by
  obtain ⟨x, hxK, hmax⟩ :=
    K.isCompact.exists_isMaxOn K.nonempty (continuous_dot2_right u).continuousOn
  refine ⟨x, hxK, ?_⟩
  have hgreat : IsGreatest ((fun y : Fin 2 → ℝ => dot2 y u) '' K.carrier) (dot2 x u) :=
    ⟨⟨x, hxK, rfl⟩, by rintro _ ⟨y, hyK, rfl⟩; exact hmax hyK⟩
  exact hgreat.csSup_eq.symm

lemma dot2_le_supp2 (K : CompactConvex 2) (u : Fin 2 → ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ K.carrier) : dot2 x u ≤ supp2 K u :=
  le_csSup (supp2Image_isCompact K u).bddAbove ⟨x, hx, rfl⟩

/-- Euclidean Hausdorff bound `d_{H,2}(K, L) ≤ δ` on `CompactConvex 2`. -/
def EucHausdorffLe (K L : CompactConvex 2) (δ : ℝ) : Prop :=
  (∀ x ∈ K.carrier, ∃ y ∈ L.carrier, eucNorm2 (x - y) ≤ δ) ∧
  (∀ y ∈ L.carrier, ∃ x ∈ K.carrier, eucNorm2 (x - y) ≤ δ)

lemma abs_dot2_le_eucNorm2 (x u : Fin 2 → ℝ) (hu : eucNormSq2 u = 1) :
    |dot2 x u| ≤ eucNorm2 x := by
  unfold eucNorm2
  rw [← Real.sqrt_sq (abs_nonneg (dot2 x u)), sq_abs]
  apply Real.sqrt_le_sqrt
  unfold dot2; unfold eucNormSq2 at hu ⊢
  nlinarith [sq_nonneg (x 0 * u 1 - x 1 * u 0)]

lemma supp2_diff_le {K L : CompactConvex 2} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    {u : Fin 2 → ℝ} (hu : eucNormSq2 u = 1) :
    |supp2 K u - supp2 L u| ≤ δ := by
  rw [abs_le]
  constructor
  · obtain ⟨y, hyL, hy⟩ := exists_mem_supp2 L u
    obtain ⟨x, hxK, hxy⟩ := hH.2 y hyL
    have hx := dot2_le_supp2 K u hxK
    have hnorm : eucNorm2 (y - x) = eucNorm2 (x - y) := by
      unfold eucNorm2 eucNormSq2; congr 1; simp only [Pi.sub_apply]; ring
    have hdot := le_trans (le_abs_self (dot2 (y - x) u))
      (le_trans (abs_dot2_le_eucNorm2 (y - x) u hu) (hnorm ▸ hxy))
    rw [dot2_sub_left] at hdot
    linarith
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp2 K u
    obtain ⟨y, hyL, hxy⟩ := hH.1 x hxK
    have hy := dot2_le_supp2 L u hyL
    have hdot := le_trans (le_abs_self (dot2 (x - y) u))
      (le_trans (abs_dot2_le_eucNorm2 (x - y) u hu) hxy)
    rw [dot2_sub_left] at hdot
    linarith

end Euclidean2D

section PlanarBoxAndRotated

/-- Center of the smallest `(e, f)`-aligned rectangle containing `K`. -/
noncomputable def rotBoxCenter (K : CompactConvex 2) (e f : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((supp2 K e - supp2 K (-e)) / 2) • e + ((supp2 K f - supp2 K (-f)) / 2) • f

/-- **Lemma 1.1 (Fefferman–Shvartsman, Remark 7.1):** for any orthonormal frame `(e, f)`,
the center of the smallest `(e, f)`-parallel rectangle containing `K` lies in `K`. -/
theorem planar_box_center_mem (K : CompactConvex 2) {e f : Fin 2 → ℝ}
    (he : eucNormSq2 e = 1) (hf : eucNormSq2 f = 1) (hef : dot2 e f = 0) :
    rotBoxCenter K e f ∈ K.carrier := by
  set c := rotBoxCenter K e f
  by_contra hcK
  have hcont : Continuous (fun x : Fin 2 → ℝ => eucNormSq2 (x - c)) := by
    unfold eucNormSq2
    exact (((continuous_apply 0).sub continuous_const).pow 2).add
      (((continuous_apply 1).sub continuous_const).pow 2)
  obtain ⟨p, hpK, hpmin⟩ := K.isCompact.exists_isMinOn K.nonempty hcont.continuousOn
  set v := p - c
  have hv_ne : v ≠ 0 := by
    intro h
    have : p = c := sub_eq_zero.mp h
    exact hcK (this ▸ hpK)
  have hv_pos : 0 < eucNormSq2 v := by
    refine lt_of_le_of_ne (eucNormSq2_nonneg v) ?_
    intro h0
    exact hv_ne (dot2_eq_zero_of_eucNormSq2_eq_zero h0.symm)
  -- Variational inequality: `⟨x - p, v⟩ ≥ 0` for all `x ∈ K`.
  have hvar : ∀ x ∈ K.carrier, 0 ≤ dot2 (x - p) v := by
    intro x hxK
    by_contra hlt
    push_neg at hlt
    set D2 := eucNormSq2 (x - p)
    set t := min (1 / 2 : ℝ) (-dot2 (x - p) v / (D2 + 1))
    have ht0 : 0 < t := lt_min (by norm_num)
      (div_pos (neg_pos.mpr hlt) (by linarith [eucNormSq2_nonneg (x - p)]))
    have ht_bound : t * (D2 + 1) ≤ -dot2 (x - p) v := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (-dot2 (x - p) v / (D2 + 1)))
        (by linarith [eucNormSq2_nonneg (x - p)] : 0 ≤ D2 + 1)
      rwa [div_mul_cancel₀ _ (by linarith [eucNormSq2_nonneg (x - p)])] at this
    set q := (1 - t) • p + t • x
    have hqK : q ∈ K.carrier :=
      K.convex hpK hxK (by linarith [min_le_left (1 / 2 : ℝ) (-dot2 (x - p) v / (D2 + 1))])
        (le_of_lt ht0) (by ring)
    have hqmin : eucNormSq2 v ≤ eucNormSq2 (q - c) := hpmin hqK
    have hqc : q - c = v + t • (x - p) := by
      funext i; simp only [q, v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hexp : eucNormSq2 (v + t • (x - p)) =
        eucNormSq2 v + 2 * t * dot2 (x - p) v + t ^ 2 * D2 := by
      dsimp [D2]; unfold eucNormSq2 dot2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hqc, hexp] at hqmin
    have hquad : 2 * t * dot2 (x - p) v + t ^ 2 * D2 < 0 := by
      have h1 : t * D2 ≤ t * (D2 + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht0)
      have h2 : t * (t * D2) ≤ t * (-dot2 (x - p) v) :=
        mul_le_mul_of_nonneg_left (le_trans h1 ht_bound) (le_of_lt ht0)
      nlinarith
    linarith
  have hlower : ∀ x ∈ K.carrier, eucNormSq2 v ≤ dot2 (x - c) v := by
    intro x hxK
    have h1 := hvar x hxK
    have h2 : x - c = (x - p) + v := by funext i; simp [v]
    rw [h2, dot2_add_left, eucNormSq2_eq_dot2]
    linarith
  set ve := dot2 v e
  set vf := dot2 v f
  have hv_decomp : v = ve • e + vf • f := orthonormal2_decomp he hf hef v
  have dot_c_e : dot2 c e = (supp2 K e - supp2 K (-e)) / 2 := by
    dsimp [c, rotBoxCenter]
    rw [dot2_add_left, dot2_smul_left, dot2_smul_left, ← eucNormSq2_eq_dot2, he, dot2_comm f e, hef]
    ring
  have dot_c_f : dot2 c f = (supp2 K f - supp2 K (-f)) / 2 := by
    dsimp [c, rotBoxCenter]
    rw [dot2_add_left, dot2_smul_left, dot2_smul_left, hef, ← eucNormSq2_eq_dot2, hf]
    ring
  have hex_e : ∃ xe ∈ K.carrier, ve * dot2 (xe - c) e ≤ -|ve| * ((supp2 K e + supp2 K (-e)) / 2) := by
    by_cases hve : 0 ≤ ve
    · obtain ⟨xe, hxeK, hxe⟩ := exists_mem_supp2 K (-e)
      refine ⟨xe, hxeK, ?_⟩
      rw [dot2_sub_left, dot_c_e, abs_of_nonneg hve]
      have hxe' : dot2 xe e = -supp2 K (-e) := by
        have := dot2_neg_right xe e; linarith
      rw [hxe']; nlinarith
    · push_neg at hve
      obtain ⟨xe, hxeK, hxe⟩ := exists_mem_supp2 K e
      refine ⟨xe, hxeK, ?_⟩
      rw [dot2_sub_left, dot_c_e, abs_of_neg hve, hxe]
      nlinarith
  have hex_f : ∃ xf ∈ K.carrier, vf * dot2 (xf - c) f ≤ -|vf| * ((supp2 K f + supp2 K (-f)) / 2) := by
    by_cases hvf : 0 ≤ vf
    · obtain ⟨xf, hxfK, hxf⟩ := exists_mem_supp2 K (-f)
      refine ⟨xf, hxfK, ?_⟩
      rw [dot2_sub_left, dot_c_f, abs_of_nonneg hvf]
      have hxf' : dot2 xf f = -supp2 K (-f) := by
        have := dot2_neg_right xf f; linarith
      rw [hxf']; nlinarith
    · push_neg at hvf
      obtain ⟨xf, hxfK, hxf⟩ := exists_mem_supp2 K f
      refine ⟨xf, hxfK, ?_⟩
      rw [dot2_sub_left, dot_c_f, abs_of_neg hvf, hxf]
      nlinarith
  have hup_e : ∀ x ∈ K.carrier, ve * dot2 (x - c) e ≤ |ve| * ((supp2 K e + supp2 K (-e)) / 2) := by
    intro x hxK
    have h1 := dot2_le_supp2 K e hxK
    have h2 := dot2_le_supp2 K (-e) hxK
    rw [dot2_neg_right] at h2
    rw [dot2_sub_left, dot_c_e]
    rcases le_or_gt 0 ve with hve | hve
    · rw [abs_of_nonneg hve]; nlinarith
    · rw [abs_of_neg hve]; nlinarith
  have hup_f : ∀ x ∈ K.carrier, vf * dot2 (x - c) f ≤ |vf| * ((supp2 K f + supp2 K (-f)) / 2) := by
    intro x hxK
    have h1 := dot2_le_supp2 K f hxK
    have h2 := dot2_le_supp2 K (-f) hxK
    rw [dot2_neg_right] at h2
    rw [dot2_sub_left, dot_c_f]
    rcases le_or_gt 0 vf with hvf | hvf
    · rw [abs_of_nonneg hvf]; nlinarith
    · rw [abs_of_neg hvf]; nlinarith
  obtain ⟨xe, hxeK, hxe⟩ := hex_e
  obtain ⟨xf, hxfK, hxf⟩ := hex_f
  have hsplit : ∀ x : Fin 2 → ℝ, dot2 (x - c) v = ve * dot2 (x - c) e + vf * dot2 (x - c) f := by
    intro x
    conv_lhs => rw [hv_decomp]
    rw [dot2_comm, dot2_add_left, dot2_smul_left, dot2_smul_left, dot2_comm e, dot2_comm f]
  have hle1 := hlower xe hxeK
  have hle2 := hlower xf hxfK
  rw [hsplit xe] at hle1
  rw [hsplit xf] at hle2
  have := hup_f xe hxeK
  have := hup_e xf hxfK
  linarith

/-- Direction `u_k = (cos(kπ/(2n)), sin(kπ/(2n)))`. -/
noncomputable def rotDir (n k : ℕ) : Fin 2 → ℝ :=
  ![Real.cos (k * Real.pi / (2 * n)), Real.sin (k * Real.pi / (2 * n))]

lemma rotDir_eucNormSq2 (n k : ℕ) : eucNormSq2 (rotDir n k) = 1 := by
  unfold eucNormSq2 rotDir
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead]
  exact Real.cos_sq_add_sin_sq _

lemma rotDir_perp (n j : ℕ) (hn : 1 ≤ n) : dot2 (rotDir n j) (rotDir n (j + n)) = 0 := by
  unfold dot2 rotDir
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : ((j + n : ℕ) : ℝ) * Real.pi / (2 * n) =
      (j : ℝ) * Real.pi / (2 * n) + Real.pi / 2 := by
    push_cast; field_simp; ring
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead,
    hang, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

lemma rotDir_neg (n k : ℕ) (hn : 1 ≤ n) : rotDir n (k + 2 * n) = -rotDir n k := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : ((k + 2 * n : ℕ) : ℝ) * Real.pi / (2 * n) =
      (k : ℝ) * Real.pi / (2 * n) + Real.pi := by
    push_cast; field_simp; ring
  funext i; fin_cases i
  · change Real.cos (((k + 2 * n : ℕ) : ℝ) * Real.pi / (2 * n)) =
      -Real.cos ((k : ℝ) * Real.pi / (2 * n))
    rw [hang, Real.cos_add_pi]
  · change Real.sin (((k + 2 * n : ℕ) : ℝ) * Real.pi / (2 * n)) =
      -Real.sin ((k : ℝ) * Real.pi / (2 * n))
    rw [hang, Real.sin_add_pi]

/-- `0`-definable planar selector `s_n(K)` averaging `n` rotated box centers. -/
noncomputable def rotSelector (n : ℕ) (K : CompactConvex 2) : Fin 2 → ℝ :=
  (1 / (n : ℝ)) • ∑ j ∈ Finset.range n, rotBoxCenter K (rotDir n j) (rotDir n (j + n))

/-- Optimal-limit Lipschitz constant `L_n = 1 / (n * sin(π / (4n)))`. -/
noncomputable def L_planar (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * Real.sin (Real.pi / (4 * n)))

/-- **Theorem 1.2 (1):** `rotSelector n K ∈ K` for every `n ≥ 1`. -/
theorem planar_rotated_selector_mem (n : ℕ) (hn : 1 ≤ n) (K : CompactConvex 2) :
    rotSelector n K ∈ K.carrier := by
  unfold rotSelector
  rw [Finset.smul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine K.convex.sum_mem (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n)) ?_ ?_
  · simp [Finset.sum_const, Finset.card_range, hn0]
  · intro j _
    exact planar_box_center_mem K (rotDir_eucNormSq2 n j) (rotDir_eucNormSq2 n (j + n))
      (rotDir_perp n j hn)

private lemma rotSelector_eq_sum4n (n : ℕ) (hn : 1 ≤ n) (K : CompactConvex 2) :
    rotSelector n K =
      (1 / (2 * (n : ℝ))) • ∑ k ∈ Finset.range (4 * n), supp2 K (rotDir n k) • rotDir n k := by
  unfold rotSelector rotBoxCenter
  have hterm : ∀ j : ℕ,
      ((supp2 K (rotDir n j) - supp2 K (-rotDir n j)) / 2) • rotDir n j +
      ((supp2 K (rotDir n (j + n)) - supp2 K (-rotDir n (j + n))) / 2) • rotDir n (j + n) =
      (1 / 2 : ℝ) • (supp2 K (rotDir n j) • rotDir n j +
        supp2 K (rotDir n (j + n)) • rotDir n (j + n) +
        supp2 K (rotDir n (j + 2 * n)) • rotDir n (j + 2 * n) +
        supp2 K (rotDir n (j + 3 * n)) • rotDir n (j + 3 * n)) := by
    intro j
    have h2 : rotDir n (j + 2 * n) = -rotDir n j := rotDir_neg n j hn
    have h3 : rotDir n (j + 3 * n) = -rotDir n (j + n) := by
      have : j + 3 * n = (j + n) + 2 * n := by omega
      rw [this]; exact rotDir_neg n (j + n) hn
    rw [h2, h3]
    funext i; fin_cases i <;> dsimp <;> ring
  simp_rw [hterm, ← Finset.smul_sum, smul_smul]
  have hcoef : (1 / (n : ℝ)) * (1 / 2 : ℝ) = 1 / (2 * (n : ℝ)) := by ring
  rw [hcoef]
  congr 1
  have hsplit : ∀ m : ℕ,
      ∑ k ∈ Finset.range (4 * m), (supp2 K (rotDir n k) • rotDir n k) =
      ∑ j ∈ Finset.range m, (supp2 K (rotDir n j) • rotDir n j +
        supp2 K (rotDir n (j + m)) • rotDir n (j + m) +
        supp2 K (rotDir n (j + 2 * m)) • rotDir n (j + 2 * m) +
        supp2 K (rotDir n (j + 3 * m)) • rotDir n (j + 3 * m)) := by
    intro m
    have h1 : 4 * m = m + 3 * m := by omega
    have h2 : 3 * m = m + 2 * m := by omega
    have h3 : 2 * m = m + m := by omega
    rw [h1, Finset.sum_range_add, h2, Finset.sum_range_add, h3, Finset.sum_range_add]
    have ha : ∀ j : ℕ, m + j = j + m := fun j => by omega
    have hb : ∀ j : ℕ, m + (m + j) = j + 2 * m := fun j => by omega
    have hc : ∀ j : ℕ, m + (m + (m + j)) = j + 3 * m := fun j => by omega
    simp_rw [hc, hb, ha]
    simp only [← Finset.sum_add_distrib, add_assoc]
    simp_rw [show ∀ x : ℕ, x + (m + m) = x + 2 * m from fun x => by omega,
             show ∀ x : ℕ, x + (2 * m + m) = x + 3 * m from fun x => by omega]
  exact (hsplit n).symm

private lemma abs_cos_add_int_mul_pi (x : ℝ) (q : ℤ) :
    |Real.cos (x + (q : ℝ) * Real.pi)| = |Real.cos x| := by
  have hnat : ∀ n : ℕ, ∀ y : ℝ, |Real.cos (y + (n : ℝ) * Real.pi)| = |Real.cos y| := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have harg : y + ((n + 1 : ℕ) : ℝ) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_add_pi, abs_neg, ih y]
  rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
  · exact hnat n x
  · have harg : x + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi = -((-x) + (n : ℝ) * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_neg, hnat n (-x), Real.cos_neg]

private lemma sum_Ico_sub_telescope (F : ℕ → ℝ) {p N : ℕ} (hp : p ≤ N) :
    ∑ k ∈ Finset.Ico p N, (F k - F (k + 1)) = F p - F N := by
  have h1 := Finset.sum_range_sub' F p
  have h2 := Finset.sum_range_sub' F N
  rw [← Finset.sum_range_add_sum_Ico _ hp, h1] at h2
  linarith

private lemma sum_abs_cos_le (N : ℕ) (hN : 2 ≤ N) (φ : ℝ) :
    ∑ k ∈ Finset.range N, |Real.cos (φ - k * Real.pi / N)| ≤
      1 / Real.sin (Real.pi / (2 * N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set m : ℤ := Int.floor (φ * N / Real.pi)
  set ψ : ℝ := φ - (m : ℝ) * (Real.pi / N)
  have hψ0 : 0 ≤ ψ := by
    have hm := Int.floor_le (φ * N / Real.pi)
    dsimp [ψ]
    have h1 : φ * N / Real.pi * (Real.pi / N) = φ := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hm (div_nonneg Real.pi_pos.le hNpos.le)
    linarith
  have hψ1 : ψ < Real.pi / N := by
    have hm := Int.lt_floor_add_one (φ * N / Real.pi)
    dsimp [ψ]
    have h1 : φ * N / Real.pi * (Real.pi / N) = φ := by field_simp
    have h2 := mul_lt_mul_of_pos_right hm (div_pos Real.pi_pos hNpos)
    linarith
  have hshift_eq :
      ∑ k ∈ Finset.range N, |Real.cos (φ - k * Real.pi / N)| =
      ∑ k ∈ Finset.range N, |Real.cos (ψ - k * Real.pi / N)| := by
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    have hN_zpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
    let f : Fin N → Fin N := fun k =>
      ⟨(((k.val : ℤ) - m) % (N : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos ((k.val : ℤ) - m) hN_zpos
        have hnn := Int.emod_nonneg ((k.val : ℤ) - m) hN_zpos.ne'
        omega⟩
    let g : Fin N → Fin N := fun r =>
      ⟨(((r.val : ℤ) + m) % (N : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos ((r.val : ℤ) + m) hN_zpos
        have hnn := Int.emod_nonneg ((r.val : ℤ) + m) hN_zpos.ne'
        omega⟩
    let e : Fin N ≃ Fin N :=
      { toFun := f
        invFun := g
        left_inv := fun k => by
          ext; dsimp [f, g]
          have h1 : (((((k.val : ℤ) - m) % (N : ℤ)).toNat : ℤ) + m) % (N : ℤ) = (k.val : ℤ) := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_zpos.ne'), Int.add_emod, Int.emod_emod,
              ← Int.add_emod, sub_add_cancel]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast k.isLt)
          have h2 := congrArg Int.toNat h1
          simpa using h2
        right_inv := fun r => by
          ext; dsimp [f, g]
          have h1 : (((((r.val : ℤ) + m) % (N : ℤ)).toNat : ℤ) - m) % (N : ℤ) = (r.val : ℤ) := by
            rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_zpos.ne'), Int.sub_emod, Int.emod_emod,
              ← Int.sub_emod, add_sub_cancel_right]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.isLt)
          have h2 := congrArg Int.toNat h1
          simpa using h2 }
    refine Fintype.sum_equiv e _ _ (fun k => ?_)
    have heq : ∃ q : ℤ, ((e k).val : ℤ) = (k.val : ℤ) - m + q * (N : ℤ) := by
      change ∃ q : ℤ, ((((k.val : ℤ) - m) % (N : ℤ)).toNat : ℤ) = (k.val : ℤ) - m + q * (N : ℤ)
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN_zpos.ne')]
      refine ⟨-(((k.val : ℤ) - m) / (N : ℤ)), ?_⟩
      linarith [Int.ediv_add_emod ((k.val : ℤ) - m) (N : ℤ)]
    obtain ⟨q, hq⟩ := heq
    have hq_real : ((e k).val : ℝ) = (k.val : ℝ) - (m : ℝ) + (q : ℝ) * (N : ℝ) := by
      exact_mod_cast hq
    have harg : ψ - ((e k).val : ℝ) * Real.pi / N =
        (φ - (k.val : ℝ) * Real.pi / N) + ((-q : ℤ) : ℝ) * Real.pi := by
      dsimp [ψ]; rw [hq_real]; push_cast; field_simp [hN0]; ring
    rw [harg, abs_cos_add_int_mul_pi]
  rw [hshift_eq]
  set h : ℝ := Real.pi / (2 * N)
  have hh0 : 0 < h := div_pos Real.pi_pos (by linarith)
  have hh_lt : h < Real.pi / 2 := by
    dsimp [h]
    have h2N : (2 : ℝ) < 2 * N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h2N
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh0 (by linarith [Real.pi_pos])
  set p : ℕ := Nat.floor ((ψ + Real.pi / 2) * N / Real.pi) + 1
  have hltN : (ψ + Real.pi / 2) * N / Real.pi < N := by
    have hpiN : Real.pi / N ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
    rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hp_le : p ≤ N := by
    have hfl : Nat.floor ((ψ + Real.pi / 2) * N / Real.pi) < N :=
      (Nat.floor_lt (by positivity)).mpr hltN
    omega
  have hcos_pos : ∀ k < p, 0 ≤ Real.cos (ψ - k * Real.pi / N) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (ψ + Real.pi / 2) * N / Real.pi := by
      have hk1 : k ≤ Nat.floor ((ψ + Real.pi / 2) * N / Real.pi) := by omega
      exact le_trans (Nat.cast_le.mpr hk1) (Nat.floor_le (by positivity))
    have harg_ge : -Real.pi / 2 ≤ ψ - k * Real.pi / N := by
      have h1 := mul_le_mul_of_nonneg_right hk_le (div_nonneg Real.pi_pos.le hNpos.le)
      have h2 : (ψ + Real.pi / 2) * N / Real.pi * (Real.pi / N) = ψ + Real.pi / 2 := by
        field_simp [hN0, Real.pi_ne_zero]; ring
      have h3 : (k : ℝ) * Real.pi / N = (k : ℝ) * (Real.pi / N) := by ring
      linarith
    have harg_le : ψ - k * Real.pi / N ≤ Real.pi / 2 := by
      have hk0 : 0 ≤ (k : ℝ) * Real.pi / N := div_nonneg (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le) hNpos.le
      have hpiN : Real.pi / N ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)
      linarith
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
  have hcos_neg : ∀ k, p ≤ k → k < N → Real.cos (ψ - k * Real.pi / N) ≤ 0 := by
    intro k hpk hkN
    have hp_lt : (ψ + Real.pi / 2) * N / Real.pi < (p : ℝ) := by
      simpa [p] using Nat.lt_floor_add_one ((ψ + Real.pi / 2) * N / Real.pi)
    have hk_gt : (ψ + Real.pi / 2) * N / Real.pi < (k : ℝ) :=
      lt_of_lt_of_le hp_lt (Nat.cast_le.mpr hpk)
    have harg_le : ψ - k * Real.pi / N ≤ -Real.pi / 2 := by
      have h1 := mul_lt_mul_of_pos_right hk_gt (div_pos Real.pi_pos hNpos)
      have h2 : (ψ + Real.pi / 2) * N / Real.pi * (Real.pi / N) = ψ + Real.pi / 2 := by
        field_simp [hN0, Real.pi_ne_zero]; ring
      have h3 : (k : ℝ) * Real.pi / N = (k : ℝ) * (Real.pi / N) := by ring
      linarith
    have harg_ge : -Real.pi ≤ ψ - k * Real.pi / N := by
      have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN.le
      have h1 : (k : ℝ) * Real.pi / N ≤ Real.pi := by
        rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
      have hψ_nn : 0 ≤ ψ := hψ0
      calc -Real.pi ≤ -((k : ℝ) * Real.pi / N) := by linarith
        _ = 0 - (k : ℝ) * Real.pi / N := by ring
        _ ≤ ψ - (k : ℝ) * Real.pi / N := sub_le_sub_right hψ_nn _
    have hcos_eq : Real.cos (ψ - k * Real.pi / N) = -Real.cos (ψ - k * Real.pi / N + Real.pi) := by
      rw [Real.cos_add_pi]; ring
    rw [hcos_eq]
    have hlo : -(Real.pi / 2) ≤ ψ - k * Real.pi / N + Real.pi := by linarith [Real.pi_pos]
    have hhi : ψ - k * Real.pi / N + Real.pi ≤ Real.pi / 2 := by linarith
    have hpos := Real.cos_nonneg_of_mem_Icc ⟨hlo, hhi⟩
    linarith
  have hsplit_sum :
      ∑ k ∈ Finset.range N, |Real.cos (ψ - k * Real.pi / N)| =
      ∑ k ∈ Finset.range p, Real.cos (ψ - k * Real.pi / N) -
      ∑ k ∈ Finset.Ico p N, Real.cos (ψ - k * Real.pi / N) := by
    rw [← Finset.sum_range_add_sum_Ico _ hp_le]
    have h1 : ∑ k ∈ Finset.range p, |Real.cos (ψ - k * Real.pi / N)| =
        ∑ k ∈ Finset.range p, Real.cos (ψ - k * Real.pi / N) :=
      Finset.sum_congr rfl fun k hk => abs_of_nonneg (hcos_pos k (Finset.mem_range.mp hk))
    have h2 : ∑ k ∈ Finset.Ico p N, |Real.cos (ψ - k * Real.pi / N)| =
        -∑ k ∈ Finset.Ico p N, Real.cos (ψ - k * Real.pi / N) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      exact abs_of_nonpos (hcos_neg k hk'.1 hk'.2)
    rw [h1, h2]; ring
  set F : ℕ → ℝ := fun k => Real.sin (ψ - ((2 * (k : ℝ) - 1) * h))
  have htel : ∀ k : ℕ, 2 * Real.sin h * Real.cos (ψ - k * Real.pi / N) = F k - F (k + 1) := by
    intro k
    have harg1 : ψ - ((2 * (k : ℝ) - 1) * h) = (ψ - k * Real.pi / N) + h := by
      dsimp [h]; field_simp [hN0]; ring
    have harg2 : ψ - ((2 * ((k + 1 : ℕ) : ℝ) - 1) * h) = (ψ - k * Real.pi / N) - h := by
      dsimp [h]; push_cast; field_simp [hN0]; ring
    calc 2 * Real.sin h * Real.cos (ψ - k * Real.pi / N)
        = Real.sin ((ψ - k * Real.pi / N) + h) - Real.sin ((ψ - k * Real.pi / N) - h) := by
          have ha := Real.sin_add (ψ - k * Real.pi / N) h
          have hb := Real.sin_sub (ψ - k * Real.pi / N) h
          linarith
      _ = F k - F (k + 1) := by dsimp [F]; rw [harg1, harg2]
  have hsum1 : 2 * Real.sin h * ∑ k ∈ Finset.range p, Real.cos (ψ - k * Real.pi / N) = F 0 - F p := by
    rw [Finset.mul_sum]; simp_rw [htel]; exact Finset.sum_range_sub' F p
  have hsum2 : 2 * Real.sin h * ∑ k ∈ Finset.Ico p N, Real.cos (ψ - k * Real.pi / N) = F p - F N := by
    rw [Finset.mul_sum]; simp_rw [htel]; exact sum_Ico_sub_telescope F hp_le
  have hFN : F N = -F 0 := by
    dsimp [F]
    have harg : ψ - ((2 * (N : ℝ) - 1) * h) = (ψ - ((2 * ((0 : ℕ) : ℝ) - 1) * h)) - Real.pi := by
      dsimp [h]; push_cast; field_simp [hN0]; ring
    rw [harg, Real.sin_sub_pi]
  have hprod : 2 * Real.sin h * ∑ k ∈ Finset.range N, |Real.cos (ψ - k * Real.pi / N)| ≤ 2 := by
    rw [hsplit_sum, mul_sub, hsum1, hsum2, hFN]
    have hsin_lb := Real.neg_one_le_sin (ψ - ((2 * (p : ℝ) - 1) * h))
    have : F 0 - F p - (F p - -F 0) = -2 * F p := by ring
    rw [this]
    dsimp [F] at hsin_lb ⊢
    linarith
  rw [le_div_iff₀ hsinh]
  linarith

/-- **Theorem 1.2 (2):** `rotSelector n` is Euclidean Hausdorff–Lipschitz with
constant `L_planar n = 1 / (n * sin(π / (4n)))`. -/
theorem planar_rotated_selector_lipschitz (n : ℕ) (hn : 1 ≤ n)
    {K L : CompactConvex 2} {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) :
    eucNorm2 (rotSelector n K - rotSelector n L) ≤ L_planar n * δ := by
  set d := rotSelector n K - rotSelector n L
  by_cases hd0 : eucNorm2 d = 0
  · rw [hd0]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have harg0 : 0 < Real.pi / (4 * (n : ℝ)) := div_pos Real.pi_pos (by linarith)
    have harg1 : Real.pi / (4 * (n : ℝ)) < Real.pi := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos, (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    have hsin : 0 < Real.sin (Real.pi / (4 * n)) := Real.sin_pos_of_pos_of_lt_pi harg0 harg1
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hn0.le hsin.le)) hδ
  have hdpos : 0 < eucNorm2 d := lt_of_le_of_ne (eucNorm2_nonneg d) (Ne.symm hd0)
  set v := (1 / eucNorm2 d) • d
  have hv_norm : eucNormSq2 v = 1 := by
    dsimp [v]
    rw [eucNormSq2_smul]
    have hsq : eucNorm2 d ^ 2 = eucNormSq2 d := Real.sq_sqrt (eucNormSq2_nonneg d)
    have hne : eucNorm2 d ≠ 0 := ne_of_gt hdpos
    rw [← hsq]; field_simp [hne]
  have hdv : eucNorm2 d = dot2 d v := by
    dsimp [v]
    rw [dot2_comm, dot2_smul_left, ← eucNormSq2_eq_dot2]
    have hsq : eucNorm2 d ^ 2 = eucNormSq2 d := Real.sq_sqrt (eucNormSq2_nonneg d)
    have hne : eucNorm2 d ≠ 0 := ne_of_gt hdpos
    rw [← hsq]; field_simp [hne]; ring
  have hv0_sq : (v 0) ^ 2 ≤ 1 := by
    unfold eucNormSq2 at hv_norm; nlinarith [sq_nonneg (v 1)]
  have hv0_le : |v 0| ≤ 1 := by
    rw [← Real.sqrt_sq (abs_nonneg (v 0)), sq_abs]
    calc Real.sqrt (v 0 ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv0_sq
      _ = 1 := Real.sqrt_one
  set θ₀ := Real.arccos (v 0)
  set φ : ℝ := if 0 ≤ v 1 then θ₀ else -θ₀
  have hcos_φ : Real.cos φ = v 0 := by
    have hcc : Real.cos θ₀ = v 0 := Real.cos_arccos (abs_le.mp hv0_le).1 (abs_le.mp hv0_le).2
    dsimp [φ]; split_ifs
    · exact hcc
    · rw [Real.cos_neg]; exact hcc
  have hsin_φ : Real.sin φ = v 1 := by
    have hs : Real.sin θ₀ = Real.sqrt (1 - (v 0) ^ 2) := Real.sin_arccos (v 0)
    have hv1_sq : (v 1) ^ 2 = 1 - (v 0) ^ 2 := by
      unfold eucNormSq2 at hv_norm; linarith
    dsimp [φ]; split_ifs with h1
    · rw [hs, ← hv1_sq, Real.sqrt_sq h1]
    · push_neg at h1
      rw [Real.sin_neg, hs, ← hv1_sq, Real.sqrt_sq_eq_abs, abs_of_neg h1]; ring
  have hd_eq : d = (1 / (2 * (n : ℝ))) •
      ∑ k ∈ Finset.range (4 * n), (supp2 K (rotDir n k) - supp2 L (rotDir n k)) • rotDir n k := by
    dsimp [d]
    rw [rotSelector_eq_sum4n n hn K, rotSelector_eq_sum4n n hn L, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_smul]
  have hsum_dot : dot2 d v = (1 / (2 * (n : ℝ))) *
      ∑ k ∈ Finset.range (4 * n), (supp2 K (rotDir n k) - supp2 L (rotDir n k)) * dot2 (rotDir n k) v := by
    rw [hd_eq, dot2_smul_left]
    congr 1
    induction Finset.range (4 * n) using Finset.induction_on with
    | empty => simp [dot2]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dot2_add_left, dot2_smul_left, ih]
  have hbound4n :
      dot2 d v ≤ (δ / (2 * (n : ℝ))) * ∑ k ∈ Finset.range (4 * n), |dot2 (rotDir n k) v| := by
    rw [hsum_dot]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.range (4 * n),
          (supp2 K (rotDir n k) - supp2 L (rotDir n k)) * dot2 (rotDir n k) v
        ≤ (1 / (2 * (n : ℝ))) * ∑ k ∈ Finset.range (4 * n), δ * |dot2 (rotDir n k) v| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun k _ => ?_
          have hs := supp2_diff_le hH (rotDir_eucNormSq2 n k)
          have h1 : (supp2 K (rotDir n k) - supp2 L (rotDir n k)) * dot2 (rotDir n k) v ≤
              |(supp2 K (rotDir n k) - supp2 L (rotDir n k)) * dot2 (rotDir n k) v| := le_abs_self _
          rw [abs_mul] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      _ = (δ / (2 * (n : ℝ))) * ∑ k ∈ Finset.range (4 * n), |dot2 (rotDir n k) v| := by
          rw [← Finset.mul_sum]; ring
  have hdot_cos : ∀ k : ℕ, dot2 (rotDir n k) v = Real.cos (φ - k * Real.pi / (2 * n)) := by
    intro k
    unfold dot2 rotDir
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead,
      ← hcos_φ, ← hsin_φ]
    rw [Real.cos_sub]; ring
  have hdouble :
      ∑ k ∈ Finset.range (4 * n), |dot2 (rotDir n k) v| =
      2 * ∑ k ∈ Finset.range (2 * n), |Real.cos (φ - k * Real.pi / (2 * n : ℕ))| := by
    have h4 : 4 * n = 2 * n + 2 * n := by omega
    rw [h4, Finset.sum_range_add]
    have hper : ∀ k : ℕ, |dot2 (rotDir n (2 * n + k)) v| = |Real.cos (φ - k * Real.pi / (2 * n : ℕ))| := by
      intro k
      have hk : 2 * n + k = k + 2 * n := by omega
      rw [hk, rotDir_neg n k hn]
      have hneg : dot2 (-rotDir n k) v = -dot2 (rotDir n k) v := by
        unfold dot2; simp only [Pi.neg_apply]; ring
      rw [hneg, abs_neg, hdot_cos k]
      push_cast; ring_nf
    have hfirst : ∑ k ∈ Finset.range (2 * n), |dot2 (rotDir n k) v| =
        ∑ k ∈ Finset.range (2 * n), |Real.cos (φ - k * Real.pi / (2 * n : ℕ))| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hdot_cos k]; push_cast; rfl
    have hsecond : ∑ k ∈ Finset.range (2 * n), |dot2 (rotDir n (2 * n + k)) v| =
        ∑ k ∈ Finset.range (2 * n), |Real.cos (φ - k * Real.pi / (2 * n : ℕ))| :=
      Finset.sum_congr rfl fun k _ => hper k
    rw [hfirst, hsecond]; ring
  have hcos_sum := sum_abs_cos_le (2 * n) (by omega) φ
  have hsin_eq : Real.sin (Real.pi / (2 * ((2 * n : ℕ) : ℝ))) = Real.sin (Real.pi / (4 * n)) := by
    push_cast; ring_nf
  rw [hsin_eq] at hcos_sum
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc eucNorm2 d = dot2 d v := hdv
    _ ≤ (δ / (2 * (n : ℝ))) * ∑ k ∈ Finset.range (4 * n), |dot2 (rotDir n k) v| := hbound4n
    _ = (δ / (n : ℝ)) * ∑ k ∈ Finset.range (2 * n), |Real.cos (φ - k * Real.pi / (2 * n : ℕ))| := by
        rw [hdouble]; ring
    _ ≤ (δ / (n : ℝ)) * (1 / Real.sin (Real.pi / (4 * n))) :=
        mul_le_mul_of_nonneg_left hcos_sum (by positivity)
    _ = L_planar n * δ := by unfold L_planar; ring

/-- **Theorem 1.2 (3):** `L_planar n → 4 / π` as `n → ∞` (`sin x / x → 1`). -/
theorem planar_rotated_const_tendsto :
    Filter.Tendsto L_planar Filter.atTop (nhds (4 / Real.pi)) := by
  have hdiv : Filter.Tendsto (fun n : ℕ => Real.pi / (4 * (n : ℝ))) Filter.atTop (nhds 0) := by
    have : (fun n : ℕ => Real.pi / (4 * (n : ℝ))) = fun n : ℕ => (Real.pi / 4) / (n : ℝ) := by
      ext n; ring
    rw [this]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hne : ∀ᶠ n : ℕ in Filter.atTop, Real.pi / (4 * (n : ℝ)) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hsinx : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have heq : (fun t : ℝ => t⁻¹ * Real.sin t) = (fun x : ℝ => Real.sin x / x) := by
      ext t; ring
    simpa [sub_zero, Real.sin_zero, Real.cos_zero, smul_eq_mul, heq] using hd
  have hcomp : Filter.Tendsto (fun n : ℕ => Real.sin (Real.pi / (4 * (n : ℝ))) / (Real.pi / (4 * (n : ℝ))))
      Filter.atTop (nhds 1) :=
    hsinx.comp (tendsto_nhdsWithin_iff.mpr ⟨hdiv, hne⟩)
  have hL : ∀ᶠ n : ℕ in Filter.atTop,
      L_planar n = (4 / Real.pi) / (Real.sin (Real.pi / (4 * (n : ℝ))) / (Real.pi / (4 * (n : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold L_planar
    field_simp [hn0, Real.pi_ne_zero]; ring
  refine Filter.Tendsto.congr' (hL.mono fun n hn => hn.symm) ?_
  simpa using tendsto_const_nhds.div hcomp one_ne_zero

end PlanarBoxAndRotated

section DeepAndCheap

private lemma section_midpoint_convex_comb (K : CompactConvex 2) (i : Fin 2)
    (a : Fin 2 → ℝ) (haK : a ∈ K.carrier) :
    ∃ y ∈ K.carrier,
      insertCoord i (coordMid K i) (fun _ => coordMid (projSectionCC K i) 0) =
        (1 / 4 : ℝ) • a + (3 / 4 : ℝ) • y := by
  set p := insertCoord i (coordMid K i) (fun _ => coordMid (projSectionCC K i) 0)
  have hp_sec : p ∈ centralSection K i := by
    have hmem := selector_mem (θ := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (m := 1) le_rfl (projSectionCC K i)
    rcases hmem with ⟨x, hxsec, hxrem⟩
    have hins : p = x := by
      dsimp only [p, insertCoord]
      have hsel : (fun _ : Fin 1 => coordMid (projSectionCC K i) 0) = selector (1 / 2) (projSectionCC K i) := rfl
      rw [hsel, ← hxrem, ← hxsec.2]
      exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) i x
    rwa [hins]
  have hstep1 : ∃ cstar ∈ centralSection K i, ∃ μ : ℝ, (1 / 2 : ℝ) ≤ μ ∧ μ ≤ 1 ∧
      ∃ xend ∈ K.carrier, cstar = μ • a + (1 - μ) • xend := by
    by_cases hw : coordWidth K i = 0
    · have ha_eq : a i = coordMid K i := by
        have h1 := coordMin_le K i haK
        have h2 := le_coordMax K i haK
        unfold coordWidth at hw; unfold coordMid; linarith
      refine ⟨a, ⟨haK, ha_eq⟩, 1, by norm_num, le_rfl, a, haK, ?_⟩
      funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hwpos : 0 < coordWidth K i := lt_of_le_of_ne (coordWidth_nonneg K i) (Ne.symm hw)
      by_cases hale : a i ≤ coordMid K i
      · obtain ⟨xmax, hmaxK, hxmax⟩ := exists_mem_coordMax K i
        have hden : 0 < coordMax K i - a i := by
          unfold coordWidth at hwpos; unfold coordMid at hale; linarith
        set μ : ℝ := ((coordMax K i - coordMin K i) / 2) / (coordMax K i - a i)
        have hμ0 : (1 / 2 : ℝ) ≤ μ := by
          rw [le_div_iff₀ hden]
          have := coordMin_le K i haK
          unfold coordMid at hale
          linarith
        have hμ1 : μ ≤ 1 := by
          rw [div_le_one hden]
          unfold coordMid at hale
          linarith
        refine ⟨μ • a + (1 - μ) • xmax, ⟨K.convex haK hmaxK (by linarith) (by linarith) (by ring), ?_⟩,
          μ, hμ0, hμ1, xmax, hmaxK, rfl⟩
        dsimp [μ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxmax]
        field_simp [ne_of_gt hden]; unfold coordMid; ring
      · push_neg at hale
        obtain ⟨xmin, hminK, hxmin⟩ := exists_mem_coordMin K i
        have hden : 0 < a i - coordMin K i := by
          unfold coordWidth at hwpos; unfold coordMid at hale; linarith
        set μ : ℝ := ((coordMax K i - coordMin K i) / 2) / (a i - coordMin K i)
        have hμ0 : (1 / 2 : ℝ) ≤ μ := by
          rw [le_div_iff₀ hden]
          have := le_coordMax K i haK
          unfold coordMid at hale
          linarith
        have hμ1 : μ ≤ 1 := by
          rw [div_le_one hden]
          unfold coordMid at hale
          linarith
        refine ⟨μ • a + (1 - μ) • xmin, ⟨K.convex haK hminK (by linarith) (by linarith) (by ring), ?_⟩,
          μ, hμ0, hμ1, xmin, hminK, rfl⟩
        change μ * a i + (1 - μ) * xmin i = coordMid K i
        rw [hxmin]; dsimp [μ]; field_simp [ne_of_gt hden]; unfold coordMid; ring
  obtain ⟨cstar, hcstar_sec, μ, hμ0, hμ1, xend, hxendK, hcstar_eq⟩ := hstep1
  set S := projSectionCC K i
  obtain ⟨u_lo, hu_lo_mem, hu_lo⟩ := exists_mem_coordMin S 0
  obtain ⟨u_hi, hu_hi_mem, hu_hi⟩ := exists_mem_coordMax S 0
  rcases hu_lo_mem with ⟨xlo, hxlo_sec, hxlo_rem⟩
  rcases hu_hi_mem with ⟨xhi, hxhi_sec, hxhi_rem⟩
  have hxlo_coord : Fin.removeNth i xlo 0 = coordMin S 0 := by rw [hxlo_rem, hu_lo]
  have hxhi_coord : Fin.removeNth i xhi 0 = coordMax S 0 := by rw [hxhi_rem, hu_hi]
  have hc_mem_S : Fin.removeNth i cstar ∈ S.carrier := ⟨cstar, hcstar_sec, rfl⟩
  have hc_ge : coordMin S 0 ≤ Fin.removeNth i cstar 0 := coordMin_le S 0 hc_mem_S
  have hc_le : Fin.removeNth i cstar 0 ≤ coordMax S 0 := le_coordMax S 0 hc_mem_S
  have hstep2 : ∃ lam : ℝ, (1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 ∧ ∃ xfar ∈ K.carrier,
      p = lam • cstar + (1 - lam) • xfar := by
    by_cases hSw : coordWidth S 0 = 0
    · have hceq : Fin.removeNth i cstar = (fun _ => coordMid S 0) := by
        have hD : infDiam S = 0 := by
          unfold infDiam
          rw [dif_pos Finset.univ_nonempty]
          refine le_antisymm ?_ (by
            have h0 := Finset.le_sup' (coordWidth S) (Finset.mem_univ (0 : Fin 1))
            linarith [hSw])
          refine Finset.sup'_le _ _ fun k _ => ?_
          fin_cases k; exact hSw.le
        have heq := eq_coordMid_of_infDiam_eq_zero S hD hc_mem_S
        ext k; fin_cases k; exact congrFun heq 0
      have hpeq : p = cstar := by
        dsimp [p, insertCoord]
        rw [← hceq, ← hcstar_sec.2]
        exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) i cstar
      refine ⟨1, by norm_num, le_rfl, cstar, hcstar_sec.1, ?_⟩
      rw [hpeq]; funext k; simp
    · have hSw_pos : 0 < coordWidth S 0 := lt_of_le_of_ne (coordWidth_nonneg S 0) (Ne.symm hSw)
      by_cases hcle : Fin.removeNth i cstar 0 ≤ coordMid S 0
      · have hden : 0 < coordMax S 0 - Fin.removeNth i cstar 0 := by
          unfold coordWidth at hSw_pos; unfold coordMid at hcle; linarith
        set lam : ℝ := ((coordMax S 0 - coordMin S 0) / 2) / (coordMax S 0 - Fin.removeNth i cstar 0)
        have hlam0 : (1 / 2 : ℝ) ≤ lam := by
          rw [le_div_iff₀ hden]; unfold coordMid at hcle; linarith
        have hlam1 : lam ≤ 1 := by
          rw [div_le_one hden]; unfold coordMid at hcle; linarith
        refine ⟨lam, hlam0, hlam1, xhi, hxhi_sec.1, ?_⟩
        have hrhs_sec : lam • cstar + (1 - lam) • xhi ∈ centralSection K i :=
          centralSection_convex K i hcstar_sec hxhi_sec (by linarith) (by linarith) (by ring)
        have hrem_eq : Fin.removeNth i p = Fin.removeNth i (lam • cstar + (1 - lam) • xhi) := by
          funext j; fin_cases j
          dsimp [p, insertCoord]
          rw [Fin.removeNth_insertNth]
          simp only [Fin.removeNth, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hxhi' : xhi (i.succAbove 0) = coordMax S 0 := hxhi_coord
          have hc' : cstar (i.succAbove 0) = Fin.removeNth i cstar 0 := rfl
          rw [hxhi', hc']
          dsimp [lam]; field_simp [ne_of_gt hden]; unfold coordMid; ring
        have hp1 : p = insertCoord i (coordMid K i) (Fin.removeNth i p) := by
          dsimp [insertCoord]; rw [← hp_sec.2]; exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) i p).symm
        have hp2 : lam • cstar + (1 - lam) • xhi =
            insertCoord i (coordMid K i) (Fin.removeNth i (lam • cstar + (1 - lam) • xhi)) := by
          dsimp [insertCoord]; rw [← hrhs_sec.2]
          exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) i _).symm
        rw [hp1, hp2, hrem_eq]
      · push_neg at hcle
        have hden : 0 < Fin.removeNth i cstar 0 - coordMin S 0 := by
          unfold coordWidth at hSw_pos; unfold coordMid at hcle; linarith
        set lam : ℝ := ((coordMax S 0 - coordMin S 0) / 2) / (Fin.removeNth i cstar 0 - coordMin S 0)
        have hlam0 : (1 / 2 : ℝ) ≤ lam := by
          rw [le_div_iff₀ hden]; unfold coordMid at hcle; linarith
        have hlam1 : lam ≤ 1 := by
          rw [div_le_one hden]; unfold coordMid at hcle; linarith
        refine ⟨lam, hlam0, hlam1, xlo, hxlo_sec.1, ?_⟩
        have hrhs_sec : lam • cstar + (1 - lam) • xlo ∈ centralSection K i :=
          centralSection_convex K i hcstar_sec hxlo_sec (by linarith) (by linarith) (by ring)
        have hrem_eq : Fin.removeNth i p = Fin.removeNth i (lam • cstar + (1 - lam) • xlo) := by
          funext j; fin_cases j
          dsimp [p, insertCoord]
          rw [Fin.removeNth_insertNth]
          simp only [Fin.removeNth, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hxlo' : xlo (i.succAbove 0) = coordMin S 0 := hxlo_coord
          have hc' : cstar (i.succAbove 0) = Fin.removeNth i cstar 0 := rfl
          rw [hxlo', hc']
          dsimp [lam]; field_simp [ne_of_gt hden]; unfold coordMid; ring
        have hp1 : p = insertCoord i (coordMid K i) (Fin.removeNth i p) := by
          dsimp [insertCoord]; rw [← hp_sec.2]; exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) i p).symm
        have hp2 : lam • cstar + (1 - lam) • xlo =
            insertCoord i (coordMid K i) (Fin.removeNth i (lam • cstar + (1 - lam) • xlo)) := by
          dsimp [insertCoord]; rw [← hrhs_sec.2]
          exact (Fin.insertNth_self_removeNth (α := fun _ => ℝ) i _).symm
        rw [hp1, hp2, hrem_eq]
  obtain ⟨lam, hlam0, hlam1, xfar, hxfarK, hp_eq⟩ := hstep2
  set α := lam * μ
  have hα0 : (1 / 4 : ℝ) ≤ α := by dsimp [α]; nlinarith
  have hα1 : α ≤ 1 := by dsimp [α]; nlinarith
  set y0 := ((lam * (1 - μ)) / (1 - α)) • xend + ((1 - lam) / (1 - α)) • xfar
  by_cases hαeq : α = 1
  · have hp_a : p = a := by
      have hlam_eq : lam = 1 := by dsimp [α] at hαeq; nlinarith
      have hμ_eq : μ = 1 := by dsimp [α] at hαeq; nlinarith
      rw [hp_eq, hcstar_eq, hlam_eq, hμ_eq]
      funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    refine ⟨a, haK, ?_⟩
    rw [hp_a]; funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have h1α : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 hαeq)
    have hy0_mem : y0 ∈ K.carrier := by
      refine K.convex hxendK hxfarK (div_nonneg (by nlinarith) h1α.le)
        (div_nonneg (by linarith) h1α.le) ?_
      dsimp [α]; field_simp [ne_of_gt h1α]; ring
    set y : Fin 2 → ℝ := ((4 * α - 1) / 3) • a + ((4 * (1 - α)) / 3) • y0
    have hy_mem : y ∈ K.carrier :=
      K.convex haK hy0_mem (by linarith) (by linarith) (by ring)
    refine ⟨y, hy_mem, ?_⟩
    rw [hp_eq, hcstar_eq]
    funext k
    change lam * (μ * a k + (1 - μ) * xend k) + (1 - lam) * xfar k =
      (1 / 4 : ℝ) * a k + (3 / 4 : ℝ) * (((4 * α - 1) / 3) * a k +
      ((4 * (1 - α)) / 3) * (((lam * (1 - μ)) / (1 - α)) * xend k + ((1 - lam) / (1 - α)) * xfar k))
    dsimp [α]
    field_simp [ne_of_gt h1α]
    ring

private lemma r02_planar_convex_decomp (K : CompactConvex 2) {θ : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (a : Fin 2 → ℝ) (haK : a ∈ K.carrier) :
    ∃ y ∈ K.carrier, selector θ K = (1 / 4 : ℝ) • a + (3 / 4 : ℝ) • y := by
  simp only [selector]
  split_ifs with hZ
  · have hD : infDiam K = 0 := infDiam_eq_zero_of_totalWeight_eq_zero hθ1 K hZ
    have hmid : coordMid K = a := (eq_coordMid_of_infDiam_eq_zero K hD haK).symm
    refine ⟨a, haK, ?_⟩
    rw [hmid]; funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hZpos : 0 < totalWeight θ K :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeight_nonneg θ K i) (Ne.symm hZ)
    have h0 := section_midpoint_convex_comb K 0 a haK
    have h1 := section_midpoint_convex_comb K 1 a haK
    obtain ⟨y0, hy0K, hy0_eq⟩ := h0
    obtain ⟨y1, hy1K, hy1_eq⟩ := h1
    set w0 := threshWeight θ K 0 / totalWeight θ K
    set w1 := threshWeight θ K 1 / totalWeight θ K
    have hw0 : 0 ≤ w0 := div_nonneg (threshWeight_nonneg θ K 0) hZpos.le
    have hw1 : 0 ≤ w1 := div_nonneg (threshWeight_nonneg θ K 1) hZpos.le
    have hwsum : w0 + w1 = 1 := by
      dsimp [w0, w1]
      have : totalWeight θ K = threshWeight θ K 0 + threshWeight θ K 1 := by
        unfold totalWeight; rw [Fin.sum_univ_two]
      rw [← add_div, ← this, div_self hZ]
    refine ⟨w0 • y0 + w1 • y1, K.convex hy0K hy1K hw0 hw1 hwsum, ?_⟩
    rw [Fin.sum_univ_two]
    change w0 • insertCoord 0 (coordMid K 0) (fun _ => coordMid (projSectionCC K 0) 0) +
        w1 • insertCoord 1 (coordMid K 1) (fun _ => coordMid (projSectionCC K 1) 0) =
      (1 / 4 : ℝ) • a + (3 / 4 : ℝ) • (w0 • y0 + w1 • y1)
    rw [hy0_eq, hy1_eq]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc w0 * (1 / 4 * a k + 3 / 4 * y0 k) + w1 * (1 / 4 * a k + 3 / 4 * y1 k)
        = (w0 + w1) * (1 / 4 * a k) + 3 / 4 * (w0 * y0 k + w1 * y1 k) := by ring
      _ = 1 / 4 * a k + 3 / 4 * (w0 * y0 k + w1 * y1 k) := by rw [hwsum, one_mul]

/-- **Theorem 11.2 (Minkowski symmetry `≥ 1/3`):** for every `θ ∈ (0, 1)` and
every planar compact convex `K`, `s_2^(θ)(K) + (1/3)(s_2^(θ)(K) - a) ∈ K` for all `a ∈ K`. -/
theorem r02_planar_minkowski_symmetry (K : CompactConvex 2) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {a : Fin 2 → ℝ} (haK : a ∈ K.carrier) :
    (4 / 3 : ℝ) • selector θ K - (1 / 3 : ℝ) • a ∈ K.carrier := by
  obtain ⟨y, hyK, hy⟩ := r02_planar_convex_decomp K hθ0 hθ1 a haK
  have heq : (4 / 3 : ℝ) • selector θ K - (1 / 3 : ℝ) • a = y := by
    rw [hy]; funext k; simp; ring
  rwa [heq]

/-- **Theorem 11.2 (planar deep-and-cheap depth `≥ r/4`):** for every `θ ∈ (0, 1)`
and every planar `K` containing a Euclidean ball `B(a, r)`, `B(s_2^(θ)(K), r / 4) ⊆ K`. -/
theorem r02_planar_depth_ge_quarter (K : CompactConvex 2) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {a : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ x : Fin 2 → ℝ, eucNorm2 (x - a) ≤ r → x ∈ K.carrier)
    {z : Fin 2 → ℝ} (hz : eucNorm2 (z - selector θ K) ≤ r / 4) :
    z ∈ K.carrier := by
  have haK : a ∈ K.carrier := hball a (by
    unfold eucNorm2 eucNormSq2; simp [hr])
  obtain ⟨y, hyK, hy⟩ := r02_planar_convex_decomp K hθ0 hθ1 a haK
  set x := a + (4 : ℝ) • (z - selector θ K)
  have hx_ball : eucNorm2 (x - a) ≤ r := by
    have hx_sub : x - a = (4 : ℝ) • (z - selector θ K) := by
      funext k; simp [x]
    rw [hx_sub, eucNorm2_smul, abs_of_nonneg (by norm_num)]
    linarith
  have hxK : x ∈ K.carrier := hball x hx_ball
  have hz_eq : z = (1 / 4 : ℝ) • x + (3 / 4 : ℝ) • y := by
    dsimp [x]
    have h4 : (1 / 4 : ℝ) • (a + (4 : ℝ) • (z - selector θ K)) + (3 / 4 : ℝ) • y =
        z - (selector θ K - ((1 / 4 : ℝ) • a + (3 / 4 : ℝ) • y)) := by
      funext k; simp; ring
    rw [h4, ← hy, sub_self, sub_zero]
  rw [hz_eq]
  exact K.convex hxK hyK (by norm_num) (by norm_num) (by ring)

/-- Simplex obstruction family `K_i ⊂ ℝ^{m+1}` (barycentric base coords `0..m-1`, height `m`)
from Theorem 11.3. -/
def simplexBody (m : ℕ) (h : ℝ) (i : Fin m) : Set (Fin (m + 1) → ℝ) :=
  {p | (∀ j : Fin m, 0 ≤ p j.castSucc) ∧
       (∑ j : Fin m, p j.castSucc = 1) ∧
       0 ≤ p (Fin.last m) ∧
       p (Fin.last m) ≤ h * p i.castSucc}

/-- Every pair `K_i, K_j` in the simplex obstruction family has `ℓ^∞` distance `≤ h`. -/
theorem simplexBody_hausdorff_le (m : ℕ) {h : ℝ} (hh : 0 ≤ h) (i j : Fin m) :
    ∀ p ∈ simplexBody m h i, ∃ q ∈ simplexBody m h j, ∀ k : Fin (m + 1), |p k - q k| ≤ h := by
  intro p hp
  rcases hp with ⟨hp_nn, hp_sum, hp_z0, hp_zh⟩
  set q : Fin (m + 1) → ℝ := Fin.snoc (fun r : Fin m => p r.castSucc) (min (p (Fin.last m)) (h * p j.castSucc))
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r; simp [q, hp_nn r]
  · simp [q, hp_sum]
  · simp only [q, Fin.snoc_last]
    exact le_min hp_z0 (mul_nonneg hh (hp_nn j))
  · simp only [q, Fin.snoc_last, Fin.snoc_castSucc]
    exact min_le_right _ _
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · simp only [q, Fin.snoc_last]
      rw [abs_le]
      have hmin_le : min (p (Fin.last m)) (h * p j.castSucc) ≤ p (Fin.last m) := min_le_left _ _
      have hj_le1 : p j.castSucc ≤ 1 := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun r _ => hp_nn r) (Finset.mem_univ j)
      have hi_le1 : p i.castSucc ≤ 1 := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun r _ => hp_nn r) (Finset.mem_univ i)
      have hmin_ge : 0 ≤ min (p (Fin.last m)) (h * p j.castSucc) :=
        le_min hp_z0 (mul_nonneg hh (hp_nn j))
      constructor
      · linarith
      · have : p (Fin.last m) ≤ h := le_trans hp_zh (by nlinarith)
        linarith
    · intro r
      simp [q, hh]

/-- **Theorem 11.3 (`1/m` deep-and-cheap obstruction):** any selector `s` choosing points
`s i ∈ simplexBody m h i` with vertical depth `≥ c * (h/2) * (1 - eps)` and barycentric
`ℓ^∞`-variation `≤ L * h` must satisfy `L ≥ (m * c * (1 - eps) - 1) / ((m - 1) * h)`. -/
theorem deep_selector_simplex_obstruction (m : ℕ) (hm : 2 ≤ m) {h c eps L : ℝ}
    (hh : 0 < h)
    (s : Fin m → (Fin (m + 1) → ℝ))
    (hmem : ∀ i, s i ∈ simplexBody m h i)
    (hdepth : ∀ i, c * (h / 2) * (1 - eps) ≤ s i (Fin.last m) ∧
                   c * (h / 2) * (1 - eps) ≤ h * s i i.castSucc - s i (Fin.last m))
    (hlip : ∀ i j, |s i j.castSucc - s j j.castSucc| ≤ L * h) :
    (m * c * (1 - eps) - 1) / ((m - 1 : ℝ) * h) ≤ L := by
  set i₀ : Fin m := ⟨0, by omega⟩
  have hsum_eq : ∑ j : Fin m, s i₀ j.castSucc = 1 := (hmem i₀).2.1
  have hcoord_lb : ∀ j : Fin m, c * (1 - eps) ≤ s j j.castSucc := by
    intro j
    have h1 := (hdepth j).1
    have h2 := (hdepth j).2
    have hmul : h * (c * (1 - eps)) ≤ h * s j j.castSucc := by linarith
    exact (mul_le_mul_left hh).mp hmul
  have hterm : ∀ j : Fin m,
      c * (1 - eps) - (if j = i₀ then (0 : ℝ) else L * h) ≤ s i₀ j.castSucc := by
    intro j
    split_ifs with hj
    · subst hj; simpa only [sub_zero] using hcoord_lb i₀
    · have h1 := hcoord_lb j
      have h2 := (abs_le.mp (hlip i₀ j)).1
      linarith
  have hsum_lb := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_lb
  have hsum_if : ∑ j : Fin m, (if j = i₀ then (0 : ℝ) else L * h) = ((m : ℝ) - 1) * (L * h) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [ite_true, zero_add]
    have : ∑ j ∈ Finset.univ.erase i₀, (if j = i₀ then (0 : ℝ) else L * h) =
        ∑ _j ∈ Finset.univ.erase i₀, (L * h) :=
      Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
    rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : 1 ≤ m := by omega
      simp [Nat.cast_sub this]
    rw [hm1]
  rw [hsum_if] at hsum_lb
  have hden : 0 < ((m : ℝ) - 1) * h := mul_pos (by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith) hh
  rw [div_le_iff₀ hden]
  nlinarith

end DeepAndCheap

end PlanarAndDeep
end DefinableSelector
