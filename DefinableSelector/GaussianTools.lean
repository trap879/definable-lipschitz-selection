import DefinableSelector.GaussianSteiner
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# DefinableSelector.GaussianTools

Gaussian infrastructure on `stdGauss n` (`𝒩(0, I_n)` on `Fin n → ℝ`) for the cone-moment
analysis of Theorem 1.

* **Product split** (`measurePreserving_append`): `(x, y) ↦ Fin.append x y` pushes
  `γ_k ⊗ γ_n` to `γ_{k+n}`; Tonelli (`lintegral_stdGauss_append`), Fubini
  (`integral_stdGauss_append`) and integrability transfer (`integrable_stdGauss_append_iff`);
  simp lemmas `eucNormSq_append`, `dot_append`. A first-coordinate split
  (`measurePreserving_split0`, `integral_split0_mul`, `integrable_split0_mul`) drives the
  moment inductions.
* **Gaussian dilation inequality** for `λ ≥ 1`: preimage form
  `stdGauss_le_ofReal_pow_mul_preimage_smul`, image form `stdGauss_image_smul_le`, and the
  sublevel form `stdGauss_sublevel_dilate_le`
  `(γ_k{w ≤ λ s}).toReal ≤ λ^k (γ_k{w ≤ s}).toReal` for measurable positively homogeneous `w`.
  The sublevel form holds for every real `s` (no `0 ≤ s` hypothesis is needed).
* **1D moments**: the recursion `E[x^(m+2)] = (m+1) E[x^m]`, `E[x^3] = 0`, `E[x^4] = 3`,
  `E[x^6] = 15`, integrability of `x^m` and `|x|^m` for every `m : ℕ`.
* **Polynomial moments** (all equalities): `E[(y·f)²] = |f|²`,
  `E[|y|² (y·f)²] = (n+2)|f|²`, `E[|y|⁴] = n(n+2)`, `E[|y|⁶] = n(n+2)(n+4)`,
  `E[|y|⁴ (y·f)²] = (n+2)(n+4)|f|²` (and the bound `≤ (n+4)² |f|²`), with integrability of
  `|y|^(2j)` and `|y|^(2j) (y·f)²` for every `j`.
* **Exponential moments**: for every `s < 1` (in particular `0 ≤ s < 1`),
  `E[exp(s/2 |y|²)] = (1-s)^(-n/2)`; integrability of `|y|^(2j) e^{b|y|}` and
  `|y|^(2j) (y·f)² e^{b|y|}` for all `j` and every real `b` (no sign condition needed);
  `E[e^{b|y|}] ≤ 2` when `1 ≤ n` and `n b² ≤ 1/4`.
* **Cauchy–Schwarz** (`integral_mul_le_sqrt_mul_sqrt`) for nonnegative, a.e.-strongly
  measurable, square-integrable functions on any measure.
-/

open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology

namespace DefinableSelector
namespace GaussianTools

open EuclideanGeometry GaussianSteiner

section ProductSplit

lemma measurable_append (k n : ℕ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  induction i using Fin.addCases with
  | left j => simpa [Fin.append_left] using (measurable_pi_apply j).comp measurable_fst
  | right j => simpa [Fin.append_right] using (measurable_pi_apply j).comp measurable_snd

lemma measurableEmbedding_append (k n : ℕ) :
    MeasurableEmbedding (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun z : Fin (k + n) → ℝ =>
      ((fun i => z (Fin.castAdd n i)), (fun j => z (Fin.natAdd k j))))
    (measurable_append k n) ?_ ?_ ?_
  · have hr : Set.range (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ⟨((fun i => z (Fin.castAdd n i)),
        (fun j => z (Fin.natAdd k j))), ?_⟩
      exact Fin.append_castAdd_natAdd
    rw [hr]; exact MeasurableSet.univ
  · exact (measurable_pi_lambda _ fun i => measurable_pi_apply _).prod_mk
      (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  · rintro ⟨x, y⟩
    simp [Fin.append_left, Fin.append_right]

/-- **Product split**: `(x, y) ↦ Fin.append x y` pushes `γ_k ⊗ γ_n` to `γ_{k+n}`. -/
theorem measurePreserving_append (k n : ℕ) :
    MeasurePreserving (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2)
      ((stdGauss k).prod (stdGauss n)) (stdGauss (k + n)) := by
  refine ⟨measurable_append k n, ?_⟩
  conv_rhs => rw [stdGauss]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_append k n) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin k → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun j => s (Fin.castAdd n j)) ×ˢ Set.univ.pi (fun j => s (Fin.natAdd k j)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun j => by simpa [Fin.append_left] using h (Fin.castAdd n j),
        fun j => by simpa [Fin.append_right] using h (Fin.natAdd k j)⟩
    · rintro ⟨h1, h2⟩ i
      induction i using Fin.addCases with
      | left j => simpa [Fin.append_left] using h1 j
      | right j => simpa [Fin.append_right] using h2 j
  rw [hpre, Measure.prod_prod, stdGauss, stdGauss, Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_add]

/-- Tonelli form of the product split. -/
theorem lintegral_stdGauss_append {k n : ℕ} {F : (Fin (k + n) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂stdGauss (k + n) =
      ∫⁻ y, ∫⁻ x, F (Fin.append x y) ∂stdGauss k ∂stdGauss n := by
  rw [← (measurePreserving_append k n).lintegral_comp hF]
  exact lintegral_prod_symm _ (hF.comp (measurable_append k n)).aemeasurable

/-- Integrability transfer along the product split. -/
theorem integrable_stdGauss_append_iff {k n : ℕ} {F : (Fin (k + n) → ℝ) → ℝ} :
    Integrable F (stdGauss (k + n)) ↔
      Integrable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => F (Fin.append p.1 p.2))
        ((stdGauss k).prod (stdGauss n)) :=
  ((measurePreserving_append k n).integrable_comp_emb (measurableEmbedding_append k n)).symm

/-- Fubini form of the product split. -/
theorem integral_stdGauss_append {k n : ℕ} {F : (Fin (k + n) → ℝ) → ℝ}
    (hF : Integrable F (stdGauss (k + n))) :
    ∫ z, F z ∂stdGauss (k + n) = ∫ y, ∫ x, F (Fin.append x y) ∂stdGauss k ∂stdGauss n := by
  rw [← mp_integral_comp (measurePreserving_append k n) hF.aestronglyMeasurable]
  exact integral_prod_symm _ (integrable_stdGauss_append_iff.mp hF)

@[simp] lemma eucNormSq_append {k n : ℕ} (x : Fin k → ℝ) (y : Fin n → ℝ) :
    eucNormSq (Fin.append x y) = eucNormSq x + eucNormSq y := by
  unfold eucNormSq
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

@[simp] lemma dot_append {k n : ℕ} (x x' : Fin k → ℝ) (y y' : Fin n → ℝ) :
    dot (Fin.append x y) (Fin.append x' y') = dot x x' + dot y y' := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

end ProductSplit

section OneDimMoments

lemma integrable_abs_pow_stdGauss1 (m : ℕ) : Integrable (fun x : ℝ => |x| ^ m) stdGauss1 := by
  rw [integrable_stdGauss1_iff]
  have h := (integrable_abs_pow_exp_neg_mul_sq (b := 1 / 2) (by norm_num) m).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only; rw [gaussianPDFReal_std]; ring

lemma integrable_pow_stdGauss1 (m : ℕ) : Integrable (fun x : ℝ => x ^ m) stdGauss1 :=
  (integrable_abs_pow_stdGauss1 m).mono' (continuous_pow m).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_pow])

/-- Gaussian integration-by-parts recursion `E[x^(m+2)] = (m+1) E[x^m]`. -/
theorem integral_pow_add_two_stdGauss1 (m : ℕ) :
    ∫ x, x ^ (m + 2) ∂stdGauss1 = (m + 1) * ∫ x, x ^ m ∂stdGauss1 := by
  rw [integral_stdGauss1_eq, integral_stdGauss1_eq]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t ^ (m + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      ((x ^ (m + 2) - (m + 1) * x ^ m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t ^ (m + 1)) (-(((m + 1 : ℕ) : ℝ) * x ^ m)) x := by
      simpa using (hasDerivAt_pow (m + 1) x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x))) x := by
      have hpoly : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-(1 / 2 : ℝ) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
      exact hpoly.exp
    convert h1.mul h2 using 1
    push_cast; ring
  have hI : ∀ j : ℕ, Integrable (fun x : ℝ => x ^ j * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    fun j => (integrable_abs_pow_exp_neg_mul_sq (b := 1 / 2) (by norm_num) j).mono'
      ((continuous_pow j).mul ((continuous_const.mul (continuous_pow 2)).rexp)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)])
  have hf : Integrable (fun t : ℝ => -t ^ (m + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume := by
    refine (hI (m + 1)).neg.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply]; ring
  have hf' : Integrable
      (fun x : ℝ => (x ^ (m + 2) - (m + 1) * x ^ m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    refine ((hI (m + 2)).sub ((hI m).const_mul ((m : ℝ) + 1))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf
  have hsplit : ∫ x : ℝ, (x ^ (m + 2) - (m + 1) * x ^ m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      (∫ x : ℝ, x ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) -
        (m + 1) * ∫ x : ℝ, x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    rw [← integral_mul_left, ← integral_sub (hI (m + 2)) ((hI m).const_mul _)]
    congr 1; funext x; ring
  have hkey : (∫ x : ℝ, x ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      (m + 1) * ∫ x : ℝ, x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by linarith
  have hpdf : ∀ j : ℕ, ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ j =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ j * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    intro j; rw [← integral_mul_left]; congr 1; funext x; rw [gaussianPDFReal_std]; ring
  rw [hpdf, hpdf, hkey]; ring

lemma integral_pow_zero_stdGauss1 : ∫ x : ℝ, x ^ 0 ∂stdGauss1 = 1 := by simp

lemma integral_pow_three_stdGauss1 : ∫ x : ℝ, x ^ 3 ∂stdGauss1 = 0 := by
  have h := integral_pow_add_two_stdGauss1 1
  simp only [pow_one, integral_id_stdGauss1, mul_zero] at h
  exact h

/-- `E[x^4] = 3`. -/
theorem integral_pow_four_stdGauss1 : ∫ x : ℝ, x ^ 4 ∂stdGauss1 = 3 := by
  have h := integral_pow_add_two_stdGauss1 2
  rw [integral_sq_stdGauss1] at h
  norm_num at h; exact h

/-- `E[x^6] = 15`. -/
theorem integral_pow_six_stdGauss1 : ∫ x : ℝ, x ^ 6 ∂stdGauss1 = 15 := by
  have h := integral_pow_add_two_stdGauss1 4
  rw [integral_pow_four_stdGauss1] at h
  norm_num at h; exact h

end OneDimMoments

section SplitZero

/-- Splitting off the first coordinate: `g ↦ (g 0, (g j.succ)_j)` pushes `γ_{n+1}` to
`γ_1 ⊗ γ_n`. -/
lemma measurePreserving_split0 (n : ℕ) :
    MeasurePreserving (fun g : Fin (n + 1) → ℝ => (g 0, fun j : Fin n => g j.succ))
      (stdGauss (n + 1)) (stdGauss1.prod (stdGauss n)) := by
  have h : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      (stdGauss (n + 1)) (stdGauss1.prod (stdGauss n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stdGauss1) 0
  have heq : (fun g : Fin (n + 1) → ℝ => (g 0, fun j : Fin n => g j.succ)) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
    funext g
    refine Prod.ext rfl (funext fun j => ?_)
    simp [Fin.tail]
  rw [heq]; exact h

lemma eucNormSq_split0 {n : ℕ} (g : Fin (n + 1) → ℝ) :
    eucNormSq g = (g 0) ^ 2 + eucNormSq (fun j : Fin n => g j.succ) := by
  unfold eucNormSq; rw [Fin.sum_univ_succ]

theorem integral_split0_mul {n : ℕ} {a : ℝ → ℝ} {b : (Fin n → ℝ) → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    ∫ g : Fin (n + 1) → ℝ, a (g 0) * b (fun j => g j.succ) ∂stdGauss (n + 1) =
      (∫ x, a x ∂stdGauss1) * ∫ y, b y ∂stdGauss n := by
  have h := mp_integral_comp (f := fun p : ℝ × (Fin n → ℝ) => a p.1 * b p.2)
    (measurePreserving_split0 n)
    ((ha.comp continuous_fst).mul (hb.comp continuous_snd)).aestronglyMeasurable
  exact h.trans (integral_prod_mul a b)

theorem integrable_split0_mul {n : ℕ} {a : ℝ → ℝ} {b : (Fin n → ℝ) → ℝ}
    (ha : Integrable a stdGauss1) (hb : Integrable b (stdGauss n)) :
    Integrable (fun g : Fin (n + 1) → ℝ => a (g 0) * b (fun j => g j.succ)) (stdGauss (n + 1)) :=
  mp_integrable_comp (f := fun p : ℝ × (Fin n → ℝ) => a p.1 * b p.2)
    (measurePreserving_split0 n) (ha.prod_mul hb)

end SplitZero

section ExpMoments

lemma integrable_exp_sq_stdGauss1 {s : ℝ} (hs : s < 1) :
    Integrable (fun x : ℝ => Real.exp (s / 2 * x ^ 2)) stdGauss1 := by
  rw [integrable_stdGauss1_iff]
  have h := (integrable_exp_neg_mul_sq (b := (1 - s) / 2) (by linarith)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only; rw [gaussianPDFReal_std, mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_exp_sq_stdGauss1 {s : ℝ} (hs : s < 1) :
    ∫ x : ℝ, Real.exp (s / 2 * x ^ 2) ∂stdGauss1 = (1 - s) ^ (-(1 : ℝ) / 2) := by
  have h1s : 0 < 1 - s := by linarith
  rw [integral_stdGauss1_eq]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x * Real.exp (s / 2 * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - s) / 2) * x ^ 2) := by
    funext x; rw [gaussianPDFReal_std, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, integral_mul_left, integral_gaussian]
  rw [show Real.pi / ((1 - s) / 2) = 2 * Real.pi / (1 - s) by field_simp; ring,
    Real.sqrt_div (by positivity), show (-(1 : ℝ) / 2) = -(1 / 2) by ring,
    Real.rpow_neg h1s.le, ← Real.sqrt_eq_rpow]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs' : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr h1s
  field_simp

private lemma exp_moment_aux {s : ℝ} (hs : s < 1) : ∀ n : ℕ,
    Integrable (fun y : Fin n → ℝ => Real.exp (s / 2 * eucNormSq y)) (stdGauss n) ∧
      ∫ y, Real.exp (s / 2 * eucNormSq y) ∂stdGauss n = (1 - s) ^ (-(n : ℝ) / 2)
  | 0 => by
    have h0 : ∀ y : Fin 0 → ℝ, eucNormSq y = 0 := fun y => by simp [eucNormSq]
    simp only [h0, mul_zero, Real.exp_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero]
    exact ⟨integrable_const _, by simp⟩
  | n + 1 => by
    obtain ⟨hI, hE⟩ := exp_moment_aux hs n
    have hfun : (fun g : Fin (n + 1) → ℝ => Real.exp (s / 2 * eucNormSq g)) =
        fun g => Real.exp (s / 2 * (g 0) ^ 2) *
          Real.exp (s / 2 * eucNormSq (fun j : Fin n => g j.succ)) := by
      funext g; rw [eucNormSq_split0, ← Real.exp_add]; congr 1; ring
    rw [hfun]
    refine ⟨integrable_split0_mul (a := fun x : ℝ => Real.exp (s / 2 * x ^ 2))
      (b := fun y : Fin n → ℝ => Real.exp (s / 2 * eucNormSq y))
      (integrable_exp_sq_stdGauss1 hs) hI, ?_⟩
    refine (integral_split0_mul (a := fun x : ℝ => Real.exp (s / 2 * x ^ 2))
      (b := fun y : Fin n → ℝ => Real.exp (s / 2 * eucNormSq y))
      ((continuous_const.mul (continuous_pow 2)).rexp)
      ((continuous_const.mul continuous_eucNormSq).rexp)).trans ?_
    rw [integral_exp_sq_stdGauss1 hs, hE, ← Real.rpow_add (by linarith)]
    congr 1; push_cast; ring

/-- Gaussian exponential moment: integrability of `exp(s/2 |y|²)` for `s < 1`. -/
theorem integrable_exp_half_mul_eucNormSq (n : ℕ) {s : ℝ} (hs : s < 1) :
    Integrable (fun y : Fin n → ℝ => Real.exp (s / 2 * eucNormSq y)) (stdGauss n) :=
  (exp_moment_aux hs n).1

/-- Gaussian exponential moment: `E[exp(s/2 |y|²)] = (1 - s)^(-n/2)` for `s < 1`. -/
theorem integral_exp_half_mul_eucNormSq (n : ℕ) {s : ℝ} (hs : s < 1) :
    ∫ y, Real.exp (s / 2 * eucNormSq y) ∂stdGauss n = (1 - s) ^ (-(n : ℝ) / 2) :=
  (exp_moment_aux hs n).2

lemma dot_sq_le_eucNormSq_mul {n : ℕ} (y f : Fin n → ℝ) :
    (dot y f) ^ 2 ≤ eucNormSq y * eucNormSq f :=
  Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) y f

/-- Pointwise domination `|y|^(2j) e^{b|y|} ≤ 8^j j! e^{2b²} e^{|y|²/4}`. -/
lemma eucNormSq_pow_mul_exp_le {n : ℕ} (j : ℕ) (b : ℝ) (y : Fin n → ℝ) :
    (eucNormSq y) ^ j * Real.exp (b * eucNorm y) ≤
      (8 : ℝ) ^ j * (j.factorial : ℝ) * Real.exp (2 * b ^ 2) *
        Real.exp ((1 / 2 : ℝ) / 2 * eucNormSq y) := by
  have hS := eucNormSq_nonneg y
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have h1 : (eucNormSq y) ^ j ≤ (8 : ℝ) ^ j * j.factorial * Real.exp (eucNormSq y / 8) := by
    have h := Real.pow_div_factorial_le_exp (x := eucNormSq y / 8) (by positivity) j
    rw [div_le_iff₀ hfac, div_pow] at h
    have h8 : (0 : ℝ) < 8 ^ j := by positivity
    calc (eucNormSq y) ^ j = 8 ^ j * ((eucNormSq y) ^ j / 8 ^ j) := by field_simp
      _ ≤ 8 ^ j * (Real.exp (eucNormSq y / 8) * j.factorial) :=
          mul_le_mul_of_nonneg_left h h8.le
      _ = _ := by ring
  have h2 : Real.exp (b * eucNorm y) ≤ Real.exp (2 * b ^ 2 + eucNormSq y / 8) := by
    apply Real.exp_le_exp.mpr
    have hr := eucNorm_sq y
    nlinarith [sq_nonneg (eucNorm y - 4 * b)]
  calc (eucNormSq y) ^ j * Real.exp (b * eucNorm y)
      ≤ ((8 : ℝ) ^ j * j.factorial * Real.exp (eucNormSq y / 8)) *
          Real.exp (2 * b ^ 2 + eucNormSq y / 8) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (8 : ℝ) ^ j * j.factorial *
          (Real.exp (eucNormSq y / 8) * Real.exp (2 * b ^ 2 + eucNormSq y / 8)) := by ring
    _ = _ := by
        have he : Real.exp (eucNormSq y / 8) * Real.exp (2 * b ^ 2 + eucNormSq y / 8) =
            Real.exp (2 * b ^ 2) * Real.exp ((1 / 2 : ℝ) / 2 * eucNormSq y) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [he]; ring

/-- Integrability of `|y|^(2j) e^{b|y|}` for every `j` and every real `b`. -/
theorem integrable_eucNormSq_pow_mul_exp (n j : ℕ) (b : ℝ) :
    Integrable (fun y : Fin n → ℝ => (eucNormSq y) ^ j * Real.exp (b * eucNorm y))
      (stdGauss n) := by
  refine ((integrable_exp_half_mul_eucNormSq n (s := 1 / 2) (by norm_num)).const_mul
    ((8 : ℝ) ^ j * (j.factorial : ℝ) * Real.exp (2 * b ^ 2))).mono'
    ((continuous_eucNormSq.pow j).mul
      ((continuous_const.mul continuous_eucNorm).rexp)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := eucNormSq_nonneg y; positivity)]
  exact eucNormSq_pow_mul_exp_le j b y

/-- Integrability of `|y|^(2j) (y·f)² e^{b|y|}` for every `j` and every real `b`. -/
theorem integrable_eucNormSq_pow_mul_dot_sq_mul_exp (n j : ℕ) (f : Fin n → ℝ) (b : ℝ) :
    Integrable (fun y : Fin n → ℝ =>
      (eucNormSq y) ^ j * (dot y f) ^ 2 * Real.exp (b * eucNorm y)) (stdGauss n) := by
  refine ((integrable_eucNormSq_pow_mul_exp n (j + 1) b).const_mul (eucNormSq f)).mono'
    (((continuous_eucNormSq.pow j).mul ((continuous_dot_left f).pow 2)).mul
      ((continuous_const.mul continuous_eucNorm).rexp)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hS := eucNormSq_nonneg y
  have hE := (Real.exp_pos (b * eucNorm y)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd := dot_sq_le_eucNormSq_mul y f
  calc (eucNormSq y) ^ j * (dot y f) ^ 2 * Real.exp (b * eucNorm y)
      ≤ (eucNormSq y) ^ j * (eucNormSq y * eucNormSq f) * Real.exp (b * eucNorm y) := by
        gcongr
    _ = eucNormSq f * ((eucNormSq y) ^ (j + 1) * Real.exp (b * eucNorm y)) := by ring

theorem integrable_eucNormSq_pow (n j : ℕ) :
    Integrable (fun y : Fin n → ℝ => (eucNormSq y) ^ j) (stdGauss n) := by
  simpa using integrable_eucNormSq_pow_mul_exp n j 0

theorem integrable_eucNormSq_pow_mul_dot_sq (n j : ℕ) (f : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => (eucNormSq y) ^ j * (dot y f) ^ 2) (stdGauss n) := by
  simpa using integrable_eucNormSq_pow_mul_dot_sq_mul_exp n j f 0

theorem integrable_exp_mul_eucNorm (n : ℕ) (b : ℝ) :
    Integrable (fun y : Fin n → ℝ => Real.exp (b * eucNorm y)) (stdGauss n) := by
  simpa using integrable_eucNormSq_pow_mul_exp n 0 b

end ExpMoments

section PolyMoments

/-- `Integrable.add` with a pointwise (beta-reduced) sum, convenient for `integral_add`. -/
lemma integrable_add_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ :=
  hf.add hg

lemma integral_eucNormSq_pow_zero (n : ℕ) :
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 0 ∂stdGauss n = 1 := by simp

lemma integral_eucNormSq_pow_one (n : ℕ) :
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 1 ∂stdGauss n = n := by
  simpa using integral_eucNormSq_stdGauss n

/-- Mixed monomial moment after splitting off coordinate `0`. -/
lemma integral_split0_pow (n p q : ℕ) :
    ∫ g : Fin (n + 1) → ℝ, (g 0) ^ p * (eucNormSq (fun j : Fin n => g j.succ)) ^ q
        ∂stdGauss (n + 1) =
      (∫ x : ℝ, x ^ p ∂stdGauss1) * ∫ y : Fin n → ℝ, (eucNormSq y) ^ q ∂stdGauss n :=
  integral_split0_mul (a := fun x : ℝ => x ^ p) (b := fun y : Fin n → ℝ => (eucNormSq y) ^ q)
    (continuous_pow p) (continuous_eucNormSq.pow q)

lemma integrable_split0_pow (n p q : ℕ) :
    Integrable (fun g : Fin (n + 1) → ℝ =>
      (g 0) ^ p * (eucNormSq (fun j : Fin n => g j.succ)) ^ q) (stdGauss (n + 1)) :=
  integrable_split0_mul (a := fun x : ℝ => x ^ p) (b := fun y : Fin n → ℝ => (eucNormSq y) ^ q)
    (integrable_pow_stdGauss1 p) (integrable_eucNormSq_pow n q)

lemma dot_of_fin_zero (y f : Fin 0 → ℝ) : dot y f = 0 := by simp [dot]

lemma eucNormSq_of_fin_zero (y : Fin 0 → ℝ) : eucNormSq y = 0 := by simp [eucNormSq]

/-- Rotation reduction: `E[G(|y|²) (y·f)²] = |f|² E[G(|y|²) y₀²]`. -/
theorem integral_G_mul_dot_sq {n : ℕ} {G : ℝ → ℝ} (hG : Continuous G) (f : Fin (n + 1) → ℝ) :
    ∫ y : Fin (n + 1) → ℝ, G (eucNormSq y) * (dot y f) ^ 2 ∂stdGauss (n + 1) =
      eucNormSq f * ∫ y : Fin (n + 1) → ℝ, G (eucNormSq y) * (y 0) ^ 2 ∂stdGauss (n + 1) := by
  by_cases hf : f = 0
  · subst hf; simp
  have hfn : 0 < eucNorm f := eucNorm_pos_iff.mpr hf
  set v : Fin (n + 1) → ℝ := (eucNorm f)⁻¹ • f with hvdef
  have hv : eucNormSq v = 1 := by
    have hS : eucNormSq f ≠ 0 := mt eucNormSq_eq_zero.mp hf
    rw [hvdef, eucNormSq_smul, inv_pow, eucNorm_sq]; exact inv_mul_cancel₀ hS
  obtain ⟨Q, hQ, hQe⟩ := exists_orth_map_stdBasis_zero (Nat.succ_pos n) hv
  have hdot : ∀ x y : Fin (n + 1) → ℝ, dot (Q x) (Q y) = dot x y := by
    intro x y
    have hadd := hQ (x + y)
    rw [map_add, eucNormSq_add, eucNormSq_add, hQ x, hQ y] at hadd
    linarith
  have hmp := measurePreserving_orth_stdGauss Q hQ
  have hcont : Continuous (fun y : Fin (n + 1) → ℝ => G (eucNormSq y) * (dot y f) ^ 2) :=
    (hG.comp continuous_eucNormSq).mul ((continuous_dot_left f).pow 2)
  rw [← mp_integral_comp hmp hcont.aestronglyMeasurable, ← integral_mul_left]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hfv : f = eucNorm f • v := by
    rw [hvdef, smul_smul, mul_inv_cancel₀ hfn.ne', one_smul]
  have hd : dot (Q y) f = eucNorm f * y 0 := by
    calc dot (Q y) f = dot (Q y) (eucNorm f • v) := by rw [← hfv]
      _ = eucNorm f * dot (Q y) (Q (stdBasis ⟨0, Nat.succ_pos n⟩)) := by
          rw [dot_smul_right, hQe]
      _ = eucNorm f * y 0 := by rw [hdot, dot_stdBasis_right]; rfl
  dsimp only
  rw [hQ y, hd, mul_pow, eucNorm_sq]
  ring

/-- `E[(y·f)²] = |f|²`. -/
theorem integral_dot_sq_stdGauss (n : ℕ) (f : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, (dot y f) ^ 2 ∂stdGauss n = eucNormSq f := by
  cases n with
  | zero => simp [dot_of_fin_zero, eucNormSq_of_fin_zero]
  | succ n =>
    have h := integral_G_mul_dot_sq (G := fun _ => (1 : ℝ)) continuous_const f
    simp only [one_mul] at h
    rw [h, integral_coord_sq_stdGauss, mul_one]

theorem integrable_dot_sq_stdGauss (n : ℕ) (f : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => (dot y f) ^ 2) (stdGauss n) := by
  simpa using integrable_eucNormSq_pow_mul_dot_sq n 0 f

/-- `E[|y|⁴] = n (n + 2)`. -/
theorem integral_eucNormSq_sq_stdGauss : ∀ n : ℕ,
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 2 ∂stdGauss n = n * (n + 2)
  | 0 => by simp [eucNormSq_of_fin_zero]
  | n + 1 => by
    have hpt : (fun g : Fin (n + 1) → ℝ => (eucNormSq g) ^ 2) = fun g =>
        ((g 0) ^ 4 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 0 +
          2 * ((g 0) ^ 2 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 1)) +
          (g 0) ^ 0 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 2 := by
      funext g; rw [eucNormSq_split0]; ring
    rw [hpt, integral_add (integrable_add_fun (integrable_split0_pow n 4 0)
        ((integrable_split0_pow n 2 1).const_mul 2)) (integrable_split0_pow n 0 2),
      integral_add (integrable_split0_pow n 4 0) ((integrable_split0_pow n 2 1).const_mul 2),
      integral_mul_left, integral_split0_pow, integral_split0_pow, integral_split0_pow,
      integral_pow_four_stdGauss1, integral_sq_stdGauss1, integral_pow_zero_stdGauss1,
      integral_eucNormSq_pow_zero, integral_eucNormSq_pow_one, integral_eucNormSq_sq_stdGauss n]
    push_cast; ring

/-- `E[|y|⁶] = n (n + 2) (n + 4)`. -/
theorem integral_eucNormSq_cube_stdGauss : ∀ n : ℕ,
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 3 ∂stdGauss n = n * (n + 2) * (n + 4)
  | 0 => by simp [eucNormSq_of_fin_zero]
  | n + 1 => by
    have hpt : (fun g : Fin (n + 1) → ℝ => (eucNormSq g) ^ 3) = fun g =>
        (((g 0) ^ 6 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 0 +
          3 * ((g 0) ^ 4 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 1)) +
          3 * ((g 0) ^ 2 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 2)) +
          (g 0) ^ 0 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 3 := by
      funext g; rw [eucNormSq_split0]; ring
    have I1 := integrable_split0_pow n 6 0
    have I2 := (integrable_split0_pow n 4 1).const_mul 3
    have I3 := (integrable_split0_pow n 2 2).const_mul 3
    have I4 := integrable_split0_pow n 0 3
    rw [hpt, integral_add (integrable_add_fun (integrable_add_fun I1 I2) I3) I4,
      integral_add (integrable_add_fun I1 I2) I3,
      integral_add I1 I2, integral_mul_left, integral_mul_left,
      integral_split0_pow, integral_split0_pow, integral_split0_pow, integral_split0_pow,
      integral_pow_six_stdGauss1, integral_pow_four_stdGauss1, integral_sq_stdGauss1,
      integral_pow_zero_stdGauss1, integral_eucNormSq_pow_zero, integral_eucNormSq_pow_one,
      integral_eucNormSq_sq_stdGauss n, integral_eucNormSq_cube_stdGauss n]
    push_cast; ring

/-- `E[|y|² (y·f)²] = (n + 2) |f|²`. -/
theorem integral_eucNormSq_mul_dot_sq_stdGauss (n : ℕ) (f : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, eucNormSq y * (dot y f) ^ 2 ∂stdGauss n = (n + 2) * eucNormSq f := by
  cases n with
  | zero => simp [dot_of_fin_zero, eucNormSq_of_fin_zero]
  | succ n =>
    rw [integral_G_mul_dot_sq (G := fun r => r) continuous_id f]
    have hpt : (fun g : Fin (n + 1) → ℝ => eucNormSq g * (g 0) ^ 2) = fun g =>
        (g 0) ^ 4 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 0 +
          (g 0) ^ 2 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 1 := by
      funext g; rw [eucNormSq_split0]; ring
    rw [hpt, integral_add (integrable_split0_pow n 4 0) (integrable_split0_pow n 2 1),
      integral_split0_pow, integral_split0_pow, integral_pow_four_stdGauss1,
      integral_sq_stdGauss1, integral_eucNormSq_pow_zero, integral_eucNormSq_pow_one]
    push_cast; ring

theorem integrable_eucNormSq_mul_dot_sq_stdGauss (n : ℕ) (f : Fin n → ℝ) :
    Integrable (fun y : Fin n → ℝ => eucNormSq y * (dot y f) ^ 2) (stdGauss n) := by
  simpa using integrable_eucNormSq_pow_mul_dot_sq n 1 f

/-- `E[|y|⁴ (y·f)²] = (n + 2) (n + 4) |f|²`. -/
theorem integral_eucNormSq_sq_mul_dot_sq_stdGauss (n : ℕ) (f : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 2 * (dot y f) ^ 2 ∂stdGauss n =
      (n + 2) * (n + 4) * eucNormSq f := by
  cases n with
  | zero => simp [dot_of_fin_zero, eucNormSq_of_fin_zero]
  | succ n =>
    rw [integral_G_mul_dot_sq (G := fun r => r ^ 2) (continuous_pow 2) f]
    have hpt : (fun g : Fin (n + 1) → ℝ => (eucNormSq g) ^ 2 * (g 0) ^ 2) = fun g =>
        ((g 0) ^ 6 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 0 +
          2 * ((g 0) ^ 4 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 1)) +
          (g 0) ^ 2 * (eucNormSq (fun j : Fin n => g j.succ)) ^ 2 := by
      funext g; rw [eucNormSq_split0]; ring
    have I1 := integrable_split0_pow n 6 0
    have I2 := (integrable_split0_pow n 4 1).const_mul 2
    have I3 := integrable_split0_pow n 2 2
    rw [hpt, integral_add (integrable_add_fun I1 I2) I3, integral_add I1 I2, integral_mul_left,
      integral_split0_pow, integral_split0_pow, integral_split0_pow,
      integral_pow_six_stdGauss1, integral_pow_four_stdGauss1, integral_sq_stdGauss1,
      integral_eucNormSq_pow_zero, integral_eucNormSq_pow_one, integral_eucNormSq_sq_stdGauss n]
    push_cast; ring

/-- Upper bound form `E[|y|⁴ (y·f)²] ≤ (n + 4)² |f|²`. -/
theorem integral_eucNormSq_sq_mul_dot_sq_le (n : ℕ) (f : Fin n → ℝ) :
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ 2 * (dot y f) ^ 2 ∂stdGauss n ≤
      ((n : ℝ) + 4) ^ 2 * eucNormSq f := by
  rw [integral_eucNormSq_sq_mul_dot_sq_stdGauss]
  have := eucNormSq_nonneg f
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end PolyMoments

section Dilation

/-- The Gaussian density is radially nonincreasing: `ρ(λx) ≤ ρ(x)` for `λ ≥ 1`. -/
lemma gaussDensity_smul_le {k : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) (x : Fin k → ℝ) :
    gaussDensity k (lam • x) ≤ gaussDensity k x := by
  unfold gaussDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [eucNormSq_smul]
  have h0 := eucNormSq_nonneg x
  have h2 : 1 ≤ lam ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h0]

/-- **Gaussian dilation inequality**, preimage form: for `λ ≥ 1` and measurable `D`,
`γ_k(D) ≤ λ^k γ_k(λ⁻¹ D)` where `λ⁻¹ D = (λ • ·) ⁻¹' D`. -/
theorem stdGauss_le_ofReal_pow_mul_preimage_smul {k : ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    {D : Set (Fin k → ℝ)} (hD : MeasurableSet D) :
    stdGauss k D ≤ ENNReal.ofReal (lam ^ k) * stdGauss k ((fun x => lam • x) ⁻¹' D) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam0 : lam ≠ 0 := hlam_pos.ne'
  have hsm : Measurable (fun x : Fin k → ℝ => lam • x) := measurable_const_smul lam
  have hD' : MeasurableSet ((fun x : Fin k → ℝ => lam • x) ⁻¹' D) := hsm hD
  have hρm : Measurable (fun x : Fin k → ℝ => ENNReal.ofReal (gaussDensity k x)) :=
    (measurable_gaussDensity k).ennreal_ofReal
  rw [stdGauss_eq_withDensity, withDensity_apply _ hD, withDensity_apply _ hD',
    ← lintegral_indicator hD, ← lintegral_indicator hD']
  have hmap : Measure.map (fun x : Fin k → ℝ => lam • x) volume =
      ENNReal.ofReal |(lam ^ k)⁻¹| • (volume : Measure (Fin k → ℝ)) := by
    have := Measure.map_addHaar_smul (volume : Measure (Fin k → ℝ)) hlam0
    rwa [Module.finrank_fin_fun] at this
  have hG : Measurable (D.indicator fun x : Fin k → ℝ => ENNReal.ofReal (gaussDensity k x)) :=
    hρm.indicator hD
  have hcv : ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) (lam • x) =
      ENNReal.ofReal |(lam ^ k)⁻¹| *
        ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) x := by
    rw [← lintegral_map hG hsm, hmap, lintegral_smul_measure]
  have hpt : ∀ x : Fin k → ℝ,
      D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) (lam • x) ≤
        ((fun x => lam • x) ⁻¹' D).indicator (fun x => ENNReal.ofReal (gaussDensity k x)) x := by
    intro x
    by_cases hx : lam • x ∈ D
    · have hx' : x ∈ (fun x : Fin k → ℝ => lam • x) ⁻¹' D := hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact ENNReal.ofReal_le_ofReal (gaussDensity_smul_le hlam x)
    · rw [Set.indicator_of_not_mem hx]; exact zero_le _
  have hmono := lintegral_mono (μ := (volume : Measure (Fin k → ℝ))) hpt
  have hpow : 0 < lam ^ k := pow_pos hlam_pos k
  have hone : ENNReal.ofReal (lam ^ k) * ENNReal.ofReal |(lam ^ k)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul hpow.le, abs_of_pos (inv_pos.mpr hpow), mul_inv_cancel₀ hpow.ne',
      ENNReal.ofReal_one]
  calc ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) x
      = ENNReal.ofReal (lam ^ k) * (ENNReal.ofReal |(lam ^ k)⁻¹| *
          ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) x) := by
        rw [← mul_assoc, hone, one_mul]
    _ = ENNReal.ofReal (lam ^ k) *
          ∫⁻ x, D.indicator (fun x => ENNReal.ofReal (gaussDensity k x)) (lam • x) := by
        rw [hcv]
    _ ≤ _ := mul_le_mul_left' hmono _

/-- **Gaussian dilation inequality**, image form: `γ_k(λ C) ≤ λ^k γ_k(C)` for `λ ≥ 1`. -/
theorem stdGauss_image_smul_le {k : ℕ} {lam : ℝ} (hlam : 1 ≤ lam) {C : Set (Fin k → ℝ)}
    (hC : MeasurableSet C) :
    stdGauss k ((fun x => lam • x) '' C) ≤ ENNReal.ofReal (lam ^ k) * stdGauss k C := by
  have hlam0 : lam ≠ 0 := by intro h; rw [h] at hlam; norm_num at hlam
  have hmeas : MeasurableSet ((fun x : Fin k → ℝ => lam • x) '' C) := by
    have := (MeasurableEquiv.smul₀ (α := Fin k → ℝ) lam hlam0).measurableSet_image.mpr hC
    simpa using this
  have h := stdGauss_le_ofReal_pow_mul_preimage_smul hlam hmeas
  rwa [Set.preimage_image_eq C (smul_right_injective (Fin k → ℝ) hlam0)] at h

/-- **Gaussian dilation inequality** for sublevel sets of a positively homogeneous `w`:
`γ_k{w ≤ λ s} ≤ λ^k γ_k{w ≤ s}` for `λ ≥ 1` (any real `s`). -/
theorem stdGauss_sublevel_dilate_le {k : ℕ} {w : (Fin k → ℝ) → ℝ} (hw : Measurable w)
    (hhom : ∀ (a : ℝ) (x : Fin k → ℝ), 0 ≤ a → w (a • x) = a * w x) (s : ℝ) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    (stdGauss k {x | w x ≤ lam * s}).toReal ≤ lam ^ k * (stdGauss k {x | w x ≤ s}).toReal := by
  have hlam_pos : 0 < lam := by linarith
  have hD : MeasurableSet {x : Fin k → ℝ | w x ≤ lam * s} := measurableSet_le hw measurable_const
  have hpre : (fun x : Fin k → ℝ => lam • x) ⁻¹' {x | w x ≤ lam * s} = {x | w x ≤ s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hhom lam x hlam_pos.le]
    exact mul_le_mul_left hlam_pos
  have h := stdGauss_le_ofReal_pow_mul_preimage_smul hlam hD
  rw [hpre] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam_pos.le k)] at h'

end Dilation

section ExpBound

/-- For `n ≥ 1` and `n b² ≤ 1/4`: `E[exp(b |y|)] ≤ 2`. -/
theorem integral_exp_mul_eucNorm_le_two {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : (n : ℝ) * b ^ 2 ≤ 1 / 4) :
    ∫ y : Fin n → ℝ, Real.exp (b * eucNorm y) ∂stdGauss n ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := 1 / (2 * n) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hns : (n : ℝ) * s = 1 / 2 := by rw [hs]; field_simp; ring
  have hs1 : s < 1 := by nlinarith
  have hpt : ∀ y : Fin n → ℝ,
      Real.exp (b * eucNorm y) ≤ Real.exp (n * b ^ 2) * Real.exp (s / 2 * eucNormSq y) := by
    intro y
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    rw [← eucNorm_sq y]
    have hsq : 0 ≤ (eucNorm y - 2 * n * b) ^ 2 := sq_nonneg _
    have key : (n : ℝ) * b ^ 2 + s / 2 * eucNorm y ^ 2 - b * eucNorm y =
        s / 2 * (eucNorm y - 2 * n * b) ^ 2 := by
      have : (n : ℝ) * b ^ 2 = s / 2 * (4 * n ^ 2 * b ^ 2) := by
        have : s / 2 * (4 * n ^ 2 * b ^ 2) = 2 * (n * s) * n * b ^ 2 := by ring
        rw [this, hns]; ring
      have h2 : b * eucNorm y = s / 2 * (4 * n * b * eucNorm y) := by
        have : s / 2 * (4 * n * b * eucNorm y) = 2 * (n * s) * b * eucNorm y := by ring
        rw [this, hns]; ring
      rw [this, h2]; ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s / 2) hsq]
  have hint := integral_mono (integrable_exp_mul_eucNorm n b)
    ((integrable_exp_half_mul_eucNormSq n hs1).const_mul _) hpt
  rw [integral_mul_left, integral_exp_half_mul_eucNormSq n hs1] at hint
  have hc0 : 0 < 1 - s := by linarith
  have hpow : (1 / 2 : ℝ) ≤ (1 - s) ^ n := by
    have h := one_add_mul_le_pow (a := -s) (by linarith) n
    have : (1 : ℝ) + n * (-s) = 1 / 2 := by linarith
    rw [this, ← sub_eq_add_neg] at h
    exact h
  have hX : (1 - s) ^ (-(n : ℝ) / 2) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (Real.rpow_nonneg hc0.le _) (by norm_num)]
    rw [← Real.rpow_natCast ((1 - s) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul hc0.le,
      show (-(n : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg hc0.le, Real.rpow_natCast]
    rw [inv_le_comm₀ (pow_pos hc0 n) (by norm_num)]
    linarith
  have hE : Real.exp (n * b ^ 2) ≤ Real.sqrt 2 := by
    calc Real.exp (n * b ^ 2) ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hb
      _ ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (Real.exp_pos _).le (by norm_num)]
        have h1 : (Real.exp (1 / 4)) ^ 2 = Real.exp (1 / 2) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he := exp_one_le_279_div_100
        rw [h1]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc ∫ y : Fin n → ℝ, Real.exp (b * eucNorm y) ∂stdGauss n
      ≤ Real.exp (n * b ^ 2) * (1 - s) ^ (-(n : ℝ) / 2) := hint
    _ ≤ Real.sqrt 2 * Real.sqrt 2 :=
        mul_le_mul hE hX (Real.rpow_nonneg hc0.le _) (Real.sqrt_nonneg _)
    _ = 2 := Real.mul_self_sqrt (by norm_num)

end ExpBound

section CauchySchwarz

/-- Cauchy–Schwarz for nonnegative square-integrable functions on any measure. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hA0 : ∀ x, 0 ≤ A x) (hB0 : ∀ x, 0 ≤ B x)
    (hA2 : Integrable (fun x => A x ^ 2) μ) (hB2 : Integrable (fun x => B x ^ 2) μ) :
    ∫ x, A x * B x ∂μ ≤ Real.sqrt (∫ x, A x ^ 2 ∂μ) * Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  have hpq : Real.IsConjExponent 2 2 := ⟨by norm_num, by norm_num⟩
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  have hmA : Memℒp A (ENNReal.ofReal 2) μ := by
    rw [h2]; exact (memℒp_two_iff_integrable_sq hA).mpr hA2
  have hmB : Memℒp B (ENNReal.ofReal 2) μ := by
    rw [h2]; exact (memℒp_two_iff_integrable_sq hB).mpr hB2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hA0) (ae_of_all _ hB0) hmA hmB
  simp only [Real.rpow_two] at h
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  exact h

end CauchySchwarz

end GaussianTools
end DefinableSelector
