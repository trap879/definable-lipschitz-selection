import DefinableSelector.EuclideanGeometry
import DefinableSelector.PolynomialCore
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Slope

/-!
# DefinableSelector.GaussianSteiner

Gaussian representation of the Steiner point `steinerPoint` on `CompactConvex k` (`Fin k → ℝ`),
together with:
* Standard `k`-dimensional Gaussian measure `stdGauss k`, its density with respect to `volume`,
  moments, and `O(k)`-invariance (via `addHaar_preimage_linearMap` and Householder reflections);
* Steiner constant `steinerConst k` with `1 ≤ steinerConst k ≤ √k`, translation equivariance,
  `O(k)`-equivariance, `steinerConst k`-Lipschitzness, and intrinsicness on coordinate subspaces;
* **Lemma H.1** (`steinerPoint_proj_discrepancy`): `‖P_E st(J) - st(π_E J)‖_2 ≤ c_d R_F`;
* 1D Gaussian integration by parts for convex Lipschitz functions (`gaussian1_ibp_convex`),
  yielding membership (`steinerPoint_mem`) and **Lemma 9.1** (`steinerPoint_depth`) with
  explicit rational depth function `fDepth k Λ = (1/40) * (1 / (10 * Λ * k))^(k - 1)`.
-/

open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology Matrix

namespace DefinableSelector
namespace GaussianSteiner

open EuclideanGeometry

/-- General integrability pullback along any `MeasurePreserving` map. -/
lemma mp_integrable_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} {f : β → ℝ}
    (hmp : MeasurePreserving T μ ν) (hf : Integrable f ν) :
    Integrable (fun x => f (T x)) μ := by
  have hf' : Integrable f (Measure.map T μ) := by rwa [hmp.map_eq]
  exact (integrable_map_measure hf'.aestronglyMeasurable hmp.measurable.aemeasurable).mp hf'

/-- General integral change of variables along any `MeasurePreserving` map. -/
lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : α → β} {f : β → ℝ}
    (hmp : MeasurePreserving T μ ν) (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (T x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

section GaussianBasics

/-- Standard 1D Gaussian probability measure `𝒩(0, 1)`. -/
noncomputable def stdGauss1 : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdGauss1 :=
  instIsProbabilityMeasureGaussianReal 0 1

/-- Standard `k`-dimensional Gaussian probability measure `𝒩(0, I_k)` on `Fin k → ℝ`. -/
noncomputable def stdGauss (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => stdGauss1)

instance (k : ℕ) : IsProbabilityMeasure (stdGauss k) := by
  unfold stdGauss; infer_instance

lemma stdGauss1_eq_withDensity :
    stdGauss1 = volume.withDensity (gaussianPDF 0 1) :=
  gaussianReal_of_var_ne_zero 0 one_ne_zero

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  congr 2; ring

lemma gaussianPDFReal_std_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_std]

lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 = fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext gaussianPDFReal_std
  rw [heq]
  exact continuous_const.mul ((continuous_const.mul (continuous_pow 2)).rexp)

lemma integral_stdGauss1_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂stdGauss1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  rw [stdGauss1_eq_withDensity, gaussianPDF_def]
  have hmeas : Measurable (fun x => Real.toNNReal (gaussianPDFReal 0 1 x)) :=
    (measurable_gaussianPDFReal 0 1).real_toNNReal
  have heq : (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
      (fun x => ((Real.toNNReal (gaussianPDFReal 0 1 x) : ℝ≥0) : ℝ≥0∞)) := by
    ext x; rfl
  rw [heq, integral_withDensity_eq_integral_smul hmeas]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x)]

lemma integrable_stdGauss1_iff {f : ℝ → ℝ} :
    Integrable f stdGauss1 ↔ Integrable (fun x => gaussianPDFReal 0 1 x * f x) volume := by
  rw [stdGauss1_eq_withDensity, gaussianPDF_def]
  have hmeas : Measurable (fun x => Real.toNNReal (gaussianPDFReal 0 1 x)) :=
    (measurable_gaussianPDFReal 0 1).real_toNNReal
  have heq : (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
      (fun x => ((Real.toNNReal (gaussianPDFReal 0 1 x) : ℝ≥0) : ℝ≥0∞)) := by
    ext x; rfl
  rw [heq, integrable_withDensity_iff_integrable_smul hmeas]
  refine integrable_congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x)]

lemma integrable_abs_pow_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-b * x ^ 2)) volume := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 : Integrable (fun x : ℝ => x ^ (n : ℝ) * Real.exp (-b * x ^ 2)) volume :=
    integrable_rpow_mul_exp_neg_mul_sq hb hn
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ n * Real.exp (-b * x ^ 2)) volume :=
    ((continuous_abs.pow n).mul ((continuous_const.mul (continuous_pow 2)).rexp)).aestronglyMeasurable
  refine h0.norm.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg x) n),
    abs_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.rpow_natCast, abs_pow]

lemma integrable_abs_stdGauss1 : Integrable (fun x : ℝ => |x|) stdGauss1 := by
  rw [integrable_stdGauss1_iff]
  have h := (integrable_abs_pow_exp_neg_mul_sq (b := 1 / 2) (by norm_num) 1).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only; rw [gaussianPDFReal_std]; simp only [pow_one]; ring

lemma integrable_id_stdGauss1 : Integrable (fun x : ℝ => x) stdGauss1 :=
  integrable_abs_stdGauss1.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)

lemma integrable_sq_stdGauss1 : Integrable (fun x : ℝ => x ^ 2) stdGauss1 := by
  rw [integrable_stdGauss1_iff]
  have h := (integrable_abs_pow_exp_neg_mul_sq (b := 1 / 2) (by norm_num) 2).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only; rw [gaussianPDFReal_std, sq_abs]; ring

lemma integral_id_stdGauss1 : ∫ x : ℝ, x ∂stdGauss1 = 0 := by
  rw [integral_stdGauss1_eq]
  have hneg : ∫ x : ℝ, gaussianPDFReal 0 1 x * x = -(∫ x : ℝ, gaussianPDFReal 0 1 x * x) := by
    calc ∫ x : ℝ, gaussianPDFReal 0 1 x * x
        = ∫ x : ℝ, gaussianPDFReal 0 1 (-x) * (-x) := (integral_neg_eq_self _ _).symm
      _ = ∫ x : ℝ, -(gaussianPDFReal 0 1 x * x) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only; rw [gaussianPDFReal_std_neg]; ring
      _ = -(∫ x : ℝ, gaussianPDFReal 0 1 x * x) := integral_neg _
  linarith

private lemma tendsto_mul_exp_neg_half_sq_atTop :
    Tendsto (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht => mul_nonneg ht (Real.exp_pos _).le⟩)
    (eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
    ((tendsto_inv_atTop_zero.const_mul (2 : ℝ)).trans (by simp))
  have hexp : 1 + (1 / 2 : ℝ) * t ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * t ^ 2)]
  have hpos : 0 < Real.exp ((1 / 2 : ℝ) * t ^ 2) := Real.exp_pos _
  have htpos : 0 < t := by linarith
  have hneg_eq : Real.exp (-(1 / 2 : ℝ) * t ^ 2) = (Real.exp ((1 / 2 : ℝ) * t ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg_eq, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos htpos]
  calc t * t = t ^ 2 := by ring
    _ ≤ 2 * (1 + (1 / 2 : ℝ) * t ^ 2) := by linarith
    _ ≤ 2 * Real.exp ((1 / 2 : ℝ) * t ^ 2) := mul_le_mul_of_nonneg_left hexp (by norm_num)

lemma integral_sq_stdGauss1 : ∫ x : ℝ, x ^ 2 ∂stdGauss1 = 1 := by
  rw [integral_stdGauss1_eq]
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      ((x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (-(1 / 2 : ℝ) * (2 * x))) x := by
      have hpoly : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) (-(1 / 2 : ℝ) * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
      exact hpoly.exp
    convert h1.mul h2 using 1
    ring
  have hint2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [sq_abs] using integrable_abs_pow_exp_neg_mul_sq (b := 1 / 2) (by norm_num) 2
  have hint0 : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint : Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [sub_mul] using hint2.sub hint0
  have htend_top : Tendsto (fun t : ℝ => -t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_mul_exp_neg_half_sq_atTop.neg
    simpa [neg_mul] using h
  have htend_bot : Tendsto (fun t : ℝ => -t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atBot (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => (-t) * Real.exp (-(1 / 2 : ℝ) * (-t) ^ 2)) atBot (𝓝 0) :=
      tendsto_mul_exp_neg_half_sq_atTop.comp tendsto_neg_atBot_atTop
    simpa [neg_sq] using hcomp
  have hzero : ∫ x : ℝ, (x ^ 2 - 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint htend_bot htend_top
  have hsub_eq : ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    have : (∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) -
        (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = 0 := by
      rw [← integral_sub hint2 hint0]
      simpa [sub_mul] using hzero
    linarith
  have hone : ∫ x : ℝ, gaussianPDFReal 0 1 x = 1 :=
    integral_gaussianPDFReal_eq_one 0 one_ne_zero
  calc ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2
      = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [← integral_mul_left]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [gaussianPDFReal_std]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [hsub_eq]
    _ = ∫ x : ℝ, gaussianPDFReal 0 1 x := by
        rw [← integral_mul_left]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [gaussianPDFReal_std]
    _ = 1 := hone

/-- Elementary bound `exp 1 ≤ 279 / 100`. -/
lemma exp_one_le_279_div_100 : Real.exp 1 ≤ 279 / 100 := by
  have hexp : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 20 : ℝ)
    linarith
  have hinv : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    have hneg : Real.exp (-1 / 20 : ℝ) = (Real.exp (1 / 20 : ℝ))⁻¹ := by
      rw [show (-1 / 20 : ℝ) = -(1 / 20 : ℝ) by ring, Real.exp_neg]
    rw [hneg] at hexp
    rw [← inv_inv (Real.exp (1 / 20 : ℝ))]
    calc (Real.exp (1 / 20 : ℝ))⁻¹⁻¹ ≤ (19 / 20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
      _ = 20 / 19 := by norm_num
  have h20 : Real.exp 1 = (Real.exp (1 / 20 : ℝ)) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (Real.exp (1 / 20 : ℝ)) ^ 20 ≤ (20 / 19 : ℝ) ^ 20 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hinv 20
    _ ≤ 279 / 100 := by norm_num

lemma sqrt_two_pi_le : Real.sqrt (2 * Real.pi) ≤ 252 / 100 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 252 / 100)]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Lower bound `stdGauss1 (Iic (-1)) ≥ 1/20`. -/
lemma stdGauss1_Iic_neg_one : (1 / 20 : ℝ) ≤ (stdGauss1 (Set.Iic (-1))).toReal := by
  have hsub : Set.Icc (-2 : ℝ) (-1) ⊆ Set.Iic (-1) := fun _ hx => hx.2
  have hmono : (stdGauss1 (Set.Icc (-2 : ℝ) (-1))).toReal ≤ (stdGauss1 (Set.Iic (-1))).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  refine le_trans ?_ hmono
  rw [stdGauss1, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  swap
  · exact setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 1 x
  have hpt : ∀ x ∈ Set.Icc (-2 : ℝ) (-1), (1 / 20 : ℝ) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_std]
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hexp_ge : Real.exp (-2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp2_le : Real.exp 2 ≤ 78 / 10 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have he := exp_one_le_279_div_100
      nlinarith [Real.exp_pos 1]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hprod_le : Real.sqrt (2 * Real.pi) * Real.exp 2 ≤ 20 := by
      have hs := sqrt_two_pi_le
      nlinarith [Real.exp_pos 2]
    calc (1 / 20 : ℝ) ≤ (Real.sqrt (2 * Real.pi) * Real.exp 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (mul_pos hsqrt_pos (Real.exp_pos 2)) hprod_le
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 : ℝ) := by
          rw [mul_inv_rev, Real.exp_neg, mul_comm]
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hsqrt_pos.le)
  calc (1 / 20 : ℝ) = ∫ _x in Set.Icc (-2 : ℝ) (-1), (1 / 20 : ℝ) := by
        rw [setIntegral_const, Real.volume_Icc]
        norm_num
    _ ≤ ∫ x in Set.Icc (-2 : ℝ) (-1), gaussianPDFReal 0 1 x :=
        setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpt

/-- Lower bound `stdGauss1 (Icc (-s) s) ≥ (2/5) * s` for `0 ≤ s ≤ 1`. -/
lemma stdGauss1_Icc_symm {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (2 / 5 : ℝ) * s ≤ (stdGauss1 (Set.Icc (-s) s)).toReal := by
  rw [stdGauss1, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  swap
  · exact setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 1 x
  have hpt : ∀ x ∈ Set.Icc (-s) s, (1 / 5 : ℝ) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_std]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hs0, hs1]
    have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 168 / 100 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he := exp_one_le_279_div_100
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hprod_le : Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) ≤ 5 := by
      have hs := sqrt_two_pi_le
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc (1 / 5 : ℝ) ≤ (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (mul_pos hsqrt_pos (Real.exp_pos _)) hprod_le
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)) := by
          rw [mul_inv_rev, Real.exp_neg, mul_comm]
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr hsqrt_pos.le)
  calc (2 / 5 : ℝ) * s = ∫ _x in Set.Icc (-s) s, (1 / 5 : ℝ) := by
        rw [setIntegral_const, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
    _ ≤ ∫ x in Set.Icc (-s) s, gaussianPDFReal 0 1 x :=
        setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hpt

/-- Standard `k`-dimensional Gaussian PDF. -/
noncomputable def gaussDensity (k : ℕ) (g : Fin k → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ k * Real.exp (-(1 / 2 : ℝ) * eucNormSq g)

lemma gaussDensity_nonneg (k : ℕ) (g : Fin k → ℝ) : 0 ≤ gaussDensity k g := by
  unfold gaussDensity; positivity

lemma gaussDensity_eq_prod (k : ℕ) (g : Fin k → ℝ) :
    gaussDensity k g = ∏ i : Fin k, gaussianPDFReal 0 1 (g i) := by
  unfold gaussDensity eucNormSq
  simp_rw [gaussianPDFReal_std]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.mul_sum]

lemma measurable_gaussDensity (k : ℕ) : Measurable (gaussDensity k) := by
  unfold gaussDensity
  exact (continuous_const.mul ((continuous_const.mul continuous_eucNormSq).rexp)).measurable

/-- Product of 1D set lintegrals over a box `Set.univ.pi s` in `Fin k → ℝ`. -/
private lemma lintegral_pi_prod_rect :
    ∀ (k : ℕ) (f : ℝ → ℝ≥0∞) (_hf : Measurable f) (s : Fin k → Set ℝ)
      (_hs : ∀ i, MeasurableSet (s i)),
      ∫⁻ g in Set.univ.pi s, (∏ i : Fin k, f (g i)) ∂(volume : Measure (Fin k → ℝ)) =
        ∏ i : Fin k, ∫⁻ x in s i, f x ∂volume
  | 0, f, _, s, _ => by
      have huniv : (Set.univ.pi s : Set (Fin 0 → ℝ)) = Set.univ := by
        ext g; simp
      rw [huniv, Measure.restrict_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1
      rw [Measure.pi_of_empty]
      simp
  | k + 1, f, hf, s, hs => by
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      have hmp : MeasurePreserving e (volume.prod (volume : Measure (Fin k → ℝ)))
          (volume : Measure (Fin (k + 1) → ℝ)) :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      have hpre : e ⁻¹' (Set.univ.pi s) = s 0 ×ˢ Set.univ.pi (fun j : Fin k => s j.succ) := by
        ext ⟨x, y⟩
        simp only [e, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        constructor
        · intro h
          refine ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
        · rintro ⟨h0, hy⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa using hy j
      have hset := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun g : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f (g i)) (Set.univ.pi s)
      rw [← hset, hpre]
      have hfunc : ∀ p : ℝ × (Fin k → ℝ),
          (∏ i : Fin (k + 1), f (e p i)) = f p.1 * ∏ j : Fin k, f (p.2 j) := by
        intro ⟨x, y⟩
        rw [Fin.prod_univ_succ]
        simp [e]
      simp_rw [hfunc]
      rw [← Measure.prod_restrict]
      have hmul := lintegral_prod_mul
        (μ := (volume : Measure ℝ).restrict (s 0))
        (ν := (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi fun j : Fin k => s j.succ))
        (f := f) (g := fun y : Fin k → ℝ => ∏ j : Fin k, f (y j))
        hf.aemeasurable
        (Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j)).aemeasurable
      rw [hmul, Fin.prod_univ_succ]
      congr 1
      exact lintegral_pi_prod_rect k f hf (fun j => s j.succ) (fun j => hs j.succ)

/-- `stdGauss k` equals Lebesgue measure weighted by `gaussDensity k`. -/
theorem stdGauss_eq_withDensity (k : ℕ) :
    stdGauss k = (volume : Measure (Fin k → ℝ)).withDensity
      (fun g => ENNReal.ofReal (gaussDensity k g)) := by
  unfold stdGauss
  refine Measure.pi_eq (μ := fun _ : Fin k => stdGauss1) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have heq : ∀ g : Fin k → ℝ,
      ENNReal.ofReal (gaussDensity k g) = ∏ i : Fin k, gaussianPDF 0 1 (g i) := by
    intro g
    rw [gaussDensity_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (g i)]
    rfl
  simp_rw [heq]
  rw [lintegral_pi_prod_rect k (gaussianPDF 0 1) (measurable_gaussianPDF 0 1) s hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [stdGauss1, gaussianReal_apply 0 one_ne_zero]

/-- Coordinate projection `g ↦ g i` preserves `stdGauss k → stdGauss1`. -/
lemma measurePreserving_eval_stdGauss {k : ℕ} (i : Fin k) :
    MeasurePreserving (fun g : Fin k → ℝ => g i) (stdGauss k) stdGauss1 := by
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hpre : (fun g : Fin k → ℝ => g i) ⁻¹' s =
      Set.univ.pi (fun j : Fin k => if j = i then s else Set.univ) := by
    ext g; simp
  rw [hpre, stdGauss, Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma integrable_coord_stdGauss {k : ℕ} (i : Fin k) :
    Integrable (fun g : Fin k → ℝ => g i) (stdGauss k) :=
  mp_integrable_comp (measurePreserving_eval_stdGauss i) integrable_id_stdGauss1

lemma integrable_coord_abs_stdGauss {k : ℕ} (i : Fin k) :
    Integrable (fun g : Fin k → ℝ => |g i|) (stdGauss k) :=
  mp_integrable_comp (measurePreserving_eval_stdGauss i) integrable_abs_stdGauss1

lemma integrable_coord_sq_stdGauss {k : ℕ} (i : Fin k) :
    Integrable (fun g : Fin k → ℝ => (g i) ^ 2) (stdGauss k) :=
  mp_integrable_comp (measurePreserving_eval_stdGauss i) integrable_sq_stdGauss1

lemma integrable_eucNormSq_stdGauss (k : ℕ) :
    Integrable (fun g : Fin k → ℝ => eucNormSq g) (stdGauss k) :=
  integrable_finset_sum Finset.univ fun i _ => integrable_coord_sq_stdGauss i

lemma integrable_eucNorm_stdGauss (k : ℕ) :
    Integrable (fun g : Fin k → ℝ => eucNorm g) (stdGauss k) := by
  refine ((integrable_const (1 : ℝ)).add (integrable_eucNormSq_stdGauss k)).mono'
    continuous_eucNorm.aestronglyMeasurable ?_
  filter_upwards with g
  change |eucNorm g| ≤ 1 + eucNormSq g
  rw [abs_of_nonneg (eucNorm_nonneg g)]
  nlinarith [sq_nonneg (eucNorm g - 1), eucNorm_sq g]

lemma integrable_eucNorm_mul_coord_stdGauss {k : ℕ} (i : Fin k) :
    Integrable (fun g : Fin k → ℝ => eucNorm g * |g i|) (stdGauss k) := by
  refine (integrable_eucNormSq_stdGauss k).mono'
    (continuous_eucNorm.mul (continuous_abs.comp (continuous_apply i))).aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (eucNorm_nonneg g) (abs_nonneg _))]
  have hle := abs_apply_le_eucNorm g i
  calc eucNorm g * |g i| ≤ eucNorm g * eucNorm g := mul_le_mul_of_nonneg_left hle (eucNorm_nonneg g)
    _ = eucNormSq g := by rw [← sq, eucNorm_sq]

lemma integral_coord_stdGauss {k : ℕ} (i : Fin k) :
    ∫ g : Fin k → ℝ, g i ∂(stdGauss k) = 0 := by
  have h := mp_integral_comp (f := fun x : ℝ => x)
    (measurePreserving_eval_stdGauss i) continuous_id.aestronglyMeasurable
  rw [h]
  exact integral_id_stdGauss1

lemma integral_coord_sq_stdGauss {k : ℕ} (i : Fin k) :
    ∫ g : Fin k → ℝ, (g i) ^ 2 ∂(stdGauss k) = 1 := by
  rw [mp_integral_comp (measurePreserving_eval_stdGauss i) (continuous_pow 2).aestronglyMeasurable]
  exact integral_sq_stdGauss1

lemma integral_eucNormSq_stdGauss (k : ℕ) :
    ∫ g : Fin k → ℝ, eucNormSq g ∂(stdGauss k) = k := by
  unfold eucNormSq
  rw [integral_finset_sum Finset.univ fun i _ => integrable_coord_sq_stdGauss i]
  simp [integral_coord_sq_stdGauss]

lemma integral_coord_mul_ne_stdGauss {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    ∫ g : Fin k → ℝ, g i * g j ∂(stdGauss k) = 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hmp : MeasurePreserving e (stdGauss (n + 1)) (stdGauss1.prod (stdGauss n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stdGauss1) i
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have hcomp : (fun g : Fin (n + 1) → ℝ => g i * g (i.succAbove j')) =
        fun g => (fun p : ℝ × (Fin n → ℝ) => p.1 * p.2 j') (e g) := by
      ext g; rfl
    have hf_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => p.1 * p.2 j') :=
      continuous_fst.mul ((continuous_apply j').comp continuous_snd)
    have hf : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => p.1 * p.2 j')
        (stdGauss1.prod (stdGauss n)) := hf_cont.aestronglyMeasurable
    rw [hcomp, mp_integral_comp hmp hf,
      integral_prod_mul (f := fun x : ℝ => x) (g := fun y : Fin n → ℝ => y j'),
      integral_id_stdGauss1, zero_mul]

/-- Orthogonal maps preserve `stdGauss k`. -/
theorem measurePreserving_orth_stdGauss {k : ℕ} (Q : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) :
    MeasurePreserving Q (stdGauss k) (stdGauss k) := by
  have hdot : ∀ x y : Fin k → ℝ, dot (Q x) (Q y) = dot x y := by
    intro x y
    have hadd := hQ (x + y)
    rw [map_add, eucNormSq_add, eucNormSq_add, hQ x, hQ y] at hadd
    linarith
  let A : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    have hcol : ∀ r s : Fin k, A r s = Q (stdBasis s) r := fun r s => by
      dsimp only [A]
      rw [LinearMap.toMatrix'_apply]
      have hvec : (fun j' : Fin k => if j' = s then (1 : ℝ) else 0) = stdBasis s := by
        funext j'; simp [stdBasis, Pi.single_apply]
      rw [hvec]; rfl
    simp_rw [hcol]
    change dot (Q (stdBasis i)) (Q (stdBasis j)) = if i = j then 1 else 0
    rw [hdot]
    unfold dot stdBasis
    simp [Pi.single_apply, eq_comm]
  have hdet_sq : (LinearMap.det (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))) ^ 2 = 1 := by
    have hdetA : A.det * A.det = 1 := by
      calc A.det * A.det = Aᵀ.det * A.det := by rw [Matrix.det_transpose]
        _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
        _ = 1 := by rw [hAtA, Matrix.det_one]
    rw [← LinearMap.det_toMatrix', sq]
    exact hdetA
  have habs_det : |LinearMap.det (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| = 1 := by
    have hsq : |LinearMap.det (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| ^ 2 = 1 := by
      simpa [sq_abs] using hdet_sq
    nlinarith [abs_nonneg (LinearMap.det (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)))]
  have hdet_ne : LinearMap.det (Q : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_det; norm_num at habs_det
  have hQcont : Continuous Q := Q.toLinearMap.continuous_of_finiteDimensional
  have hQinv_cont : Continuous Q.symm := Q.symm.toLinearMap.continuous_of_finiteDimensional
  let hHomeo : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) :=
    { toEquiv := Q.toEquiv
      continuous_toFun := hQcont
      continuous_invFun := hQinv_cont }
  have hmp_vol : MeasurePreserving Q (volume : Measure (Fin k → ℝ)) volume := by
    refine ⟨hQcont.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hQcont.measurable hs]
    have hhaar := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin k → ℝ))) hdet_ne s
    rw [abs_inv, habs_det, inv_one, ENNReal.ofReal_one, one_mul] at hhaar
    exact hhaar
  refine ⟨hQcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hQcont.measurable hs, stdGauss_eq_withDensity,
    withDensity_apply _ (hQcont.measurable hs), withDensity_apply _ hs]
  have hdens : ∀ g, gaussDensity k (Q g) = gaussDensity k g := by
    intro g; unfold gaussDensity; rw [hQ g]
  have hcomp := hmp_vol.setLIntegral_comp_preimage_emb hHomeo.measurableEmbedding
    (fun y => ENNReal.ofReal (gaussDensity k y)) s
  simpa [hHomeo, hdens] using hcomp

/-- Householder reflection across hyperplane orthogonal to `w ≠ 0`. -/
noncomputable def householderEquiv {k : ℕ} (w : Fin k → ℝ) (hw : w ≠ 0) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  let c : ℝ := 2 / eucNormSq w
  let f : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x => x - (c * dot x w) • w
      map_add' := fun x y => by dsimp only; rw [dot_add_left, mul_add, add_smul]; abel
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, dot_smul_left]
        rw [smul_sub, smul_smul]; congr 2; ring }
  have hinv : ∀ x, f (f x) = x := by
    intro x
    have hw2 : eucNormSq w ≠ 0 := mt eucNormSq_eq_zero.mp hw
    dsimp [f, c]
    rw [dot_sub_left, dot_smul_left, ← eucNormSq_eq_dot]
    have hcoeff : 2 / eucNormSq w * (dot x w - 2 / eucNormSq w * dot x w * eucNormSq w) =
        -(2 / eucNormSq w * dot x w) := by
      field_simp [hw2]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  LinearEquiv.ofLinear f f (LinearMap.ext fun x => hinv x) (LinearMap.ext fun x => hinv x)

lemma householderEquiv_orth {k : ℕ} (w : Fin k → ℝ) (hw : w ≠ 0) (x : Fin k → ℝ) :
    eucNormSq (householderEquiv w hw x) = eucNormSq x := by
  have hw2 : eucNormSq w ≠ 0 := mt eucNormSq_eq_zero.mp hw
  change eucNormSq (x - ((2 / eucNormSq w) * dot x w) • w) = eucNormSq x
  rw [eucNormSq_sub, eucNormSq_smul, dot_smul_right]
  field_simp [hw2]; ring

/-- For any unit vector `v` in `ℝ^k` (`k ≥ 1`), there is an orthogonal linear equivalence
mapping `stdBasis ⟨0, hk⟩` to `v`. -/
theorem exists_orth_map_stdBasis_zero {k : ℕ} (hk : 0 < k) {v : Fin k → ℝ}
    (hv : eucNormSq v = 1) :
    ∃ Q : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ),
      (∀ x, eucNormSq (Q x) = eucNormSq x) ∧ Q (stdBasis ⟨0, hk⟩) = v := by
  by_cases hve : v = stdBasis ⟨0, hk⟩
  · exact ⟨LinearEquiv.refl ℝ _, fun _ => rfl, hve.symm⟩
  · set e0 : Fin k → ℝ := stdBasis ⟨0, hk⟩
    set w : Fin k → ℝ := v - e0
    have hw : w ≠ 0 := sub_ne_zero.mpr hve
    refine ⟨householderEquiv w hw, householderEquiv_orth w hw, ?_⟩
    have hw2 : eucNormSq w = 2 * (1 - dot e0 v) := by
      dsimp [w]
      rw [eucNormSq_sub, hv, eucNormSq_stdBasis, dot_comm]; ring
    have hew : dot e0 w = dot e0 v - 1 := by
      dsimp [w]
      rw [dot_sub_right, ← eucNormSq_eq_dot, eucNormSq_stdBasis]
    have hw2_ne : eucNormSq w ≠ 0 := mt eucNormSq_eq_zero.mp hw
    change e0 - (2 / eucNormSq w * dot e0 w) • w = v
    have hcoeff : 2 / eucNormSq w * dot e0 w = -1 := by
      rw [hw2, hew]
      have hne : 1 - dot e0 v ≠ 0 := by intro h; rw [hw2, h, mul_zero] at hw2_ne; exact hw2_ne rfl
      field_simp [hne]; ring
    rw [hcoeff, neg_one_smul, sub_neg_eq_add]
    dsimp [w]; abel

end GaussianBasics

section SteinerPoint

/-- The Steiner point `st(K)` of `K : CompactConvex k`, defined via standard Gaussian integration:
`st(K)_i = ∫ h_K(g) g_i dγ_k(g)`. -/
noncomputable def steinerPoint {k : ℕ} (K : CompactConvex k) : Fin k → ℝ :=
  fun i => ∫ g : Fin k → ℝ, supp K g * g i ∂(stdGauss k)

/-- The Steiner Lipschitz constant `c_k = ∫ |g_0| ‖g‖_2 dγ_k(g)` (0 for `k = 0`). -/
noncomputable def steinerConst (k : ℕ) : ℝ :=
  if hk : 0 < k then
    ∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂(stdGauss k)
  else
    0

lemma integrable_supp_mul_coord {k : ℕ} (K : CompactConvex k) (i : Fin k) :
    Integrable (fun g : Fin k → ℝ => supp K g * g i) (stdGauss k) := by
  obtain ⟨x₀, hx₀, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
  set R : ℝ := eucNorm x₀
  have hR : ∀ x ∈ K.carrier, eucNorm x ≤ R := fun x hx => hmax hx
  have hsupp_le : ∀ g, |supp K g| ≤ R * eucNorm g := by
    intro g
    have h := supp_sub_le_of_bound K hR g 0
    simpa [supp_zero] using h
  refine ((integrable_eucNorm_mul_coord_stdGauss i).const_mul R).mono'
    ((continuous_supp K).mul (continuous_apply i)).aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs, abs_mul]
  calc |supp K g| * |g i| ≤ (R * eucNorm g) * |g i| :=
        mul_le_mul_of_nonneg_right (hsupp_le g) (abs_nonneg _)
    _ = R * (eucNorm g * |g i|) := by ring

lemma dot_steinerPoint {k : ℕ} (K : CompactConvex k) (v : Fin k → ℝ) :
    dot (steinerPoint K) v = ∫ g : Fin k → ℝ, supp K g * dot g v ∂(stdGauss k) := by
  unfold dot steinerPoint
  calc ∑ i : Fin k, (∫ g, supp K g * g i ∂stdGauss k) * v i
      = ∑ i : Fin k, ∫ g, (supp K g * g i) * v i ∂stdGauss k := by
        refine Finset.sum_congr rfl fun i _ => (integral_mul_right _ _).symm
    _ = ∫ g, ∑ i : Fin k, (supp K g * g i) * v i ∂stdGauss k :=
        (integral_finset_sum Finset.univ fun i _ => (integrable_supp_mul_coord K i).mul_const (v i)).symm
    _ = ∫ g, supp K g * ∑ i : Fin k, g i * v i ∂stdGauss k := by
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        dsimp only
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma one_le_steinerConst {k : ℕ} (hk : 0 < k) : 1 ≤ steinerConst k := by
  simp only [steinerConst, hk, dite_true]
  calc (1 : ℝ) = ∫ g : Fin k → ℝ, (g ⟨0, hk⟩) ^ 2 ∂stdGauss k :=
        (integral_coord_sq_stdGauss ⟨0, hk⟩).symm
    _ ≤ ∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k := by
        refine integral_mono (integrable_coord_sq_stdGauss ⟨0, hk⟩) ?_ fun g => ?_
        · simpa [mul_comm] using integrable_eucNorm_mul_coord_stdGauss ⟨0, hk⟩
        · rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left (abs_apply_le_eucNorm g ⟨0, hk⟩) (abs_nonneg _)

lemma steinerConst_nonneg (k : ℕ) : 0 ≤ steinerConst k := by
  by_cases hk : 0 < k
  · linarith [one_le_steinerConst hk]
  · simp [steinerConst, hk]

lemma steinerConst_le_sqrt (k : ℕ) : steinerConst k ≤ Real.sqrt k := by
  by_cases hk : 0 < k
  · simp only [steinerConst, hk, dite_true]
    have hcs : (∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k) ^ 2 ≤ (k : ℝ) := by
      set s : ℝ := Real.sqrt k
      have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
      have hint_lhs : Integrable (fun g : Fin k → ℝ => |g ⟨0, hk⟩| * eucNorm g) (stdGauss k) := by
        simpa [mul_comm] using integrable_eucNorm_mul_coord_stdGauss ⟨0, hk⟩
      have hint_rhs : Integrable (fun g : Fin k → ℝ =>
          (s / 2) * (g ⟨0, hk⟩) ^ 2 + (1 / (2 * s)) * eucNormSq g) (stdGauss k) :=
        ((integrable_coord_sq_stdGauss ⟨0, hk⟩).const_mul _).add
          ((integrable_eucNormSq_stdGauss k).const_mul _)
      have hmono : ∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k ≤
          ∫ g : Fin k → ℝ, ((s / 2) * (g ⟨0, hk⟩) ^ 2 + (1 / (2 * s)) * eucNormSq g) ∂stdGauss k := by
        refine integral_mono hint_lhs hint_rhs fun g => ?_
        have hsq : 0 ≤ (Real.sqrt s * |g ⟨0, hk⟩| - (Real.sqrt s)⁻¹ * eucNorm g) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs.le
        have h2 : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, h1]
        have h3 : Real.sqrt s * (Real.sqrt s)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne'
        have h4 : (Real.sqrt s * |g ⟨0, hk⟩| - (Real.sqrt s)⁻¹ * eucNorm g) ^ 2 =
            s * (g ⟨0, hk⟩) ^ 2 - 2 * (|g ⟨0, hk⟩| * eucNorm g) + s⁻¹ * eucNormSq g := by
          have : (Real.sqrt s * |g ⟨0, hk⟩| - (Real.sqrt s)⁻¹ * eucNorm g) ^ 2 =
              (Real.sqrt s) ^ 2 * |g ⟨0, hk⟩| ^ 2 -
              2 * (Real.sqrt s * (Real.sqrt s)⁻¹) * (|g ⟨0, hk⟩| * eucNorm g) +
              ((Real.sqrt s)⁻¹) ^ 2 * (eucNorm g) ^ 2 := by ring
          rw [this, h1, h2, h3, sq_abs, eucNorm_sq]; ring
        rw [h4] at hsq
        have hinv_eq : (1 / (2 * s)) = s⁻¹ / 2 := by field_simp [hs.ne']; ring
        rw [hinv_eq]; linarith
      rw [integral_add ((integrable_coord_sq_stdGauss ⟨0, hk⟩).const_mul _)
        ((integrable_eucNormSq_stdGauss k).const_mul _),
        integral_mul_left, integral_mul_left, integral_coord_sq_stdGauss,
        integral_eucNormSq_stdGauss] at hmono
      have hrhs : s / 2 * 1 + 1 / (2 * s) * (k : ℝ) = s := by
        have hsk : (k : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg k)).symm
        rw [hsk]; field_simp [hs.ne']; ring
      rw [hrhs] at hmono
      have hnn : 0 ≤ ∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k :=
        integral_nonneg fun g => mul_nonneg (abs_nonneg _) (eucNorm_nonneg _)
      calc (∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k) ^ 2
          ≤ s ^ 2 := pow_le_pow_left₀ hnn hmono 2
        _ = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hnn : 0 ≤ ∫ g : Fin k → ℝ, |g ⟨0, hk⟩| * eucNorm g ∂stdGauss k :=
      integral_nonneg fun g => mul_nonneg (abs_nonneg _) (eucNorm_nonneg _)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  · simp [steinerConst, hk]

lemma steinerConst_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : steinerConst k₁ ≤ steinerConst k₂ := by
  by_cases hk1 : 0 < k₁
  · have hk2 : 0 < k₂ := lt_of_lt_of_le hk1 h
    let proj : (Fin k₂ → ℝ) → (Fin k₁ → ℝ) := fun g i => g ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    have hproj_meas : Measurable proj := measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hmp : MeasurePreserving proj (stdGauss k₂) (stdGauss k₁) := by
      refine ⟨hproj_meas, ?_⟩
      symm
      unfold stdGauss
      refine Measure.pi_eq (μ := fun _ : Fin k₁ => stdGauss1) fun s hs => ?_
      rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
      let s' : Fin k₂ → Set ℝ := fun j =>
        if hj : j.val < k₁ then s ⟨j.val, hj⟩ else Set.univ
      have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
        ext g
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, proj, s']
        constructor
        · intro hg j; split_ifs with hj
          · exact hg ⟨j.val, hj⟩
          · trivial
        · intro hg i
          have := hg ⟨i.val, lt_of_lt_of_le i.isLt h⟩
          simpa [i.isLt] using this
      rw [hpre, Measure.pi_pi]
      have hsplit : (Finset.univ : Finset (Fin k₂)) =
          (Finset.univ.filter fun j : Fin k₂ => j.val < k₁) ∪
          (Finset.univ.filter fun j : Fin k₂ => ¬ j.val < k₁) :=
        (Finset.filter_union_filter_neg_eq _ _).symm
      rw [hsplit, Finset.prod_union (Finset.disjoint_filter_filter_neg _ _ _)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin k₂ => ¬ j.val < k₁), stdGauss1 (s' j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hnot := (Finset.mem_filter.mp hj).2
        simp [s', hnot]
      rw [h1, mul_one]
      symm
      refine Finset.prod_nbij (fun i : Fin k₁ => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin k₂)) ?_ ?_ ?_ ?_
      · intro i _; simp [i.isLt]
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro j hj
        have hjlt := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _; simp [s', i.isLt]
    simp only [steinerConst, hk1, hk2, dite_true]
    have hf : AEStronglyMeasurable (fun y : Fin k₁ → ℝ => |y ⟨0, hk1⟩| * eucNorm y) (stdGauss k₁) :=
      ((continuous_abs.comp (continuous_apply ⟨0, hk1⟩)).mul continuous_eucNorm).aestronglyMeasurable
    rw [← mp_integral_comp hmp hf]
    refine integral_mono ?_ ?_ fun g => ?_
    · exact mp_integrable_comp hmp (by simpa [mul_comm] using integrable_eucNorm_mul_coord_stdGauss ⟨0, hk1⟩)
    · simpa [mul_comm] using integrable_eucNorm_mul_coord_stdGauss ⟨0, hk2⟩
    · dsimp [proj]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.sqrt_le_sqrt
      unfold eucNormSq
      calc ∑ i : Fin k₁, (g ⟨i.val, lt_of_lt_of_le i.isLt h⟩) ^ 2
          = ∑ j ∈ Finset.univ.filter (fun j : Fin k₂ => j.val < k₁), (g j) ^ 2 := by
            refine Finset.sum_nbij (fun i : Fin k₁ => (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin k₂))
              ?_ ?_ ?_ ?_
            · intro i _; simp [i.isLt]
            · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
            · intro j hj
              exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
        _ ≤ ∑ j : Fin k₂, (g j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  · simp only [steinerConst, hk1, dite_false]
    exact steinerConst_nonneg k₂

/-- Translation equivariance of `steinerPoint`. -/
lemma steinerPoint_translate {k : ℕ} (K : CompactConvex k) (a : Fin k → ℝ) :
    steinerPoint (translateCC K a) = steinerPoint K + a := by
  have hint_prod_ij : ∀ i j : Fin k, Integrable (fun g : Fin k → ℝ => g j * g i) (stdGauss k) := by
    intro i j
    refine ((integrable_coord_sq_stdGauss j).add (integrable_coord_sq_stdGauss i)).mono'
      ((continuous_apply j).mul (continuous_apply i)).aestronglyMeasurable ?_
    filter_upwards with g
    change |g j * g i| ≤ (g j) ^ 2 + (g i) ^ 2
    rw [abs_mul]
    nlinarith [sq_nonneg (|g j| - |g i|), sq_abs (g j), sq_abs (g i)]
  funext i
  simp only [steinerPoint, Pi.add_apply, supp_translateCC, add_mul]
  have hint_dot : Integrable (fun g : Fin k → ℝ => dot a g * g i) (stdGauss k) := by
    have : (fun g : Fin k → ℝ => dot a g * g i) =
        fun g => ∑ j : Fin k, a j * (g j * g i) := by
      ext g; unfold dot; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    exact integrable_finset_sum Finset.univ fun j _ => (hint_prod_ij i j).const_mul (a j)
  rw [integral_add (integrable_supp_mul_coord K i) hint_dot]
  congr 1
  have hsum : (fun g : Fin k → ℝ => dot a g * g i) =
      fun g => ∑ j : Fin k, a j * (g j * g i) := by
    ext g; unfold dot; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, integral_finset_sum Finset.univ fun j _ => (hint_prod_ij i j).const_mul (a j)]
  rw [Finset.sum_eq_single i]
  · rw [integral_mul_left]
    have : (fun g : Fin k → ℝ => g i * g i) = fun g => (g i) ^ 2 := by ext g; ring
    rw [this, integral_coord_sq_stdGauss, mul_one]
  · intro j _ hji
    rw [integral_mul_left, integral_coord_mul_ne_stdGauss hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `steinerPoint` is `steinerConst k`-Lipschitz under Euclidean Hausdorff distance. -/
theorem steinerPoint_lipschitz {k : ℕ} {K L : CompactConvex k} {δ : ℝ} (hδ : 0 ≤ δ)
    (hH : EucHausdorffLe K L δ) :
    eucNorm (steinerPoint K - steinerPoint L) ≤ steinerConst k * δ := by
  by_cases hk : 0 < k
  · apply eucNorm_eq_sup_dot _ (mul_nonneg (steinerConst_nonneg k) hδ)
    intro v hv
    obtain ⟨Q, hQorth, hQv⟩ := exists_orth_map_stdBasis_zero hk hv
    have hdot_Q : ∀ x y, dot (Q x) (Q y) = dot x y := by
      intro x y
      have h := hQorth (x + y)
      rw [map_add, eucNormSq_add, eucNormSq_add, hQorth x, hQorth y] at h
      linarith
    have hmp := measurePreserving_orth_stdGauss Q hQorth
    rw [dot_sub_left, dot_steinerPoint, dot_steinerPoint]
    have hintK : Integrable (fun g : Fin k → ℝ => supp K g * dot g v) (stdGauss k) := by
      have : (fun g : Fin k → ℝ => supp K g * dot g v) =
          fun g => ∑ i : Fin k, v i * (supp K g * g i) := by
        ext g; unfold dot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact integrable_finset_sum Finset.univ fun i _ =>
        (integrable_supp_mul_coord K i).const_mul (v i)
    have hintL : Integrable (fun g : Fin k → ℝ => supp L g * dot g v) (stdGauss k) := by
      have : (fun g : Fin k → ℝ => supp L g * dot g v) =
          fun g => ∑ i : Fin k, v i * (supp L g * g i) := by
        ext g; unfold dot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      exact integrable_finset_sum Finset.univ fun i _ =>
        (integrable_supp_mul_coord L i).const_mul (v i)
    rw [← integral_sub hintK hintL]
    have hint_rhs : Integrable (fun g : Fin k → ℝ => |dot g v| * eucNorm g) (stdGauss k) := by
      have hQsymm : ∀ x, eucNormSq (Q.symm x) = eucNormSq x := fun x => by
        have h := hQorth (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
      have hmp_symm := measurePreserving_orth_stdGauss Q.symm hQsymm
      have hcomp : (fun g : Fin k → ℝ => |dot g v| * eucNorm g) =
          fun g => (fun y : Fin k → ℝ => |y ⟨0, hk⟩| * eucNorm y) (Q.symm g) := by
        ext g
        have h1 : dot g v = Q.symm g ⟨0, hk⟩ := by
          rw [← hQv, ← dot_stdBasis_right (Q.symm g)]
          conv_lhs => rw [← Q.apply_symm_apply g]
          exact hdot_Q (Q.symm g) (stdBasis ⟨0, hk⟩)
        rw [h1]
        dsimp only
        unfold eucNorm
        rw [hQsymm]
      rw [hcomp]
      exact mp_integrable_comp hmp_symm
        (by simpa [mul_comm] using integrable_eucNorm_mul_coord_stdGauss ⟨0, hk⟩)
    have hbound : ∫ g : Fin k → ℝ, (supp K g * dot g v - supp L g * dot g v) ∂stdGauss k ≤
        ∫ g : Fin k → ℝ, (δ * (|dot g v| * eucNorm g)) ∂stdGauss k := by
      refine integral_mono (hintK.sub hintL) (hint_rhs.const_mul δ) fun g => ?_
      calc supp K g * dot g v - supp L g * dot g v
          = (supp K g - supp L g) * dot g v := by ring
        _ ≤ |(supp K g - supp L g) * dot g v| := le_abs_self _
        _ = |supp K g - supp L g| * |dot g v| := abs_mul _ _
        _ ≤ (δ * eucNorm g) * |dot g v| :=
            mul_le_mul_of_nonneg_right (supp_diff_le hH g) (abs_nonneg _)
        _ = δ * (|dot g v| * eucNorm g) := by ring
    refine le_trans hbound ?_
    rw [integral_mul_left]
    have heq_int : ∫ g : Fin k → ℝ, |dot g v| * eucNorm g ∂stdGauss k = steinerConst k := by
      have hf : AEStronglyMeasurable (fun g : Fin k → ℝ => |dot g v| * eucNorm g) (stdGauss k) :=
        ((continuous_abs.comp (continuous_dot_left v)).mul continuous_eucNorm).aestronglyMeasurable
      rw [← mp_integral_comp hmp hf]
      simp only [steinerConst, hk, dite_true]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      dsimp only
      rw [← hQv, hdot_Q, dot_stdBasis_right, eucNorm, hQorth, ← eucNorm]
    rw [heq_int, mul_comm]
  · have hk0 : k = 0 := by omega
    subst hk0
    have h0 : steinerPoint K - steinerPoint L = 0 := by funext i; exact Fin.elim0 i
    rw [h0, eucNorm_zero, steinerConst, dif_neg hk, zero_mul]

/-- Intrinsicness of `steinerPoint` on coordinate-subspace lifts:
`st(liftCC B K_E z) = liftVec B (st K_E) z`. -/
theorem steinerPoint_liftCC {d : ℕ} (B : Finset (Fin d)) (K_E : CompactConvex B.card)
    (z : Fin d → ℝ) :
    steinerPoint (liftCC B K_E z) = liftVec B (steinerPoint K_E) z := by
  have hint_prod_ij : ∀ i j : Fin d, Integrable (fun g : Fin d → ℝ => g j * g i) (stdGauss d) := by
    intro i j
    refine ((integrable_coord_sq_stdGauss j).add (integrable_coord_sq_stdGauss i)).mono'
      ((continuous_apply j).mul (continuous_apply i)).aestronglyMeasurable ?_
    filter_upwards with g
    change |g j * g i| ≤ (g j) ^ 2 + (g i) ^ 2
    rw [abs_mul]
    nlinarith [sq_nonneg (|g j| - |g i|), sq_abs (g j), sq_abs (g i)]
  have hsupp : ∀ g : Fin d → ℝ,
      supp (liftCC B K_E z) g = supp K_E (projVec B g) + ∑ j ∈ Bᶜ, z j * g j := by
    intro g
    have hdot_lift : ∀ y : Fin B.card → ℝ,
        dot (liftVec B y z) g = dot y (projVec B g) + ∑ j ∈ Bᶜ, z j * g j := by
      intro y
      unfold dot
      rw [← Finset.union_compl B, Finset.sum_union disjoint_compl_right]
      congr 1
      · symm
        refine Finset.sum_nbij (fun j => B.orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.orderEmbOfFin_mem B rfl j
        · intro a _ b _ h; exact (B.orderEmbOfFin rfl).injective h
        · intro i hi
          have : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
          obtain ⟨j, rfl⟩ := this
          exact ⟨j, Finset.mem_univ j, rfl⟩
        · intro j _
          have h1 := congrFun (projVec_liftVec B y z) j
          simp only [projVec] at h1 ⊢
          rw [h1]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [liftVec_apply_not_mem B y z (Finset.mem_compl.mp hj)]
    apply le_antisymm
    · obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ := exists_mem_supp (liftCC B K_E z) g
      rw [← hmax, hdot_lift y]
      exact add_le_add_right (dot_le_supp K_E (projVec B g) hy) _
    · obtain ⟨y, hy, hmax⟩ := exists_mem_supp K_E (projVec B g)
      have hle := dot_le_supp (liftCC B K_E z) g ⟨y, hy, rfl⟩
      rw [hdot_lift y, hmax] at hle
      exact hle
  let sumEquiv : Fin B.card ⊕ Fin Bᶜ.card ≃ Fin d :=
    { toFun := Sum.elim (fun j => B.orderEmbOfFin rfl j) (fun j => Bᶜ.orderEmbOfFin rfl j)
      invFun := fun i =>
        if hi : i ∈ B then Sum.inl ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        else Sum.inr ((Bᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)
      left_inv := fun s => by
        cases s with
        | inl j =>
          have hmem : B.orderEmbOfFin rfl j ∈ B := Finset.orderEmbOfFin_mem B rfl j
          simp only [Sum.elim_inl, dif_pos hmem, Sum.inl.injEq]
          apply (B.orderIsoOfFin rfl).injective
          rw [OrderIso.apply_symm_apply]; rfl
        | inr j =>
          have hmem : Bᶜ.orderEmbOfFin rfl j ∈ Bᶜ := Finset.orderEmbOfFin_mem Bᶜ rfl j
          have hnot : Bᶜ.orderEmbOfFin rfl j ∉ B := Finset.mem_compl.mp hmem
          simp only [Sum.elim_inr, dif_neg hnot, Sum.inr.injEq]
          apply (Bᶜ.orderIsoOfFin rfl).injective
          rw [OrderIso.apply_symm_apply]; rfl
      right_inv := fun i => by
        by_cases hi : i ∈ B
        · simp only [dif_pos hi, Sum.elim_inl]
          change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val = i; simp
        · simp only [dif_neg hi, Sum.elim_inr]
          change ((Bᶜ.orderIsoOfFin rfl) ((Bᶜ.orderIsoOfFin rfl).symm ⟨i, Finset.mem_compl.mpr hi⟩)).val = i; simp }
  have hmp1 := measurePreserving_piCongrLeft (fun _ : Fin d => stdGauss1) sumEquiv
  have hmp2 := measurePreserving_sumPiEquivProdPi (μ := fun _ : Fin B.card ⊕ Fin Bᶜ.card => stdGauss1)
  have hmp_split : MeasurePreserving
      (fun g : Fin d → ℝ => (projVec B g, projVec Bᶜ g))
      (stdGauss d) ((stdGauss B.card).prod (stdGauss Bᶜ.card)) := by
    have hcomp := hmp2.comp hmp1.symm
    have hfun : ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin B.card ⊕ Fin Bᶜ.card => ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) sumEquiv).symm) =
        fun g : Fin d → ℝ => (projVec B g, projVec Bᶜ g) := by
      ext g j <;> rfl
    rwa [hfun] at hcomp
  funext i
  unfold steinerPoint
  simp_rw [hsupp]
  have hint1 : Integrable (fun g : Fin d → ℝ => supp K_E (projVec B g) * g i) (stdGauss d) := by
    obtain ⟨y₀, hy₀, hmax⟩ := K_E.isCompact.exists_isMaxOn K_E.nonempty continuous_eucNorm.continuousOn
    set R : ℝ := eucNorm y₀
    have hR : ∀ y ∈ K_E.carrier, eucNorm y ≤ R := fun y hy => hmax hy
    refine ((integrable_eucNorm_mul_coord_stdGauss i).const_mul R).mono'
      (((continuous_supp K_E).comp (continuous_projVec B)).mul (continuous_apply i)).aestronglyMeasurable ?_
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_mul]
    have hs := supp_sub_le_of_bound K_E hR (projVec B g) 0
    simp only [supp_zero, sub_zero] at hs
    calc |supp K_E (projVec B g)| * |g i|
        ≤ (R * eucNorm (projVec B g)) * |g i| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ (R * eucNorm g) * |g i| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (eucNorm_projVec_le B g) (eucNorm_nonneg y₀)) (abs_nonneg _)
      _ = R * (eucNorm g * |g i|) := by ring
  have hint2 : Integrable (fun g : Fin d → ℝ => (∑ j ∈ Bᶜ, z j * g j) * g i) (stdGauss d) := by
    have hsum : (fun g : Fin d → ℝ => (∑ j ∈ Bᶜ, z j * g j) * g i) =
        fun g => ∑ j ∈ Bᶜ, z j * (g j * g i) := by
      ext g; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    exact integrable_finset_sum Bᶜ fun j _ => (hint_prod_ij i j).const_mul (z j)
  simp_rw [add_mul]
  rw [integral_add hint1 hint2]
  have hterm2 : ∫ g : Fin d → ℝ, (∑ j ∈ Bᶜ, z j * g j) * g i ∂stdGauss d =
      if i ∈ B then 0 else z i := by
    have hsum : (fun g : Fin d → ℝ => (∑ j ∈ Bᶜ, z j * g j) * g i) =
        fun g => ∑ j ∈ Bᶜ, z j * (g j * g i) := by
      ext g; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, integral_finset_sum Bᶜ fun j _ => (hint_prod_ij i j).const_mul (z j)]
    by_cases hi : i ∈ B
    · rw [if_pos hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      rw [integral_mul_left, integral_coord_mul_ne_stdGauss hji, mul_zero]
    · rw [if_neg hi]
      have hic : i ∈ Bᶜ := Finset.mem_compl.mpr hi
      rw [Finset.sum_eq_single i]
      · rw [integral_mul_left]
        have : (fun g : Fin d → ℝ => g i * g i) = fun g => (g i) ^ 2 := by ext g; ring
        rw [this, integral_coord_sq_stdGauss, mul_one]
      · intro j _ hji
        rw [integral_mul_left, integral_coord_mul_ne_stdGauss hji, mul_zero]
      · intro hni; exact absurd hic hni
  rw [hterm2]
  unfold liftVec
  by_cases hi : i ∈ B
  · rw [dif_pos hi, if_pos hi, add_zero]
    set j : Fin B.card := (B.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hj_eq : B.orderEmbOfFin rfl j = i := by
      change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val = i; simp
    have hcomp : (fun g : Fin d → ℝ => supp K_E (projVec B g) * g i) =
        fun g => (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) =>
          (supp K_E p.1 * p.1 j) * (1 : ℝ)) (projVec B g, projVec Bᶜ g) := by
      ext g; simp only [mul_one, projVec, hj_eq]
    have hf_cont : Continuous
        (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) => (supp K_E p.1 * p.1 j) * (1 : ℝ)) :=
      (((continuous_supp K_E).comp continuous_fst).mul ((continuous_apply j).comp continuous_fst)).mul
        continuous_const
    have hf : AEStronglyMeasurable
        (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) => (supp K_E p.1 * p.1 j) * (1 : ℝ))
        ((stdGauss B.card).prod (stdGauss Bᶜ.card)) := hf_cont.aestronglyMeasurable
    rw [hcomp, mp_integral_comp hmp_split hf,
      integral_prod_mul (f := fun x : Fin B.card → ℝ => supp K_E x * x j)
        (g := fun _ : Fin Bᶜ.card → ℝ => (1 : ℝ)), integral_const]
    simp
  · rw [dif_neg hi, if_neg hi]
    have hic : i ∈ Bᶜ := Finset.mem_compl.mpr hi
    set j : Fin Bᶜ.card := (Bᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩
    have hj_eq : Bᶜ.orderEmbOfFin rfl j = i := by
      change ((Bᶜ.orderIsoOfFin rfl) ((Bᶜ.orderIsoOfFin rfl).symm ⟨i, hic⟩)).val = i; simp
    have hcomp : (fun g : Fin d → ℝ => supp K_E (projVec B g) * g i) =
        fun g => (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) =>
          supp K_E p.1 * p.2 j) (projVec B g, projVec Bᶜ g) := by
      ext g; simp only [projVec, hj_eq]
    have hf_cont : Continuous
        (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) => supp K_E p.1 * p.2 j) :=
      ((continuous_supp K_E).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
    have hf : AEStronglyMeasurable
        (fun p : (Fin B.card → ℝ) × (Fin Bᶜ.card → ℝ) => supp K_E p.1 * p.2 j)
        ((stdGauss B.card).prod (stdGauss Bᶜ.card)) := hf_cont.aestronglyMeasurable
    rw [hcomp, mp_integral_comp hmp_split hf,
      integral_prod_mul (f := fun x : Fin B.card → ℝ => supp K_E x)
        (g := fun y : Fin Bᶜ.card → ℝ => y j),
      integral_coord_stdGauss, mul_zero, zero_add]

/-- **Lemma H.1 (fixed-frame projection discrepancy):**
For any compact convex `J ⊂ ℝ^d`, coordinate subset `E`, complementary center `z`,
and circumradius bound `R_F ≥ 0` (`∀ x ∈ J, ‖P_{Eᶜ}(x - z)‖_2 ≤ R_F`),
`‖P_E st(J) - st(π_E J)‖_2 ≤ c_d * R_F`. -/
theorem steinerPoint_proj_discrepancy {d : ℕ} (J : CompactConvex d) (E : Finset (Fin d))
    (z : Fin d → ℝ) {R_F : ℝ} (hRF : 0 ≤ R_F)
    (hcirc : ∀ x ∈ J.carrier, eucNorm (projVec Eᶜ (x - z)) ≤ R_F) :
    eucNorm (projVec E (steinerPoint J) - steinerPoint (projCC E J)) ≤
      steinerConst d * R_F := by
  let J₀ : CompactConvex d := liftCC E (projCC E J) z
  have hH : EucHausdorffLe J J₀ R_F := by
    have hdist : ∀ x ∈ J.carrier, eucNorm (x - liftVec E (projVec E x) z) ≤ R_F := by
      intro x hx
      unfold eucNorm
      rw [eucNormSq_split_proj E]
      have hE0 : projVec E (x - liftVec E (projVec E x) z) = 0 := by
        funext j
        simp only [projVec, Pi.sub_apply, Pi.zero_apply]
        have := congrFun (projVec_liftVec E (projVec E x) z) j
        simp only [projVec] at this
        linarith
      have hEc : projVec Eᶜ (x - liftVec E (projVec E x) z) = projVec Eᶜ (x - z) := by
        funext j
        have hmem : Eᶜ.orderEmbOfFin rfl j ∈ Eᶜ := Finset.orderEmbOfFin_mem Eᶜ rfl j
        simp only [projVec, Pi.sub_apply]
        rw [liftVec_apply_not_mem E _ z (Finset.mem_compl.mp hmem)]
      rw [hE0, eucNormSq_zero, zero_add, hEc]
      exact hcirc x hx
    exact ⟨fun x hx => ⟨liftVec E (projVec E x) z, ⟨projVec E x, ⟨x, hx, rfl⟩, rfl⟩, hdist x hx⟩,
      fun _ ⟨_, ⟨x, hx, rfl⟩, hy⟩ => ⟨x, hx, hy ▸ hdist x hx⟩⟩
  have hlip := steinerPoint_lipschitz hRF hH
  have hintr : projVec E (steinerPoint J₀) = steinerPoint (projCC E J) := by
    dsimp [J₀]; rw [steinerPoint_liftCC, projVec_liftVec]
  rw [← hintr]
  have hsub : projVec E (steinerPoint J) - projVec E (steinerPoint J₀) =
      projVec E (steinerPoint J - steinerPoint J₀) := rfl
  rw [hsub]
  exact le_trans (eucNorm_projVec_le E _) hlip

end SteinerPoint

section GaussianIBPAndDepth

/-- Right directional derivative of a 1D function `φ : ℝ → ℝ`. -/
noncomputable def rightDeriv (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun h : ℝ => (φ (t + h) - φ t) / h) '' Set.Ioi 0)

private lemma slope_mono_pos {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ) (t : ℝ)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    (φ (t + h₁) - φ t) / h₁ ≤ (φ (t + h₂) - φ t) / h₂ := by
  have h := hconv.secant_mono (Set.mem_univ t) (Set.mem_univ (t + h₁)) (Set.mem_univ (t + h₂))
    (by linarith) (by linarith) (by linarith)
  simpa [add_sub_cancel_left] using h

private lemma rightDeriv_le_slope {φ : ℝ → ℝ}
    {D : ℝ} (hLip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    rightDeriv φ t ≤ (φ (t + h) - φ t) / h := by
  apply csInf_le
  · refine ⟨-D, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hspos : 0 < s := hs
    have hL := (abs_le.mp (hLip (t + s) t)).1
    rw [add_sub_cancel_left, abs_of_pos hspos] at hL
    exact (le_div_iff₀ hspos).mpr (by linarith)
  · exact ⟨h, hh, rfl⟩

private lemma neg_le_rightDeriv_le
    {φ : ℝ → ℝ} {D : ℝ} (_hD : 0 ≤ D) (hLip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (t : ℝ) :
    |rightDeriv φ t| ≤ D := by
  rw [abs_le]
  constructor
  · have hne : ((fun h : ℝ => (φ (t + h) - φ t) / h) '' Set.Ioi 0).Nonempty :=
      ⟨(φ (t + 1) - φ t) / 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
    apply le_csInf hne
    rintro _ ⟨s, hs, rfl⟩
    have hspos : 0 < s := hs
    have hL := (abs_le.mp (hLip (t + s) t)).1
    rw [add_sub_cancel_left, abs_of_pos hspos] at hL
    exact (le_div_iff₀ hspos).mpr (by linarith)
  · refine le_trans (rightDeriv_le_slope hLip t zero_lt_one) ?_
    have hL := (abs_le.mp (hLip (t + 1) t)).2
    rw [add_sub_cancel_left, abs_of_pos zero_lt_one, mul_one] at hL
    linarith

private lemma tendsto_slope_rightDeriv {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {D : ℝ} (hLip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) (t : ℝ) :
    Tendsto (fun n : ℕ => (φ (t + ((n : ℝ) + 1)⁻¹) - φ t) / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (rightDeriv φ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne : ((fun h : ℝ => (φ (t + h) - φ t) / h) '' Set.Ioi 0).Nonempty :=
    ⟨(φ (t + 1) - φ t) / 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
  have hh₀_pos : 0 < h₀ := hh₀
  obtain ⟨N, hN⟩ := exists_nat_gt h₀⁻¹
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
    (rightDeriv_le_slope hLip t (inv_pos.mpr (by positivity))))]
  have hle : ((n : ℝ) + 1)⁻¹ ≤ h₀ := by
    have hlt_inv : h₀⁻¹ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have := (inv_lt_iff_one_lt_mul₀ hh₀_pos).mp hlt_inv
    linarith
  have hmono := slope_mono_pos hconv t (inv_pos.mpr (by positivity)) hle
  dsimp only at hlt
  change (φ (t + h₀) - φ t) / h₀ < rightDeriv φ t + ε at hlt
  linarith

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (by positivity))]
  have h1 : ε⁻¹ < (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [inv_lt_comm₀ (by positivity) hε]
  exact h1

/-- **1D Gaussian integration by parts for convex Lipschitz functions:**
`∫ φ(t) * t dγ_1(t) = ∫ φ'_+(t) dγ_1(t)`. -/
theorem gaussian1_ibp_convex {φ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {D : ℝ} (hD : 0 ≤ D) (hLip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    ∫ t : ℝ, φ t * t ∂stdGauss1 = ∫ t : ℝ, rightDeriv φ t ∂stdGauss1 := by
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (D + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |φ y - φ x| ≤ D * |y - x| := hLip y x
      _ < (D + 1) * (ε / (D + 1)) := by nlinarith [abs_nonneg (y - x)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hφ_bd : ∀ t, |φ t| ≤ |φ 0| + D * |t| := by
    intro t
    have h := hLip t 0
    rw [sub_zero] at h
    calc |φ t| = |(φ t - φ 0) + φ 0| := by ring_nf
      _ ≤ |φ t - φ 0| + |φ 0| := abs_add_le _ _
      _ ≤ D * |t| + |φ 0| := add_le_add_right h _
      _ = |φ 0| + D * |t| := add_comm _ _
  let hseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hhpos : ∀ n, 0 < hseq n := fun n => inv_pos.mpr (by positivity)
  have hhle1 : ∀ n, hseq n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let F : ℕ → ℝ → ℝ := fun n t =>
    ((φ (t + hseq n) - φ t) / hseq n) * gaussianPDFReal 0 1 t
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    ((((hφ_cont.comp (continuous_id.add continuous_const)).sub hφ_cont).div_const _).mul
      continuous_gaussianPDFReal_std).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ t ∂volume, ‖F n t‖ ≤ D * gaussianPDFReal 0 1 t := by
    intro n; filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
    apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg 0 1 t)
    rw [abs_div, abs_of_pos (hhpos n)]
    have hL := hLip (t + hseq n) t
    rw [add_sub_cancel_left, abs_of_pos (hhpos n)] at hL
    exact (div_le_iff₀ (hhpos n)).mpr hL
  have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun n => F n t) atTop
      (𝓝 (rightDeriv φ t * gaussianPDFReal 0 1 t)) := by
    filter_upwards with t
    exact (tendsto_slope_rightDeriv hconv hLip t).mul_const _
  have hLHS_lim : Tendsto (fun n => ∫ t, F n t) atTop
      (𝓝 (∫ t, rightDeriv φ t * gaussianPDFReal 0 1 t)) :=
    tendsto_integral_of_dominated_convergence (fun t => D * gaussianPDFReal 0 1 t)
      hF_meas ((integrable_gaussianPDFReal 0 1).const_mul D) hF_bound hF_lim
  let G : ℕ → ℝ → ℝ := fun n t =>
    φ t * ((gaussianPDFReal 0 1 (t - hseq n) - gaussianPDFReal 0 1 t) / hseq n)
  have hFG_eq : ∀ n, ∫ t, F n t = ∫ t, G n t := by
    intro n
    have hint_shift : Integrable (fun t => φ (t + hseq n) * gaussianPDFReal 0 1 t) volume := by
      have hb1 : Integrable (fun t => (|φ 0| + D * (|t| + 1)) * gaussianPDFReal 0 1 t) volume := by
        have h1 := (integrable_gaussianPDFReal 0 1).const_mul (|φ 0| + D)
        have h2 : Integrable (fun t => D * (gaussianPDFReal 0 1 t * |t|)) volume :=
          (integrable_stdGauss1_iff.mp integrable_abs_stdGauss1).const_mul D
        refine (h1.add h2).congr (ae_of_all _ fun t => by simp only [Pi.add_apply]; ring)
      refine hb1.mono'
        ((hφ_cont.comp (continuous_id.add continuous_const)).mul continuous_gaussianPDFReal_std).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg 0 1 t)
      have habs : |t + hseq n| ≤ |t| + 1 := by
        calc |t + hseq n| ≤ |t| + |hseq n| := abs_add_le _ _
          _ = |t| + hseq n := by rw [abs_of_pos (hhpos n)]
          _ ≤ |t| + 1 := by linarith [hhle1 n]
      calc |φ (t + hseq n)| ≤ |φ 0| + D * |t + hseq n| := hφ_bd _
        _ ≤ |φ 0| + D * (|t| + 1) := by nlinarith
    have hint_base : Integrable (fun t => φ t * gaussianPDFReal 0 1 t) volume := by
      have hb1 : Integrable (fun t => (|φ 0| + D * |t|) * gaussianPDFReal 0 1 t) volume := by
        have h1 := (integrable_gaussianPDFReal 0 1).const_mul (|φ 0|)
        have h2 : Integrable (fun t => D * (gaussianPDFReal 0 1 t * |t|)) volume :=
          (integrable_stdGauss1_iff.mp integrable_abs_stdGauss1).const_mul D
        refine (h1.add h2).congr (ae_of_all _ fun t => by simp only [Pi.add_apply]; ring)
      refine hb1.mono' (hφ_cont.mul continuous_gaussianPDFReal_std).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
      exact mul_le_mul_of_nonneg_right (hφ_bd t) (gaussianPDFReal_nonneg 0 1 t)
    have hshift_eq : ∫ t, φ (t + hseq n) * gaussianPDFReal 0 1 t =
        ∫ t, φ t * gaussianPDFReal 0 1 (t - hseq n) := by
      have htr := integral_sub_right_eq_self (μ := volume)
        (fun t => φ (t + hseq n) * gaussianPDFReal 0 1 t) (hseq n)
      simpa [sub_add_cancel] using htr.symm
    have hF_split : ∫ t, F n t =
        (hseq n)⁻¹ * ((∫ t, φ (t + hseq n) * gaussianPDFReal 0 1 t) -
          ∫ t, φ t * gaussianPDFReal 0 1 t) := by
      rw [← integral_sub hint_shift hint_base, ← integral_mul_left]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [F]; ring
    have hint_shift2 : Integrable (fun t => φ t * gaussianPDFReal 0 1 (t - hseq n)) volume := by
      have := hint_shift.comp_sub_right (hseq n)
      simpa [sub_add_cancel] using this
    have hG_split : ∫ t, G n t =
        (hseq n)⁻¹ * ((∫ t, φ t * gaussianPDFReal 0 1 (t - hseq n)) -
          ∫ t, φ t * gaussianPDFReal 0 1 t) := by
      rw [← integral_sub hint_shift2 hint_base, ← integral_mul_left]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [G]; ring
    rw [hF_split, hG_split, hshift_eq]
  have hpdf_deriv : ∀ t, HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (-(1 / 2 : ℝ) * (2 * t)))) t := by
      have hpoly : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) (-(1 / 2 : ℝ) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))
      exact hpoly.exp.const_mul _
    have heq : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        gaussianPDFReal 0 1 := funext fun x => (gaussianPDFReal_std x).symm
    rw [heq] at h1
    convert h1 using 1
    rw [gaussianPDFReal_std]; ring
  let bnd : ℝ → ℝ := fun t =>
    (|φ 0| + D * |t|) * ((|t| + 1) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2 : ℝ) *
      Real.exp (-(1 / 4 : ℝ) * t ^ 2)))
  have hbnd_int : Integrable bnd volume := by
    have h0 := integrable_abs_pow_exp_neg_mul_sq (b := 1 / 4) (by norm_num) 0
    have h1 := integrable_abs_pow_exp_neg_mul_sq (b := 1 / 4) (by norm_num) 1
    have h2 := integrable_abs_pow_exp_neg_mul_sq (b := 1 / 4) (by norm_num) 2
    set C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2 : ℝ)
    have hlin : Integrable (fun t : ℝ =>
        (|φ 0| * C) * (|t| ^ 0 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) +
        ((|φ 0| + D) * C) * (|t| ^ 1 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) +
        (D * C) * (|t| ^ 2 * Real.exp (-(1 / 4 : ℝ) * t ^ 2))) volume :=
      ((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
    refine hlin.congr (ae_of_all _ fun t => ?_)
    dsimp only [bnd, C]; simp only [pow_zero, pow_one]; ring
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := fun n =>
    (hφ_cont.mul (((continuous_gaussianPDFReal_std.comp (continuous_id.sub continuous_const)).sub
      continuous_gaussianPDFReal_std).div_const _)).aestronglyMeasurable
  have hG_bound : ∀ n, ∀ᵐ t ∂volume, ‖G n t‖ ≤ bnd t := by
    intro n; filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    have hmvt : ∃ c ∈ Set.Ioo (t - hseq n) t,
        -c * gaussianPDFReal 0 1 c =
          (gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 (t - hseq n)) / (t - (t - hseq n)) :=
      exists_hasDerivAt_eq_slope (gaussianPDFReal 0 1) (fun x => -x * gaussianPDFReal 0 1 x)
        (by linarith [hhpos n])
        (fun x _ => (hpdf_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => hpdf_deriv x)
    obtain ⟨c, hc, hc_eq⟩ := hmvt
    have hdiff_eq : (gaussianPDFReal 0 1 (t - hseq n) - gaussianPDFReal 0 1 t) / hseq n =
        c * gaussianPDFReal 0 1 c := by
      have hden : t - (t - hseq n) = hseq n := by ring
      rw [hden] at hc_eq
      linarith [show (gaussianPDFReal 0 1 (t - hseq n) - gaussianPDFReal 0 1 t) / hseq n =
        -((gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 (t - hseq n)) / hseq n) by ring]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 c)]
    have hc_dist : |c - t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2, hhle1 n]
    have hc_abs : |c| ≤ |t| + 1 := by
      calc |c| = |(c - t) + t| := by ring_nf
        _ ≤ |c - t| + |t| := abs_add_le _ _
        _ ≤ 1 + |t| := add_le_add_right hc_dist _
        _ = |t| + 1 := add_comm _ _
    have hc_sq : t ^ 2 / 2 - 1 ≤ c ^ 2 := by
      have hct : (c - t) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hc_dist
      nlinarith [sq_nonneg (c + (c - t))]
    have hexp_le : gaussianPDFReal 0 1 c ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
      rw [gaussianPDFReal_std, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      exact Real.exp_le_exp.mpr (by linarith)
    refine mul_le_mul (hφ_bd t) (mul_le_mul hc_abs hexp_le (gaussianPDFReal_nonneg 0 1 c) (by positivity))
      (mul_nonneg (abs_nonneg c) (gaussianPDFReal_nonneg 0 1 c)) (by positivity)
  have hG_lim : ∀ᵐ t ∂volume, Tendsto (fun n => G n t) atTop
      (𝓝 (φ t * (t * gaussianPDFReal 0 1 t))) := by
    filter_upwards with t
    have hslope : Tendsto (fun n : ℕ =>
        (gaussianPDFReal 0 1 (t - hseq n) - gaussianPDFReal 0 1 t) / (-hseq n))
        atTop (𝓝 (-t * gaussianPDFReal 0 1 t)) := by
      have hd := (hpdf_deriv t).tendsto_slope_zero_left
      have hh0 : Tendsto (fun n : ℕ => -hseq n) atTop (𝓝[<] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => neg_lt_zero.mpr (hhpos n)⟩
        simpa using tendsto_inv_nat_add_one.neg
      have hcomp := hd.comp hh0
      refine hcomp.congr fun n => ?_
      simp only [Function.comp_apply, slope_def_field, smul_eq_mul]
      rw [← sub_eq_add_neg, div_eq_inv_mul]
    have hneg : Tendsto (fun n : ℕ =>
        (gaussianPDFReal 0 1 (t - hseq n) - gaussianPDFReal 0 1 t) / hseq n)
        atTop (𝓝 (t * gaussianPDFReal 0 1 t)) := by
      have h1 := hslope.neg
      have h2 : -(-t * gaussianPDFReal 0 1 t) = t * gaussianPDFReal 0 1 t := by ring
      rw [h2] at h1
      refine h1.congr fun n => ?_
      rw [div_neg, neg_neg]
    exact hneg.const_mul (φ t)
  have hRHS_lim : Tendsto (fun n => ∫ t, G n t) atTop
      (𝓝 (∫ t, φ t * (t * gaussianPDFReal 0 1 t))) :=
    tendsto_integral_of_dominated_convergence bnd hG_meas hbnd_int hG_bound hG_lim
  have hLHS_lim' : Tendsto (fun n => ∫ t, G n t) atTop
      (𝓝 (∫ t, rightDeriv φ t * gaussianPDFReal 0 1 t)) := by
    simpa only [hFG_eq] using hLHS_lim
  have heq := tendsto_nhds_unique hRHS_lim hLHS_lim'
  rw [integral_stdGauss1_eq, integral_stdGauss1_eq]
  calc ∫ t, gaussianPDFReal 0 1 t * (φ t * t)
      = ∫ t, φ t * (t * gaussianPDFReal 0 1 t) :=
        integral_congr_ae (ae_of_all _ fun t => by dsimp only; ring)
    _ = ∫ t, rightDeriv φ t * gaussianPDFReal 0 1 t := heq
    _ = ∫ t, gaussianPDFReal 0 1 t * rightDeriv φ t :=
        integral_congr_ae (ae_of_all _ fun t => by dsimp only; ring)

/-- Explicit rational depth factor `fDepth k Λ = (1/40) * (1 / (10 * Λ * k))^(k - 1)`
used in Lemma 9.1 and Theorem 9.2. -/
noncomputable def fDepth (k : ℕ) (Λ : ℝ) : ℝ :=
  (1 / 40 : ℝ) * (1 / (10 * Λ * (k : ℝ))) ^ (k - 1)

lemma fDepth_pos {k : ℕ} (hk : 1 ≤ k) {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < fDepth k Λ := by
  unfold fDepth
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΛ_pos : 0 < Λ := by linarith
  positivity

lemma fDepth_le_quarter {k : ℕ} (hk : 1 ≤ k) {Λ : ℝ} (hΛ : 1 ≤ Λ) : fDepth k Λ ≤ 1 / 40 := by
  unfold fDepth
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 1 ≤ 10 * Λ * (k : ℝ) := by nlinarith
  have hbase : 1 / (10 * Λ * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ hden (by linarith)
  have hpow : (1 / (10 * Λ * (k : ℝ))) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hbase
  linarith

lemma fDepth_lt_one {k : ℕ} (hk : 1 ≤ k) {Λ : ℝ} (hΛ : 1 ≤ Λ) : fDepth k Λ < 1 :=
  lt_of_le_of_lt (fDepth_le_quarter hk hΛ) (by norm_num)

lemma fDepth_anti {k : ℕ} (hk : 1 ≤ k) {Λ₁ Λ₂ : ℝ} (hΛ₁ : 1 ≤ Λ₁) (hle : Λ₁ ≤ Λ₂) :
    fDepth k Λ₂ ≤ fDepth k Λ₁ := by
  unfold fDepth
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΛ₁_pos : 0 < Λ₁ := by linarith
  have hΛ₂_pos : 0 < Λ₂ := by linarith
  have hdiv : 1 / (10 * Λ₂ * (k : ℝ)) ≤ 1 / (10 * Λ₁ * (k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv (k - 1)) (by norm_num)

/-- Non-dependent `Fin.cons` for `ℝ`-valued vectors. -/
def consVec {n : ℕ} (t : ℝ) (g' : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) t g'

lemma consVec_convexOn_supp {n : ℕ} (K : CompactConvex (n + 1)) (g' : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ => supp K (consVec s g')) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
  have hlin : consVec (a * s₁ + b * s₂) g' = a • consVec s₁ g' + b • consVec s₂ g' := by
    funext i; refine Fin.cases ?_ ?_ i
    · simp [consVec]
    · intro r; simp only [consVec, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc g' r = (a + b) * g' r := by rw [hab, one_mul]
        _ = a * g' r + b * g' r := by ring
  dsimp only
  simp only [smul_eq_mul]
  rw [hlin]
  exact (supp_convexOn K).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma consVec_lip_supp {n : ℕ} (K : CompactConvex (n + 1)) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R) (g' : Fin n → ℝ) (s₁ s₂ : ℝ) :
    |supp K (consVec s₁ g') - supp K (consVec s₂ g')| ≤ R * |s₁ - s₂| := by
  have h := supp_sub_le_of_bound K hR (consVec s₁ g') (consVec s₂ g')
  have hnorm : eucNorm (consVec s₁ g' - consVec s₂ g') = |s₁ - s₂| := by
    unfold eucNorm eucNormSq consVec
    rw [Fin.sum_univ_succ]
    simp only [Pi.sub_apply, Fin.cons_zero, Fin.cons_succ, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, Real.sqrt_sq_eq_abs]
  rwa [hnorm] at h

/-- Key support-point bound on the right derivative of `t ↦ h_K(t, g')`:
there exists `x₀ ∈ K` attaining `h_K(t, g')` with `rightDeriv ≤ x₀ 0`. -/
private lemma exists_support_point_ge_rightDeriv {n : ℕ} (K : CompactConvex (n + 1))
    (t : ℝ) (g' : Fin n → ℝ) :
    ∃ x₀ ∈ K.carrier,
      dot x₀ (consVec t g') = supp K (consVec t g') ∧
      rightDeriv (fun s => supp K (consVec s g')) t ≤ x₀ 0 := by
  have hseq_mem : ∀ k : ℕ, ∃ x ∈ K.carrier,
      dot x (consVec (t + ((k : ℝ) + 1)⁻¹) g') = supp K (consVec (t + ((k : ℝ) + 1)⁻¹) g') :=
    fun k => exists_mem_supp K _
  choose xs hxs_mem hxs_att using hseq_mem
  obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_lim⟩ := K.isCompact.tendsto_subseq hxs_mem
  refine ⟨x₀, hx₀_mem, ?_, ?_⟩
  · have hvec_lim : Tendsto (fun j : ℕ => consVec (t + ((φ j : ℝ) + 1)⁻¹) g')
        atTop (𝓝 (consVec t g')) := by
      rw [tendsto_pi_nhds]
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [consVec, Fin.cons_zero]
        have h0 : Tendsto (fun j : ℕ => ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_nat_add_one.comp hφ_mono.tendsto_atTop
        simpa using h0.const_add t
      · intro r; simp only [consVec, Fin.cons_succ]; exact tendsto_const_nhds
    have hdot_lim : Tendsto (fun j : ℕ => dot (xs (φ j)) (consVec (t + ((φ j : ℝ) + 1)⁻¹) g'))
        atTop (𝓝 (dot x₀ (consVec t g'))) := by
      unfold dot
      refine tendsto_finset_sum Finset.univ fun i _ => ?_
      exact ((continuous_apply i).tendsto x₀ |>.comp hφ_lim).mul
        ((continuous_apply i).tendsto _ |>.comp hvec_lim)
    have hsupp_lim : Tendsto (fun j : ℕ => supp K (consVec (t + ((φ j : ℝ) + 1)⁻¹) g'))
        atTop (𝓝 (supp K (consVec t g'))) :=
      (continuous_supp K).tendsto _ |>.comp hvec_lim
    have heq : ∀ j, dot (xs (φ j)) (consVec (t + ((φ j : ℝ) + 1)⁻¹) g') =
        supp K (consVec (t + ((φ j : ℝ) + 1)⁻¹) g') := fun j => hxs_att (φ j)
    exact tendsto_nhds_unique hdot_lim (by simpa only [heq] using hsupp_lim)
  · obtain ⟨y₀, hy₀, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
    have hLip := consVec_lip_supp K (fun x hx => hmax hx) g'
    have hle_j : ∀ j : ℕ, rightDeriv (fun s => supp K (consVec s g')) t ≤ xs (φ j) 0 := by
      intro j
      set h : ℝ := ((φ j : ℝ) + 1)⁻¹
      have hh : 0 < h := inv_pos.mpr (by positivity)
      refine le_trans (rightDeriv_le_slope hLip t hh) ?_
      have h1 := hxs_att (φ j)
      have h2 := dot_le_supp K (consVec t g') (hxs_mem (φ j))
      have hdiff : dot (xs (φ j)) (consVec (t + h) g') - dot (xs (φ j)) (consVec t g') =
          h * xs (φ j) 0 := by
        unfold dot consVec
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]; ring
      rw [div_le_iff₀ hh]
      linarith
    have hx0_lim : Tendsto (fun j => xs (φ j) 0) atTop (𝓝 (x₀ 0)) :=
      (continuous_apply (0 : Fin (n + 1))).tendsto x₀ |>.comp hφ_lim
    exact ge_of_tendsto hx0_lim (Eventually.of_forall hle_j)

/-- Core directional depth inequality for `steinerPoint K` in direction `stdBasis 0`. -/
private lemma steinerPoint_depth_e0 {n : ℕ} (K : CompactConvex (n + 1)) :
    0 ≤ supp K (stdBasis 0) - steinerPoint K 0 ∧
    ∀ {r Λ : ℝ}, 0 < r → 1 ≤ Λ →
      closedEucBall 0 r ⊆ K.carrier → EucDiamLe K (2 * Λ * r) →
      2 * fDepth (n + 1) Λ * r ≤ supp K (stdBasis 0) - steinerPoint K 0 := by
  obtain ⟨y₀, hy₀, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
  set R : ℝ := eucNorm y₀
  have hR : 0 ≤ R := eucNorm_nonneg y₀
  have hR_bd : ∀ x ∈ K.carrier, eucNorm x ≤ R := fun x hx => hmax hx
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e (stdGauss (n + 1)) (stdGauss1.prod (stdGauss n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => stdGauss1) 0
  have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = consVec p.1 p.2 := by
    intro ⟨t, g'⟩
    funext i; refine Fin.cases ?_ ?_ i <;> simp [e, consVec]
  have hcons_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => consVec p.1 p.2) :=
    continuous_pi fun i => Fin.cases continuous_fst (fun r => (continuous_apply r).comp continuous_snd) i
  have hcomp_eq : (fun g : Fin (n + 1) → ℝ => supp K g * g 0) =
      fun g => (fun p : ℝ × (Fin n → ℝ) => supp K (consVec p.1 p.2) * p.1) (e g) := by
    ext g
    have hg : consVec (e g).1 (e g).2 = g := by rw [← hsymm (e g), e.symm_apply_apply]
    simp only [hg]; rfl
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => supp K (consVec p.1 p.2) * p.1)
      (stdGauss1.prod (stdGauss n)) := by
    have h1 := integrable_supp_mul_coord K 0
    rw [hcomp_eq] at h1
    have h2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (fun q : ℝ × (Fin n → ℝ) => supp K (consVec q.1 q.2) * q.1) (e (e.symm p)))
        (stdGauss1.prod (stdGauss n)) :=
      mp_integrable_comp hmp.symm h1
    simpa only [e.apply_symm_apply] using h2
  have hst0 : steinerPoint K 0 =
      ∫ g' : Fin n → ℝ, (∫ t : ℝ, rightDeriv (fun s => supp K (consVec s g')) t ∂stdGauss1) ∂stdGauss n := by
    unfold steinerPoint
    have hf : AEStronglyMeasurable
        (fun p : ℝ × (Fin n → ℝ) => supp K (consVec p.1 p.2) * p.1)
        (stdGauss1.prod (stdGauss n)) :=
      (((continuous_supp K).comp hcons_cont).mul continuous_fst).aestronglyMeasurable
    rw [hcomp_eq, mp_integral_comp hmp hf, integral_prod_symm _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun g' => ?_)
    exact gaussian1_ibp_convex (consVec_convexOn_supp K g') hR (consVec_lip_supp K hR_bd g')
  have hrd_le_supp : ∀ g' t, rightDeriv (fun s => supp K (consVec s g')) t ≤ supp K (stdBasis 0) := by
    intro g' t
    obtain ⟨x₀, hx₀, _, hle⟩ := exists_support_point_ge_rightDeriv K t g'
    have hdot := dot_le_supp K (stdBasis 0) hx₀
    rw [dot_stdBasis_right] at hdot
    exact le_trans hle hdot
  have hinner_int : ∀ g', Integrable (fun t => rightDeriv (fun s => supp K (consVec s g')) t) stdGauss1 := by
    intro g'
    have hconv := consVec_convexOn_supp K g'
    have hLip := consVec_lip_supp K hR_bd g'
    have hcons_t : Continuous (fun t : ℝ => consVec t g') :=
      hcons_cont.comp (continuous_id.prod_mk continuous_const)
    have hmeas : AEStronglyMeasurable (fun t => rightDeriv (fun s => supp K (consVec s g')) t) stdGauss1 :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => ((((continuous_supp K).comp (hcons_t.comp (continuous_id.add continuous_const))).sub
          ((continuous_supp K).comp hcons_t)).div_const _).aestronglyMeasurable)
        (ae_of_all _ fun t => tendsto_slope_rightDeriv hconv hLip t)
    exact (integrable_const R).mono' hmeas (ae_of_all _ fun t => neg_le_rightDeriv_le hR hLip t)
  have houter_int : Integrable (fun g' : Fin n → ℝ =>
      ∫ t : ℝ, rightDeriv (fun s => supp K (consVec s g')) t ∂stdGauss1) (stdGauss n) := by
    have hfub := hint_prod.swap.integral_prod_left
    refine hfub.congr (ae_of_all _ fun g' => ?_)
    exact gaussian1_ibp_convex (consVec_convexOn_supp K g') hR (consVec_lip_supp K hR_bd g')
  constructor
  · rw [hst0]
    have hle : ∫ g' : Fin n → ℝ,
        (∫ t : ℝ, rightDeriv (fun s => supp K (consVec s g')) t ∂stdGauss1) ∂stdGauss n ≤
        ∫ _g' : Fin n → ℝ, supp K (stdBasis 0) ∂stdGauss n := by
      refine integral_mono houter_int (integrable_const _) fun g' => ?_
      calc ∫ t : ℝ, rightDeriv (fun s => supp K (consVec s g')) t ∂stdGauss1
          ≤ ∫ _t : ℝ, supp K (stdBasis 0) ∂stdGauss1 :=
            integral_mono (hinner_int g') (integrable_const _) (hrd_le_supp g')
        _ = supp K (stdBasis 0) := by simp
    simp only [integral_const, measure_univ, ENNReal.one_toReal, one_smul] at hle
    linarith
  · intro r Λ hr hΛ hball hdiam
    set D : ℝ := 2 * Λ * r
    have hD_pos : 0 < D := by positivity
    have h0K : (0 : Fin (n + 1) → ℝ) ∈ K.carrier := hball (by simp [closedEucBall, hr.le])
    have hK_norm : ∀ x ∈ K.carrier, eucNorm x ≤ D := by
      intro x hx
      have := hdiam x hx 0 h0K
      simpa using this
    set τ : ℝ := r / (2 * D)
    have hτ_eq : τ = 1 / (4 * Λ) := by dsimp [τ, D]; field_simp [hr.ne', (by linarith : Λ ≠ 0)]; ring
    have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
    have hτ_le : τ ≤ 1 / 4 := by
      rw [hτ_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    set s : ℝ := τ / ((n : ℝ) + 1)
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := by
      dsimp [s]
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc τ / ((n : ℝ) + 1) ≤ τ / 1 := div_le_div_of_nonneg_left hτ_pos.le zero_lt_one h1
        _ ≤ 1 / 4 := by linarith
        _ ≤ 1 := by norm_num
    let A' : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (-s) s)
    have hA'_meas : MeasurableSet A' := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hgood : ∀ g' ∈ A', ∀ t ∈ Set.Iic (-1 : ℝ),
        r ≤ supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t := by
      intro g' hg' t ht
      obtain ⟨x₀, hx₀, hx₀_att, hx₀_rd⟩ := exists_support_point_ge_rightDeriv K t g'
      set g : Fin (n + 1) → ℝ := consVec t g'
      have ht_le : t ≤ -1 := ht
      have hg_pos : 0 < eucNorm g := by
        have hg0 : g 0 = t := rfl
        have hne : g ≠ 0 := by intro h0; rw [h0, Pi.zero_apply] at hg0; linarith
        exact eucNorm_pos_iff.mpr hne
      set ghat : Fin (n + 1) → ℝ := (eucNorm g)⁻¹ • g
      have hgp_sq : eucNormSq g' ≤ τ ^ 2 := by
        unfold eucNormSq
        calc ∑ j : Fin n, (g' j) ^ 2
            ≤ ∑ _j : Fin n, s ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj := hg' j (Set.mem_univ j)
              have habs : |g' j| ≤ s := abs_le.mpr hj
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (n : ℝ) * s ^ 2 := by simp [Finset.sum_const]
          _ ≤ ((n : ℝ) + 1) ^ 2 * s ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg s)
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
          _ = τ ^ 2 := by dsimp [s]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      have hgsq : eucNormSq g = t ^ 2 + eucNormSq g' := by
        unfold eucNormSq g consVec; rw [Fin.sum_univ_succ]; rfl
      have hcap : eucNorm (ghat + stdBasis 0) ≤ τ := by
        have hdot_g : dot ghat (stdBasis 0) = t / eucNorm g := by
          rw [dot_smul_left, dot_stdBasis_right]; simp [g, consVec, div_eq_inv_mul]
        have hghat_sq : eucNormSq ghat = 1 := by
          rw [eucNormSq_smul, ← eucNorm_sq g, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hg_pos.ne')]
        have hnorm_ge : -t ≤ eucNorm g := by
          have : (-t) ^ 2 ≤ eucNormSq g := by rw [hgsq]; linarith [eucNormSq_nonneg g']
          rw [← Real.sqrt_sq (by linarith : 0 ≤ -t)]
          exact Real.sqrt_le_sqrt this
        have hsq_le : eucNormSq (ghat + stdBasis 0) ≤ τ ^ 2 := by
          rw [eucNormSq_add, hghat_sq, eucNormSq_stdBasis, hdot_g]
          have hden_pos : 0 < eucNorm g * (eucNorm g - t) := mul_pos hg_pos (by linarith)
          have hnum : (2 + 2 * (t / eucNorm g)) * (eucNorm g * (eucNorm g - t)) =
              2 * eucNormSq g' := by
            have h1 : (eucNorm g) ^ 2 - t ^ 2 = eucNormSq g' := by rw [eucNorm_sq, hgsq]; ring
            field_simp [hg_pos.ne']
            nlinarith [h1]
          have hdiv_eq : 2 + 2 * (t / eucNorm g) = 2 * eucNormSq g' / (eucNorm g * (eucNorm g - t)) := by
            rw [eq_div_iff hden_pos.ne']; exact hnum
          have hadd : (1 : ℝ) + 2 * (t / eucNorm g) + 1 = 2 + 2 * (t / eucNorm g) := by ring
          rw [hadd, hdiv_eq, div_le_iff₀ hden_pos]
          have h1 : 1 ≤ -t := by linarith
          have h2 : 2 ≤ eucNorm g * (eucNorm g - t) := by
            have hge1 : 1 ≤ eucNorm g := by linarith [hnorm_ge]
            have hge2 : 2 ≤ eucNorm g - t := by linarith [hnorm_ge]
            calc (2 : ℝ) = 1 * 2 := by norm_num
              _ ≤ eucNorm g * (eucNorm g - t) := mul_le_mul hge1 hge2 (by norm_num) hg_pos.le
          calc 2 * eucNormSq g' = eucNormSq g' * 2 := by ring
            _ ≤ τ ^ 2 * (eucNorm g * (eucNorm g - t)) :=
              mul_le_mul hgp_sq h2 (by norm_num) (sq_nonneg τ)
        rw [← Real.sqrt_sq hτ_pos.le]
        exact Real.sqrt_le_sqrt hsq_le
      have hx0_att_hat : dot x₀ ghat = supp K ghat := by
        dsimp [ghat]
        rw [dot_smul_right, supp_smul_nonneg K (inv_nonneg.mpr hg_pos.le), hx₀_att]
      have hsupp_hat : supp K (-stdBasis 0) - D * τ ≤ supp K ghat := by
        have hLip_supp := (abs_le.mp (supp_sub_le_of_bound K hK_norm ghat (-stdBasis 0))).1
        rw [sub_neg_eq_add] at hLip_supp
        nlinarith [hcap]
      have hx0_le : x₀ 0 ≤ 2 * D * τ - supp K (-stdBasis 0) := by
        have hdot_e0 : x₀ 0 = dot x₀ (ghat + stdBasis 0) - dot x₀ ghat := by
          rw [dot_add_right, dot_stdBasis_right]; ring
        have h1 : dot x₀ (ghat + stdBasis 0) ≤ D * τ :=
          le_trans (dot_le_eucNorm_mul x₀ _)
            (mul_le_mul (hK_norm x₀ hx₀) hcap (eucNorm_nonneg _) hD_pos.le)
        rw [hdot_e0, hx0_att_hat]
        linarith
      have hwidth : 2 * r ≤ supp K (stdBasis 0) + supp K (-stdBasis 0) := by
        have h1 := depth_of_closedEucBall_subset K 0 hr.le hball (eucNormSq_stdBasis 0)
        have h2 := depth_of_closedEucBall_subset K 0 hr.le hball
          (by rw [eucNormSq_neg]; exact eucNormSq_stdBasis 0)
        simp only [dot_zero_left, sub_zero] at h1 h2
        linarith
      have h2Dτ : 2 * D * τ = r := by dsimp [τ]; field_simp [hD_pos.ne']
      linarith
    have hdiff_eq : supp K (stdBasis 0) - steinerPoint K 0 =
        ∫ g' : Fin n → ℝ,
          (∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1)
          ∂stdGauss n := by
      rw [hst0]
      have h1 : supp K (stdBasis 0) = ∫ _g' : Fin n → ℝ, supp K (stdBasis 0) ∂stdGauss n := by simp
      conv_lhs => rw [h1]
      rw [← integral_sub (integrable_const (supp K (stdBasis 0))) houter_int]
      refine integral_congr_ae (ae_of_all _ fun g' => ?_)
      dsimp only
      rw [integral_sub (integrable_const (supp K (stdBasis 0))) (hinner_int g')]
      simp
    rw [hdiff_eq]
    have hinner_ge : ∀ g' ∈ A', r * (stdGauss1 (Set.Iic (-1))).toReal ≤
        ∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1 := by
      intro g' hg'
      calc r * (stdGauss1 (Set.Iic (-1))).toReal
          = ∫ _t in Set.Iic (-1 : ℝ), r ∂stdGauss1 := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in Set.Iic (-1 : ℝ),
              (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1 :=
            setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)))
              ((integrable_const _).sub (hinner_int g')).integrableOn measurableSet_Iic
              (fun t ht => hgood g' hg' t ht)
        _ ≤ ∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1 :=
            setIntegral_le_integral ((integrable_const _).sub (hinner_int g'))
              (ae_of_all _ fun t => sub_nonneg.mpr (hrd_le_supp g' t))
    have hsub_int : Integrable (fun g' : Fin n → ℝ =>
        ∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1)
        (stdGauss n) := by
      refine ((integrable_const (supp K (stdBasis 0))).sub houter_int).congr (ae_of_all _ fun g' => ?_)
      simp only [Pi.sub_apply]
      rw [integral_sub (integrable_const (supp K (stdBasis 0))) (hinner_int g')]
      simp
    have houter_ge : r * (stdGauss1 (Set.Iic (-1))).toReal * (stdGauss n A').toReal ≤
        ∫ g' : Fin n → ℝ,
          (∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1)
          ∂stdGauss n := by
      calc r * (stdGauss1 (Set.Iic (-1))).toReal * (stdGauss n A').toReal
          = ∫ _g' in A', r * (stdGauss1 (Set.Iic (-1))).toReal ∂stdGauss n := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ g' in A',
              (∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1)
              ∂stdGauss n :=
            setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)))
              hsub_int.integrableOn hA'_meas hinner_ge
        _ ≤ ∫ g' : Fin n → ℝ,
              (∫ t : ℝ, (supp K (stdBasis 0) - rightDeriv (fun u => supp K (consVec u g')) t) ∂stdGauss1)
              ∂stdGauss n :=
            setIntegral_le_integral hsub_int
              (ae_of_all _ fun g' => integral_nonneg fun t => sub_nonneg.mpr (hrd_le_supp g' t))
    refine le_trans ?_ houter_ge
    have hA'_val : (stdGauss n A').toReal = ((stdGauss1 (Set.Icc (-s) s)).toReal) ^ n := by
      dsimp [A', stdGauss]
      rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hA'_val]
    have h1 := stdGauss1_Iic_neg_one
    have h2 := stdGauss1_Icc_symm hs_pos.le hs_le1
    have h2s : (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) ≤ (2 / 5 : ℝ) * s := by
      have heq : (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) = (2 / 5 : ℝ) * s := by
        dsimp [s]; rw [hτ_eq]
        have hne : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hne]
        have hΛne : Λ ≠ 0 := by linarith
        have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hΛne, hn1ne]; ring
      exact heq.le
    have hpow : (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) ^ n ≤ ((stdGauss1 (Set.Icc (-s) s)).toReal) ^ n :=
      pow_le_pow_left₀ (by positivity) (le_trans h2s h2) n
    have hfd : 2 * fDepth (n + 1) Λ = (1 / 20 : ℝ) * (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) ^ n := by
      unfold fDepth; simp only [Nat.add_sub_cancel]; ring
    rw [hfd]
    calc (1 / 20 : ℝ) * (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) ^ n * r
        = r * (1 / 20 : ℝ) * (1 / (10 * Λ * ((n + 1 : ℕ) : ℝ))) ^ n := by ring
      _ ≤ r * (stdGauss1 (Set.Iic (-1))).toReal * ((stdGauss1 (Set.Icc (-s) s)).toReal) ^ n := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hr.le) hpow
            (by positivity) (mul_nonneg hr.le ENNReal.toReal_nonneg)

/-- Orthogonal image of a compact convex body under an orthogonal equivalence `Q`. -/
noncomputable def orthImageCC {k : ℕ} (Q : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (K : CompactConvex k) : CompactConvex k where
  carrier := Q '' K.carrier
  nonempty := K.nonempty.image Q
  isCompact := K.isCompact.image Q.toLinearMap.continuous_of_finiteDimensional
  convex := K.convex.linear_image Q.toLinearMap

lemma supp_orthImageCC {k : ℕ} (Q : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) (K : CompactConvex k) (u : Fin k → ℝ) :
    supp (orthImageCC Q K) u = supp K (Q.symm u) := by
  have hdot : ∀ x y, dot (Q x) (Q y) = dot x y := by
    intro x y
    have h := hQ (x + y)
    rw [map_add, eucNormSq_add, eucNormSq_add, hQ x, hQ y] at h; linarith
  have hdot' : ∀ x, dot (Q x) u = dot x (Q.symm u) := fun x => by
    conv_lhs => rw [← Q.apply_symm_apply u]
    exact hdot x (Q.symm u)
  apply le_antisymm
  · obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := exists_mem_supp (orthImageCC Q K) u
    rw [← hmax, hdot']; exact dot_le_supp K _ hx
  · obtain ⟨x, hx, hmax⟩ := exists_mem_supp K (Q.symm u)
    have hle := dot_le_supp (orthImageCC Q K) u ⟨x, hx, rfl⟩
    rw [hdot', hmax] at hle; exact hle

lemma dot_steinerPoint_orth {k : ℕ} (Q : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) (K : CompactConvex k) (v : Fin k → ℝ) :
    dot (steinerPoint (orthImageCC Q K)) v = dot (steinerPoint K) (Q.symm v) := by
  have hQsymm : ∀ x, eucNormSq (Q.symm x) = eucNormSq x := fun x => by
    have h := hQ (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
  have hdot : ∀ x y, dot (Q.symm x) (Q.symm y) = dot x y := by
    intro x y
    have h := hQsymm (x + y)
    rw [map_add, eucNormSq_add, eucNormSq_add, hQsymm x, hQsymm y] at h; linarith
  have hmp := measurePreserving_orth_stdGauss Q.symm hQsymm
  rw [dot_steinerPoint, dot_steinerPoint]
  simp_rw [supp_orthImageCC Q hQ K]
  have hcomp : (fun g : Fin k → ℝ => supp K (Q.symm g) * dot g v) =
      fun g => (fun y : Fin k → ℝ => supp K y * dot y (Q.symm v)) (Q.symm g) := by
    ext g; dsimp only; congr 1; exact (hdot g v).symm
  rw [hcomp]
  exact mp_integral_comp hmp ((continuous_supp K).mul (continuous_dot_left (Q.symm v))).aestronglyMeasurable

/-- **Steiner point membership:** `st(K) ∈ K` for every `K : CompactConvex k`. -/
theorem steinerPoint_mem {k : ℕ} (K : CompactConvex k) :
    steinerPoint K ∈ K.carrier := by
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := K.nonempty
    have heq : steinerPoint K = x := by funext i; exact Fin.elim0 i
    rwa [heq]
  | succ n =>
    apply mem_of_forall_dot_le_supp K (steinerPoint K)
    intro v hv
    obtain ⟨Q, hQ, hQv⟩ := exists_orth_map_stdBasis_zero (Nat.succ_pos n) hv
    have hQsymm : ∀ x, eucNormSq (Q.symm x) = eucNormSq x := fun x => by
      have h := hQ (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
    have h0eq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0eq] at hQv
    have h1 := (steinerPoint_depth_e0 (orthImageCC Q.symm K)).1
    have hsupp_eq : supp (orthImageCC Q.symm K) (stdBasis 0) = supp K v := by
      rw [supp_orthImageCC Q.symm hQsymm, LinearEquiv.symm_symm, hQv]
    have hst_eq : steinerPoint (orthImageCC Q.symm K) 0 = dot (steinerPoint K) v := by
      rw [← dot_stdBasis_right (steinerPoint (orthImageCC Q.symm K)) 0,
        dot_steinerPoint_orth Q.symm hQsymm, LinearEquiv.symm_symm, hQv]
    rw [hsupp_eq, hst_eq] at h1
    linarith

/-- **Lemma 9.1 (Depth of the Steiner point):**
If `closedEucBall c r ⊆ K` (`0 < r`) and `EucDiamLe K (2 * Λ * r)` (`1 ≤ Λ`), then
`closedEucBall (steinerPoint K) (2 * fDepth k Λ * r) ⊆ K`. -/
theorem steinerPoint_depth {k : ℕ} (hk : 1 ≤ k) (K : CompactConvex k)
    {c : Fin k → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hball : closedEucBall c r ⊆ K.carrier) (hdiam : EucDiamLe K (2 * Λ * r)) :
    closedEucBall (steinerPoint K) (2 * fDepth k Λ * r) ⊆ K.carrier := by
  cases k with
  | zero => omega
  | succ n =>
    apply closedEucBall_subset_of_depth K (steinerPoint K)
    intro v hv
    let K₀ : CompactConvex (n + 1) := translateCC K (-c)
    have hball0 : closedEucBall 0 r ⊆ K₀.carrier := by
      intro x hx
      refine ⟨x + c, hball ?_, add_neg_cancel_right x c⟩
      change eucNorm ((x + c) - c) ≤ r
      simpa [closedEucBall] using hx
    have hdiam0 : EucDiamLe K₀ (2 * Λ * r) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have : (x + -c) - (y + -c) = x - y := by abel
      rw [this]; exact hdiam x hx y hy
    obtain ⟨Q, hQ, hQv⟩ := exists_orth_map_stdBasis_zero (Nat.succ_pos n) hv
    have h0eq : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0eq] at hQv
    have hQsymm : ∀ x, eucNormSq (Q.symm x) = eucNormSq x := fun x => by
      have h := hQ (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
    let K₁ : CompactConvex (n + 1) := orthImageCC Q.symm K₀
    have hball1 : closedEucBall 0 r ⊆ K₁.carrier := by
      intro x hx
      refine ⟨Q x, hball0 ?_, by simp⟩
      change eucNorm (Q x - 0) ≤ r
      rw [sub_zero, eucNorm, hQ x, ← eucNorm]
      simpa [closedEucBall] using hx
    have hdiam1 : EucDiamLe K₁ (2 * Λ * r) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_sub, eucNorm, hQsymm, ← eucNorm]
      exact hdiam0 x hx y hy
    have hdepth := (steinerPoint_depth_e0 K₁).2 hr hΛ hball1 hdiam1
    have hsupp1 : supp K₁ (stdBasis 0) = supp K v - dot c v := by
      dsimp [K₁, K₀]
      rw [supp_orthImageCC Q.symm hQsymm, LinearEquiv.symm_symm, hQv, supp_translateCC, dot_neg_left]
      ring
    have hst1 : steinerPoint K₁ 0 = dot (steinerPoint K) v - dot c v := by
      dsimp [K₁, K₀]
      rw [← dot_stdBasis_right (steinerPoint (orthImageCC Q.symm (translateCC K (-c)))) 0,
        dot_steinerPoint_orth Q.symm hQsymm, LinearEquiv.symm_symm, hQv,
        steinerPoint_translate, dot_add_left, dot_neg_left]
      ring
    rw [hsupp1, hst1] at hdepth
    linarith

end GaussianIBPAndDepth

end GaussianSteiner
end DefinableSelector
