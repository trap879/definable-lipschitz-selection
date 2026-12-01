import DefinableSelector.ConeFramePair
import DefinableSelector.GaussDesign

/-!
# DefinableSelector.ConeFrameDesign

The design cone-moment matrix
`N_ν(K, t) = ∑_l w_l ψ_k(w_K(z_l)/t) z_l z_lᵀ`
for a rational Gaussian design `ν = (z_l, w_l)` (`GaussDesign`). It uses only finitely many width
evaluations `w_K(z_l) = h_K(z_l) + h_K(-z_l)` at rational points with rational weights.

* `abs_design_sub_le`: `|⟨(N_ν - N) a, b⟩| ≤ e_d |a| |b|` with an explicit design error `e_d`
  depending on the cube radius, the grid mesh, the weight rounding and `B/t`, where `K ⊆ B(0, B)`.
* `refMass_ge`: an explicit lower bound for `Z = refMass K t` in terms of `k` and `B/t`.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace ConeFrameDesign

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign

variable {m : ℕ}

section DesignMatrix

variable {R h ε : ℝ}

/-- Real design point. -/
def zR (D : GaussDesignData m R h ε) (l : Fin D.N) : Fin m → ℝ := fun i => (D.z l i : ℝ)

/-- The design cone-moment matrix. -/
noncomputable def designMatrix (D : GaussDesignData m R h ε) (s : ℕ) (K : CompactConvex m)
    (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑ l, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) * (zR D l i * zR D l j))

lemma designMatrix_symm (D : GaussDesignData m R h ε) (s : ℕ) (K : CompactConvex m) (t : ℝ) :
    (designMatrix D s K t)ᵀ = designMatrix D s K t := by
  ext i j
  simp only [Matrix.transpose_apply, designMatrix]
  refine Finset.sum_congr rfl fun l _ => ?_; ring

/-- Bilinear form of the design matrix. -/
theorem dot_designMatrix_mulVec (D : GaussDesignData m R h ε) (s : ℕ) (K : CompactConvex m)
    (t : ℝ) (a b : Fin m → ℝ) :
    dot (designMatrix D s K t *ᵥ a) b =
      ∑ l, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
        (dot (zR D l) a * dot (zR D l) b)) := by
  have hL : dot (designMatrix D s K t *ᵥ a) b =
      ∑ i, ∑ j, ∑ l, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
        (zR D l i * zR D l j)) * a j * b i := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    show (∑ j, designMatrix D s K t i j * a j) * b i = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [designMatrix, Finset.sum_mul]
  have hR' : ∀ l, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
      (dot (zR D l) a * dot (zR D l) b)) =
      ∑ i, ∑ j, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
        (zR D l i * zR D l j)) * a j * b i := by
    intro l
    simp only [dot]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, Finset.sum_congr rfl fun l _ => hR' l]
  calc ∑ i, ∑ j, ∑ l, _ = ∑ i, ∑ l, ∑ j, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
        (zR D l i * zR D l j)) * a j * b i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end DesignMatrix

section Comparison

lemma eucNorm_le_of_mem_cube {R : ℝ} (hR : 0 ≤ R) {x : Fin m → ℝ} (hx : x ∈ cube m R) :
    eucNorm x ≤ Real.sqrt m * R :=
  eucNorm_le_sqrt_card_mul hR fun i => abs_le.mpr (hx i (Set.mem_univ _))

lemma abs_cw_sub_self_le {K : CompactConvex m} {B : ℝ} (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (u v : Fin m → ℝ) : |cw K u - cw K v| ≤ 2 * B * eucNorm (u - v) := by
  have h1 := cw_add_le K v (u - v)
  have h2 := cw_add_le K u (v - u)
  have h3 : cw K (u - v) ≤ 2 * B * eucNorm (u - v) := by
    rw [cw_eq_width]; exact IntrinsicWidths.width_le_of_eucNorm_bound K hK _
  have h4 : cw K (v - u) ≤ 2 * B * eucNorm (u - v) := by
    rw [cw_eq_width, eucNorm_sub_rev]; exact IntrinsicWidths.width_le_of_eucNorm_bound K hK _
  rw [add_sub_cancel] at h1
  rw [add_sub_cancel] at h2
  rw [abs_le]; constructor <;> linarith

/-- Lipschitz bound on the cube for the cone integrand. -/
lemma lipOnCube_cone (s : ℕ) {K : CompactConvex m} {B t R : ℝ} (hB : 0 ≤ B) (ht : 0 < t)
    (hR : 0 ≤ R) (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) (a b : Fin m → ℝ) :
    LipOnCube R ((2 * s * B / t * (m * R ^ 2) + 2 * Real.sqrt m * R) * (eucNorm a * eucNorm b))
      (fun z => coneWeight s (cw K z / t) * (dot z a * dot z b)) := by
  intro x hx y hy
  have hxn := eucNorm_le_of_mem_cube hR hx
  have hyn := eucNorm_le_of_mem_cube hR hy
  have hm0 : (0 : ℝ) ≤ Real.sqrt m * R := by positivity
  have hab : 0 ≤ eucNorm a * eucNorm b := mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)
  have hd := eucNorm_nonneg (x - y)
  -- weight difference
  have hψ : |coneWeight s (cw K x / t) - coneWeight s (cw K y / t)| ≤
      s * (2 * B / t) * eucNorm (x - y) := by
    refine (coneWeight_lipschitz s _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos ht]
    have := abs_cw_sub_self_le hK x y
    calc (s : ℝ) * (|cw K x - cw K y| / t) ≤ s * (2 * B * eucNorm (x - y) / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this ht.le) (Nat.cast_nonneg s)
      _ = _ := by ring
  -- product bounds
  have hPx : |dot x a * dot x b| ≤ (m * R ^ 2) * (eucNorm a * eucNorm b) := by
    rw [abs_mul]
    have h1 := abs_dot_le_eucNorm_mul x a
    have h2 := abs_dot_le_eucNorm_mul x b
    have hx2 : eucNorm x * eucNorm x ≤ m * R ^ 2 := by
      have := mul_le_mul hxn hxn (eucNorm_nonneg _) hm0
      have e : Real.sqrt m * R * (Real.sqrt m * R) = m * R ^ 2 := by
        rw [show Real.sqrt m * R * (Real.sqrt m * R) = Real.sqrt m ^ 2 * R ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg m)]
      linarith
    calc |dot x a| * |dot x b| ≤ (eucNorm x * eucNorm a) * (eucNorm x * eucNorm b) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
      _ = (eucNorm x * eucNorm x) * (eucNorm a * eucNorm b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx2 hab
  have hPd : |dot x a * dot x b - dot y a * dot y b| ≤
      2 * Real.sqrt m * R * (eucNorm a * eucNorm b) * eucNorm (x - y) := by
    have e : dot x a * dot x b - dot y a * dot y b =
        dot (x - y) a * dot x b + dot y a * dot (x - y) b := by
      rw [dot_sub_left, dot_sub_left]; ring
    rw [e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := abs_dot_le_eucNorm_mul (x - y) a
    have h2 := abs_dot_le_eucNorm_mul x b
    have h3 := abs_dot_le_eucNorm_mul y a
    have h4 := abs_dot_le_eucNorm_mul (x - y) b
    have t1 : |dot (x - y) a| * |dot x b| ≤ (eucNorm (x - y) * eucNorm a) *
        (Real.sqrt m * R * eucNorm b) :=
      mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right hxn (eucNorm_nonneg _))) (abs_nonneg _)
        (mul_nonneg hd (eucNorm_nonneg _))
    have t2 : |dot y a| * |dot (x - y) b| ≤ (Real.sqrt m * R * eucNorm a) *
        (eucNorm (x - y) * eucNorm b) :=
      mul_le_mul (h3.trans (mul_le_mul_of_nonneg_right hyn (eucNorm_nonneg _))) h4 (abs_nonneg _)
        (mul_nonneg hm0 (eucNorm_nonneg _))
    calc _ ≤ (eucNorm (x - y) * eucNorm a) * (Real.sqrt m * R * eucNorm b) +
          (Real.sqrt m * R * eucNorm a) * (eucNorm (x - y) * eucNorm b) := add_le_add t1 t2
      _ = _ := by ring
  have e : coneWeight s (cw K x / t) * (dot x a * dot x b) -
      coneWeight s (cw K y / t) * (dot y a * dot y b) =
      (coneWeight s (cw K x / t) - coneWeight s (cw K y / t)) * (dot x a * dot x b) +
        coneWeight s (cw K y / t) * (dot x a * dot x b - dot y a * dot y b) := by ring
  show |_| ≤ _
  rw [e]
  refine (abs_add _ _).trans ?_
  rw [abs_mul (coneWeight s (cw K x / t) - coneWeight s (cw K y / t)),
    abs_mul (coneWeight s (cw K y / t)), abs_of_nonneg (coneWeight_nonneg s (cw K y / t))]
  have hw1 := coneWeight_le_one s (cw K y / t)
  have u1 := mul_le_mul hψ hPx (abs_nonneg _) (by
    have := Nat.cast_nonneg (α := ℝ) s; positivity)
  have u2 : coneWeight s (cw K y / t) * |dot x a * dot x b - dot y a * dot y b| ≤
      1 * (2 * Real.sqrt m * R * (eucNorm a * eucNorm b) * eucNorm (x - y)) :=
    mul_le_mul hw1 hPd (abs_nonneg _) zero_le_one
  calc _ ≤ s * (2 * B / t) * eucNorm (x - y) * (m * R ^ 2 * (eucNorm a * eucNorm b)) +
        1 * (2 * Real.sqrt m * R * (eucNorm a * eucNorm b) * eucNorm (x - y)) := add_le_add u1 u2
    _ = _ := by ring

/-- Gaussian tail of the second moment. -/
lemma tail_eucNormSq_le {R : ℝ} (hR : 0 < R) :
    ∫ x in tailSet m R, eucNormSq x ∂stdGauss m ≤ (m : ℝ) * (m + 2) / R ^ 2 := by
  have hI2 := GaussianTools.integrable_eucNormSq_pow m 2
  have hpt : ∀ x ∈ tailSet m R, eucNormSq x ≤ eucNormSq x ^ 2 / R ^ 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := hx
    have h1 : R ≤ eucNorm x := hi.trans (abs_apply_le_eucNorm x i)
    have h2 : R ^ 2 ≤ eucNormSq x := by
      rw [← eucNorm_sq]; exact pow_le_pow_left₀ hR.le h1 2
    rw [le_div_iff₀ (by positivity)]
    have := eucNormSq_nonneg x
    nlinarith
  have hmeas : MeasurableSet (tailSet m R) := by
    have : tailSet m R = ⋃ i, {x : Fin m → ℝ | R ≤ |x i|} := by
      ext x; simp [tailSet]
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_le measurable_const (continuous_apply i).abs.measurable
  calc ∫ x in tailSet m R, eucNormSq x ∂stdGauss m
      ≤ ∫ x in tailSet m R, eucNormSq x ^ 2 / R ^ 2 ∂stdGauss m :=
        setIntegral_mono_on (integrable_eucNormSq_stdGauss m).integrableOn
          (hI2.div_const _).integrableOn hmeas hpt
    _ ≤ ∫ x, eucNormSq x ^ 2 / R ^ 2 ∂stdGauss m :=
        setIntegral_le_integral (hI2.div_const _)
          (Filter.Eventually.of_forall fun x => by positivity)
    _ = (m : ℝ) * (m + 2) / R ^ 2 := by
        rw [integral_div, GaussianTools.integral_eucNormSq_sq_stdGauss]

/-- **Design comparison.** -/
theorem abs_design_sub_le {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (D : GaussDesignData m R h ε)
    (s : ℕ) {K : CompactConvex m} {B t : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) (a b : Fin m → ℝ) :
    |dot (designMatrix D s K t *ᵥ a) b - dot (coneMatrix s K t *ᵥ a) b| ≤
      ((2 * s * B / t * (m * R ^ 2) + 2 * Real.sqrt m * R) * h + ε * (m * R ^ 2) +
        (m : ℝ) * (m + 2) / R ^ 2) * (eucNorm a * eucNorm b) := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hab : 0 ≤ eucNorm a * eucNorm b := mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)
  set g : (Fin m → ℝ) → ℝ := fun z => coneWeight s (cw K z / t) * (dot z a * dot z b) with hg
  have hgi : Integrable g (stdGauss m) :=
    integrable_bdd_mul_dot_dot (continuous_coneWeight_cw s K t)
      (fun z => by rw [abs_of_nonneg (coneWeight_nonneg _ _)]; exact coneWeight_le_one _ _) a b
  have hlip := lipOnCube_cone s hB ht hR0.le hK a b
  have hbd : ∀ x ∈ cube m R, |g x| ≤ (m * (R : ℝ) ^ 2) * (eucNorm a * eucNorm b) := by
    intro x hx
    have hxn := eucNorm_le_of_mem_cube hR0.le hx
    simp only [hg]
    rw [abs_mul, abs_mul, abs_of_nonneg (coneWeight_nonneg _ _)]
    have h1 := abs_dot_le_eucNorm_mul x a
    have h2 := abs_dot_le_eucNorm_mul x b
    have hm0 : (0 : ℝ) ≤ Real.sqrt m * R := by positivity
    have hx2 : eucNorm x * eucNorm x ≤ m * R ^ 2 := by
      have := mul_le_mul hxn hxn (eucNorm_nonneg _) hm0
      have e : Real.sqrt m * R * (Real.sqrt m * R) = m * R ^ 2 := by
        rw [show Real.sqrt m * R * (Real.sqrt m * R) = Real.sqrt m ^ 2 * R ^ 2 by ring,
          Real.sq_sqrt (Nat.cast_nonneg m)]
      linarith
    calc coneWeight s (cw K x / t) * (|dot x a| * |dot x b|) ≤
          1 * ((eucNorm x * eucNorm a) * (eucNorm x * eucNorm b)) :=
          mul_le_mul (coneWeight_le_one _ _) (mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))) (by positivity) zero_le_one
      _ = (eucNorm x * eucNorm x) * (eucNorm a * eucNorm b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx2 hab
  have hL0 : 0 ≤ (2 * s * B / t * (m * (R : ℝ) ^ 2) + 2 * Real.sqrt m * R) *
      (eucNorm a * eucNorm b) := by positivity
  have hmain := D.htwo g hgi _ _ hL0 (by positivity) hlip hbd
  have htail : ∫ x in tailSet m R, |g x| ∂stdGauss m ≤
      (m : ℝ) * (m + 2) / R ^ 2 * (eucNorm a * eucNorm b) := by
    have hpt : ∀ x, |g x| ≤ eucNormSq x * (eucNorm a * eucNorm b) := by
      intro x
      simp only [hg]
      rw [abs_mul, abs_mul, abs_of_nonneg (coneWeight_nonneg _ _)]
      have h1 := abs_dot_le_eucNorm_mul x a
      have h2 := abs_dot_le_eucNorm_mul x b
      calc coneWeight s (cw K x / t) * (|dot x a| * |dot x b|) ≤
            1 * ((eucNorm x * eucNorm a) * (eucNorm x * eucNorm b)) :=
            mul_le_mul (coneWeight_le_one _ _) (mul_le_mul h1 h2 (abs_nonneg _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))) (by positivity) zero_le_one
        _ = eucNormSq x * (eucNorm a * eucNorm b) := by rw [← eucNorm_sq]; ring
    calc ∫ x in tailSet m R, |g x| ∂stdGauss m
        ≤ ∫ x in tailSet m R, eucNormSq x * (eucNorm a * eucNorm b) ∂stdGauss m :=
          setIntegral_mono hgi.abs.integrableOn
            ((integrable_eucNormSq_stdGauss m).mul_const _).integrableOn hpt
      _ = (∫ x in tailSet m R, eucNormSq x ∂stdGauss m) * (eucNorm a * eucNorm b) :=
          integral_mul_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail_eucNormSq_le hR0) hab
  rw [dot_designMatrix_mulVec, dot_coneMatrix_mulVec]
  have e : ∑ l, (D.w l : ℝ) * (coneWeight s (cw K (zR D l) / t) *
      (dot (zR D l) a * dot (zR D l) b)) = ∑ j, (D.w j : ℝ) * g (fun i => (D.z j i : ℝ)) := rfl
  rw [e]
  calc _ ≤ _ := hmain
    _ ≤ _ := by
        have := htail
        nlinarith [hab]

end Comparison

section RefMassLower

variable {k n : ℕ}

/-- **Lower bound for the reference mass.** If `K ⊆ B(0, B)` and `0 < t ≤ B`, then
`Z ≥ ½ (2 u / 5)^k` with `u = t / (4 B k)`. -/
theorem refMass_ge (K : CompactConvex (k + n)) (hk : 1 ≤ k) {B t : ℝ} (ht : 0 < t) (htB : t ≤ B)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) :
    1 / 2 * (2 / 5 * (t / (4 * B * k))) ^ k ≤ refMass K t := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 < B := lt_of_lt_of_le ht htB
  set u := t / (4 * B * k) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]; nlinarith
  -- the cube `[-u, u]^k` lies in `{refWeight ≥ 1/2}`
  have hcube : ∀ x ∈ (Set.univ.pi fun _ : Fin k => Set.Icc (-u) u), 1 / 2 ≤ refWeight K t x := by
    intro x hx
    have hxn : eucNorm x ≤ Real.sqrt k * u :=
      eucNorm_le_sqrt_card_mul hu0.le fun i => abs_le.mpr (hx i (Set.mem_univ _))
    have hsk : Real.sqrt k ≤ k := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hK' : ∀ p ∈ K.carrier, eucNorm p ≤ B := hK
    have hw : ewid K x ≤ 2 * B * eucNorm x := by
      unfold ewid; rw [cw_eq_width]
      have := IntrinsicWidths.width_le_of_eucNorm_bound K hK' (Fin.append x (0 : Fin n → ℝ))
      rwa [eucNorm_append_zero] at this
    have hw2 : ewid K x ≤ t / 2 := by
      have e : 2 * B * (k * u) = t / 2 := by rw [hu]; field_simp; ring
      have h1 : eucNorm x ≤ k * u := hxn.trans (mul_le_mul_of_nonneg_right hsk hu0.le)
      calc ewid K x ≤ 2 * B * eucNorm x := hw
        _ ≤ 2 * B * (k * u) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = t / 2 := e
    unfold refWeight
    apply coneWeight_ge_half hk
    rw [div_le_iff₀ ht]
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hint : Integrable (refWeight K t) (stdGauss k) :=
    (integrable_const (1 : ℝ)).mono' (continuous_refWeight K t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (refWeight_nonneg _ _ _)]
        exact refWeight_le_one _ _ _)
  set C := Set.univ.pi fun _ : Fin k => Set.Icc (-u) u
  have hCm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h1 : ∫ x in C, (1 / 2 : ℝ) ∂stdGauss k ≤ ∫ x in C, refWeight K t x ∂stdGauss k :=
    setIntegral_mono_on (integrableOn_const.mpr (Or.inr (measure_lt_top _ _)))
      hint.integrableOn hCm hcube
  have h2 : ∫ x in C, refWeight K t x ∂stdGauss k ≤ refMass K t :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => refWeight_nonneg _ _ _)
  have h3 : ∫ x in C, (1 / 2 : ℝ) ∂stdGauss k = (stdGauss k C).toReal * (1 / 2) := by
    rw [setIntegral_const, smul_eq_mul]
  have h4 : (stdGauss k C).toReal = ∏ _i : Fin k, (stdGauss1 (Set.Icc (-u) u)).toReal := by
    unfold stdGauss; rw [Measure.pi_pi, ENNReal.toReal_prod]
  have h5 : (2 / 5 * u) ^ k ≤ ∏ _i : Fin k, (stdGauss1 (Set.Icc (-u) u)).toReal := by
    rw [← Finset.card_fin k, ← Finset.prod_const]
    rw [Finset.card_fin]
    exact Finset.prod_le_prod (fun _ _ => by positivity)
      fun _ _ => stdGauss1_Icc_symm hu0.le hu1
  rw [h3, h4] at h1
  nlinarith

end RefMassLower

end ConeFrameDesign
end DefinableSelector
