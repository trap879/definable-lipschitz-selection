import DefinableSelector.ConeFrameAccuracy

/-!
# DefinableSelector.ConeFramePair

Frame change for the Gaussian cone-moment frame (Lipschitz dependence of the intrinsic frame).

For two compact convex bodies `K, L ⊂ ℝ^(k+n)` within Hausdorff distance `δ` and scales `t, t'` with
`|t - t'| ≤ δ`, the difference `Δ = N(L, t') - N(K, t)` has the bilinear form
`⟨Δ a, b⟩ = ∫ (ψ(w_L/t') - ψ(w_K/t)) ⟨z,a⟩⟨z,b⟩ dγ`. The weight change is at most
`k (δ/t) (2 + 3|y|)` and lives on `{w_P(x) ≤ s₀ (1 + τ' |y|)}` with `s₀ = t (1 + 1/(200k))`,
`τ' = 5 (δ + R_F)/t` (`ConeFrame.PairHyp`). The cone-integral bound and the tilted Gaussian moments
give the four block bounds of `Δ`. With the norm transfer `w_K ≤ 1.01 w_L` and the Sylvester bound
of `SpectralGraph`, the intrinsic frames `graph(T)` of `N(K,t)` and `graph(T')` of `N(L,t')` satisfy
`w_K((T' - T) f) ≤ 15 k δ √(26 (n+4)^3) √2 |f|`.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace ConeFramePair

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy

section Moments

/-- Gaussian moments `∫ |y|^(2j)` for `j ≤ 3` are at most `(n+4)^3`. -/
lemma moment_le (n : ℕ) {j : ℕ} (hj : j ≤ 3) :
    ∫ y : Fin n → ℝ, (eucNormSq y) ^ j ∂stdGauss n ≤ ((n : ℝ) + 4) ^ 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  interval_cases j
  · rw [GaussianTools.integral_eucNormSq_pow_zero]; nlinarith [pow_nonneg hn 2, pow_nonneg hn 3]
  · rw [GaussianTools.integral_eucNormSq_pow_one]; nlinarith [pow_nonneg hn 2, pow_nonneg hn 3]
  · rw [GaussianTools.integral_eucNormSq_sq_stdGauss]; nlinarith [pow_nonneg hn 2, pow_nonneg hn 3]
  · rw [GaussianTools.integral_eucNormSq_cube_stdGauss]
    nlinarith [pow_nonneg hn 2, pow_nonneg hn 3]

lemma sq_poly_le (r : ℝ) (j : ℕ) :
    ((2 + 3 * r) * r ^ j) ^ 2 ≤ 8 * (r ^ 2) ^ j + 18 * (r ^ 2) ^ (j + 1) := by
  have h1 : (2 + 3 * r) ^ 2 ≤ 8 + 18 * r ^ 2 := by nlinarith [sq_nonneg (3 * r - 2)]
  have h2 : 0 ≤ (r ^ 2) ^ j := pow_nonneg (sq_nonneg r) j
  calc ((2 + 3 * r) * r ^ j) ^ 2 = (2 + 3 * r) ^ 2 * (r ^ 2) ^ j := by ring
    _ ≤ (8 + 18 * r ^ 2) * (r ^ 2) ^ j := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

/-- Tilted moment of `(2 + 3|y|) |y|^j`, `j ≤ 2`. -/
theorem tilt_poly {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ) {p P : ℕ} (hpP : p ≤ P)
    (hsmall : (n : ℝ) * (2 * P * τ) ^ 2 ≤ 1 / 4) {j : ℕ} (hj : j ≤ 2) :
    Integrable (fun y : Fin n → ℝ =>
      (2 + 3 * eucNorm y) * eucNorm y ^ j * (1 + τ * eucNorm y) ^ p) (stdGauss n) ∧
      ∫ y, (2 + 3 * eucNorm y) * eucNorm y ^ j * (1 + τ * eucNorm y) ^ p ∂stdGauss n ≤
        Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 := by
  have hAc : Continuous (fun y : Fin n → ℝ => (2 + 3 * eucNorm y) * eucNorm y ^ j) :=
    (continuous_const.add (continuous_const.mul continuous_eucNorm)).mul
      (continuous_eucNorm.pow j)
  have hA0 : ∀ y : Fin n → ℝ, 0 ≤ (2 + 3 * eucNorm y) * eucNorm y ^ j := fun y => by
    have := eucNorm_nonneg y; positivity
  have hbd : ∀ y : Fin n → ℝ, ((2 + 3 * eucNorm y) * eucNorm y ^ j) ^ 2 ≤
      8 * eucNormSq y ^ j + 18 * eucNormSq y ^ (j + 1) := fun y => by
    have := sq_poly_le (eucNorm y) j
    rwa [eucNorm_sq] at this
  have hI1 := GaussianTools.integrable_eucNormSq_pow n j
  have hI2 := GaussianTools.integrable_eucNormSq_pow n (j + 1)
  have hdom : Integrable (fun y : Fin n → ℝ =>
      8 * eucNormSq y ^ j + 18 * eucNormSq y ^ (j + 1)) (stdGauss n) :=
    (hI1.const_mul 8).add (hI2.const_mul 18)
  have hA2 : Integrable (fun y : Fin n → ℝ =>
      ((2 + 3 * eucNorm y) * eucNorm y ^ j) ^ 2) (stdGauss n) := by
    refine hdom.mono' (hAc.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbd y
  obtain ⟨hint, hle⟩ := integral_mul_tilt_le hn hτ hpP hsmall hAc hA0 hA2
  refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _))⟩
  have m1 := moment_le n (j := j) (by omega)
  have m2 := moment_le n (j := j + 1) (by omega)
  calc ∫ y, ((2 + 3 * eucNorm y) * eucNorm y ^ j) ^ 2 ∂stdGauss n
      ≤ ∫ y, (8 * eucNormSq y ^ j + 18 * eucNormSq y ^ (j + 1)) ∂stdGauss n :=
        integral_mono hA2 hdom hbd
    _ = 8 * ∫ y, eucNormSq y ^ j ∂stdGauss n + 18 * ∫ y, eucNormSq y ^ (j + 1) ∂stdGauss n := by
        rw [integral_add (hI1.const_mul 8) (hI2.const_mul 18), integral_mul_left,
          integral_mul_left]
    _ ≤ 26 * ((n : ℝ) + 4) ^ 3 := by linarith only [m1, m2]

end Moments

section Pair

variable {k n : ℕ}

/-- Pair hypotheses with the tilt smallness for `τ' = 5 (δ + R_F)/t`. -/
structure PairTilt (K L : CompactConvex (k + n)) (aF : Fin n → ℝ) (ρ RF δ t t' : ℝ)
    extends PairHyp K L aF ρ RF δ t t' : Prop where
  hn : 1 ≤ n
  hsmall : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (5 * (δ + RF) / t)) ^ 2 ≤ 1 / 4

/-- The weight change `ψ(w_L/t') - ψ(w_K/t)`. -/
noncomputable def pairEps (K L : CompactConvex (k + n)) (t t' : ℝ) (z : Fin (k + n) → ℝ) : ℝ :=
  coneWeight k (cw L z / t') - coneWeight k (cw K z / t)

lemma continuous_pairEps (K L : CompactConvex (k + n)) (t t' : ℝ) :
    Continuous (pairEps K L t t') :=
  (continuous_coneWeight_cw k L t').sub (continuous_coneWeight_cw k K t)

lemma abs_coneWeight_le_one (s : ℕ) (a : ℝ) : |coneWeight s a| ≤ 1 := by
  rw [abs_of_nonneg (coneWeight_nonneg _ _)]; exact coneWeight_le_one _ _

lemma abs_pairEps_le_one (K L : CompactConvex (k + n)) (t t' : ℝ) (z : Fin (k + n) → ℝ) :
    |pairEps K L t t' z| ≤ 1 := by
  unfold pairEps
  have h1 := coneWeight_nonneg k (cw L z / t')
  have h2 := coneWeight_le_one k (cw L z / t')
  have h3 := coneWeight_nonneg k (cw K z / t)
  have h4 := coneWeight_le_one k (cw K z / t)
  rw [abs_le]; constructor <;> linarith

/-- Bilinear form of the difference matrix. -/
lemma pair_bilin (K L : CompactConvex (k + n)) (t t' : ℝ) (a b : Fin (k + n) → ℝ) :
    dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ a) b =
      ∫ z, pairEps K L t t' z * (dot z a * dot z b) ∂stdGauss (k + n) := by
  rw [sub_mulVec, dot_sub_left, dot_coneMatrix_mulVec, dot_coneMatrix_mulVec,
    ← integral_sub (integrable_bdd_mul_dot_dot (continuous_coneWeight_cw k L t')
        (fun z => abs_coneWeight_le_one _ _) a b)
      (integrable_bdd_mul_dot_dot (continuous_coneWeight_cw k K t)
        (fun z => abs_coneWeight_le_one _ _) a b)]
  congr 1; funext z; unfold pairEps; ring

namespace PairTilt

variable {K L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' : ℝ}

lemma hτ' (h : PairTilt K L aF ρ RF δ t t') : 0 ≤ 5 * (δ + RF) / t :=
  div_nonneg (by linarith only [h.hδ, h.hRF]) h.ht.le

lemma hη (h : PairTilt K L aF ρ RF δ t t') : 0 ≤ δ / t := div_nonneg h.hδ h.ht.le

lemma hc0 (_h : PairTilt K L aF ρ RF δ t t') : (0 : ℝ) ≤ 1 / (200 * k) := by positivity

lemma hs₀ (h : PairTilt K L aF ρ RF δ t t') : 0 ≤ t * (1 + 1 / (200 * k)) :=
  mul_nonneg h.ht.le (by linarith only [h.hc0])

/-- Support of the weight change in the dilation form `s₀ (1 + τ' |y|)`. -/
lemma supp (h : PairTilt K L aF ρ RF δ t t') (x : Fin k → ℝ) (y : Fin n → ℝ)
    (hne : pairEps K L t t' (Fin.append x y) ≠ 0) :
    ewid K x ≤ t * (1 + 1 / (200 * k)) * (1 + 5 * (δ + RF) / t * eucNorm y) := by
  have h1 := h.toPairHyp.ewid_le_of_ne x y hne
  have ht0 : t ≠ 0 := h.ht.ne'
  have heq : t * (1 + 1 / (200 * k)) * (1 + 5 * (δ + RF) / t * eucNorm y) =
      t * (1 + 1 / (200 * k)) + (1 + 1 / (200 * k)) * (5 * (δ + RF) * eucNorm y) := by
    field_simp; ring
  have hX : 0 ≤ 5 * (δ + RF) * eucNorm y :=
    mul_nonneg (by linarith only [h.hδ, h.hRF]) (eucNorm_nonneg y)
  have h2 : 5 * (δ + RF) * eucNorm y ≤ (1 + 1 / (200 * k)) * (5 * (δ + RF) * eucNorm y) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [h.hc0] :
      (1 : ℝ) ≤ 1 + 1 / (200 * k)) hX
    linarith only [this]
  rw [heq]; linarith only [h1, h2]

/-- Integrability of the pair integrand. -/
lemma pair_hint (a b : Fin (k + n) → ℝ) :
    Integrable (fun z => |pairEps K L t t' z| * (|dot z a| * |dot z b|)) (stdGauss (k + n)) := by
  have hΨc : Continuous (fun z : Fin (k + n) → ℝ => |dot z a| * |dot z b|) :=
    (continuous_dot_left a).abs.mul (continuous_dot_left b).abs
  have hΨ0 : ∀ z : Fin (k + n) → ℝ, 0 ≤ |dot z a| * |dot z b| := fun z =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine integrable_of_le_eucNormSq ((continuous_pairEps K L t t').abs.mul hΨc)
    (C := eucNorm a * eucNorm b) fun z => ?_
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hΨ0 z))]
  have h1 := abs_dot_le_eucNorm_mul z a
  have h2 := abs_dot_le_eucNorm_mul z b
  calc |pairEps K L t t' z| * (|dot z a| * |dot z b|) ≤
        1 * ((eucNorm z * eucNorm a) * (eucNorm z * eucNorm b)) :=
        mul_le_mul (abs_pairEps_le_one K L t t' z)
          (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)))
          (hΨ0 z) zero_le_one
    _ = eucNorm a * eucNorm b * eucNormSq z := by rw [← eucNorm_sq]; ring

/-- The pair difference form is bounded by the integral of `|ε| |⟨z,a⟩| |⟨z,b⟩|`. -/
lemma abs_pair_le_int (a b : Fin (k + n) → ℝ) :
    |dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ a) b| ≤
      ∫ z, |pairEps K L t t' z| * (|dot z a| * |dot z b|) ∂stdGauss (k + n) := by
  rw [pair_bilin]
  refine le_trans abs_integral_le_integral_abs (le_of_eq ?_)
  congr 1; funext z; rw [abs_mul, abs_mul]

/-- **Generic perturbation integral.** For a weight change `ε` bounded by `k (δ/t) (2 + 3|y|)`
and supported in `{w_P(x) ≤ s (1 + τ' |y|)}`. -/
theorem int_le (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} (ε : (Fin (k + n) → ℝ) → ℝ)
    (a b : Fin (k + n) → ℝ)
    (hint : Integrable (fun z => |ε z| * (|dot z a| * |dot z b|)) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 →
      ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y))
    (χ : (Fin n → ℝ) → ℝ) (hχ0 : ∀ y, 0 ≤ χ y)
    (hΨχ : ∀ x y, ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y) →
      |dot (Fin.append x y) a| * |dot (Fin.append x y) b| ≤ χ y)
    (hχint : Integrable (fun y => (2 + 3 * eucNorm y) * χ y *
      (1 + 5 * (δ + RF) / t * eucNorm y) ^ k) (stdGauss n)) :
    ∫ z, |ε z| * (|dot z a| * |dot z b|) ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * (δ / t) *
        ∫ y, (2 + 3 * eucNorm y) * χ y * (1 + 5 * (δ + RF) / t * eucNorm y) ^ k
          ∂stdGauss n) :=
  pertIntegral_le K h.hτ' h.hη (by norm_num) (by norm_num)
    (fun lam hlam => baseMass_dilate K _ hlam) ε (fun z => |dot z a| * |dot z b|)
    (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hint hεbd hεsupp χ hχ0 hΨχ hχint

lemma dot_app_left0 (x : Fin k → ℝ) (y f : Fin n → ℝ) :
    dot (Fin.append x y) (Fin.append (0 : Fin k → ℝ) f) = dot y f := by
  rw [ConeFrame.dot_append]; simp

lemma dot_app_right0 (x v : Fin k → ℝ) (y : Fin n → ℝ) :
    dot (Fin.append x y) (Fin.append v (0 : Fin n → ℝ)) = dot x v := by
  rw [ConeFrame.dot_append]; simp

lemma eucNorm_le_supp (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} {x : Fin k → ℝ} {y : Fin n → ℝ}
    (hs : ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y)) :
    eucNorm x ≤ s / (2 * ρ) * (1 + 5 * (δ + RF) / t * eucNorm y) := by
  have h1 := h.toPairHyp.eucNorm_le_ewid x
  have hρ := h.hρ
  calc eucNorm x ≤ ewid K x / (2 * ρ) := h1
    _ ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y) / (2 * ρ) :=
        div_le_div_of_nonneg_right hs (by linarith only [hρ])
    _ = _ := by ring

lemma one_add_nonneg (h : PairTilt K L aF ρ RF δ t t') (y : Fin n → ℝ) :
    0 ≤ 1 + 5 * (δ + RF) / t * eucNorm y := by
  have := mul_nonneg h.hτ' (eucNorm_nonneg y); linarith only [this]

/-- **(FF) block integral.** -/
theorem int_FF (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} (ε : (Fin (k + n) → ℝ) → ℝ)
    (f f' : Fin n → ℝ)
    (hint : Integrable (fun z => |ε z| * (|dot z (Fin.append (0 : Fin k → ℝ) f)| *
      |dot z (Fin.append (0 : Fin k → ℝ) f')|)) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 →
      ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y)) :
    ∫ z, |ε z| * (|dot z (Fin.append (0 : Fin k → ℝ) f)| *
        |dot z (Fin.append (0 : Fin k → ℝ) f')|) ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * (δ / t) *
        (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * (eucNorm f * eucNorm f'))) := by
  have hc : 0 ≤ eucNorm f * eucNorm f' := mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)
  obtain ⟨hI, hB⟩ := tilt_poly h.hn h.hτ' (p := k) (P := k + 2) (by omega) h.hsmall
    (j := 2) le_rfl
  refine (h.int_le ε _ _ hint hεbd hεsupp (fun y => eucNorm f * eucNorm f' * eucNorm y ^ 2)
    (fun y => mul_nonneg hc (pow_nonneg (eucNorm_nonneg y) 2)) ?_ ?_).trans ?_
  · intro x y _
    rw [dot_app_left0, dot_app_left0]
    have h1 := abs_dot_le_eucNorm_mul y f
    have h2 := abs_dot_le_eucNorm_mul y f'
    calc |dot y f| * |dot y f'| ≤ (eucNorm y * eucNorm f) * (eucNorm y * eucNorm f') :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
      _ = _ := by ring
  · refine (hI.const_mul (eucNorm f * eucNorm f')).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hη)
    have heq : ∫ y, (2 + 3 * eucNorm y) * (eucNorm f * eucNorm f' * eucNorm y ^ 2) *
        (1 + 5 * (δ + RF) / t * eucNorm y) ^ k ∂stdGauss n =
        eucNorm f * eucNorm f' * ∫ y, (2 + 3 * eucNorm y) * eucNorm y ^ 2 *
          (1 + 5 * (δ + RF) / t * eucNorm y) ^ k ∂stdGauss n := by
      rw [← integral_mul_left]; congr 1; funext y; ring
    rw [heq]
    calc _ ≤ eucNorm f * eucNorm f' * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hB hc
      _ = _ := by ring

/-- **(EF) block integral** against a base difference `d = p_E - q_E`. -/
theorem int_EF (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} (hs : 0 ≤ s)
    (ε : (Fin (k + n) → ℝ) → ℝ) (f : Fin n → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier)
    (hint : Integrable (fun z => |ε z| * (|dot z (Fin.append (0 : Fin k → ℝ) f)| *
      |dot z (Fin.append (eP p - eP q) (0 : Fin n → ℝ))|)) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 →
      ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y)) :
    ∫ z, |ε z| * (|dot z (Fin.append (0 : Fin k → ℝ) f)| *
        |dot z (Fin.append (eP p - eP q) (0 : Fin n → ℝ))|) ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * (δ / t) *
        (s * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * eucNorm f))) := by
  have hc : 0 ≤ s * eucNorm f := mul_nonneg hs (eucNorm_nonneg _)
  obtain ⟨hI, hB⟩ := tilt_poly h.hn h.hτ' (p := k + 1) (P := k + 2) (by omega) h.hsmall
    (j := 1) (by norm_num)
  refine (h.int_le ε _ _ hint hεbd hεsupp
    (fun y => s * eucNorm f * (eucNorm y * (1 + 5 * (δ + RF) / t * eucNorm y)))
    (fun y => mul_nonneg hc (mul_nonneg (eucNorm_nonneg y) (h.one_add_nonneg y))) ?_ ?_).trans ?_
  · intro x y hs'
    rw [dot_app_left0, dot_app_right0]
    have h1 := abs_dot_le_eucNorm_mul y f
    have h2 := (FrameHyp.abs_dot_le_ewid K hp hq x).trans hs'
    calc |dot y f| * |dot x (eP p - eP q)| ≤ (eucNorm y * eucNorm f) *
          (s * (1 + 5 * (δ + RF) / t * eucNorm y)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
      _ = _ := by ring
  · refine (hI.const_mul (s * eucNorm f)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hη)
    have heq : ∫ y, (2 + 3 * eucNorm y) *
        (s * eucNorm f * (eucNorm y * (1 + 5 * (δ + RF) / t * eucNorm y))) *
        (1 + 5 * (δ + RF) / t * eucNorm y) ^ k ∂stdGauss n =
        s * eucNorm f * ∫ y, (2 + 3 * eucNorm y) * eucNorm y ^ 1 *
          (1 + 5 * (δ + RF) / t * eucNorm y) ^ (k + 1) ∂stdGauss n := by
      rw [← integral_mul_left]; congr 1; funext y; ring
    rw [heq]
    calc _ ≤ s * eucNorm f * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hB hc
      _ = _ := by ring

/-- **(EE) block integral** against a base difference `d = p_E - q_E`. -/
theorem int_EE (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} (hs : 0 ≤ s)
    (ε : (Fin (k + n) → ℝ) → ℝ) (v : Fin k → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier)
    (hint : Integrable (fun z => |ε z| * (|dot z (Fin.append v (0 : Fin n → ℝ))| *
      |dot z (Fin.append (eP p - eP q) (0 : Fin n → ℝ))|)) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 →
      ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y)) :
    ∫ z, |ε z| * (|dot z (Fin.append v (0 : Fin n → ℝ))| *
        |dot z (Fin.append (eP p - eP q) (0 : Fin n → ℝ))|) ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * (δ / t) *
        (s ^ 2 / (2 * ρ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * eucNorm v))) := by
  have hρ := h.hρ
  have hc : 0 ≤ s ^ 2 / (2 * ρ) * eucNorm v :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hρ])) (eucNorm_nonneg _)
  obtain ⟨hI, hB⟩ := tilt_poly h.hn h.hτ' (p := k + 2) (P := k + 2) le_rfl h.hsmall
    (j := 0) (by norm_num)
  refine (h.int_le ε _ _ hint hεbd hεsupp
    (fun y => s ^ 2 / (2 * ρ) * eucNorm v * (1 + 5 * (δ + RF) / t * eucNorm y) ^ 2)
    (fun y => mul_nonneg hc (sq_nonneg _)) ?_ ?_).trans ?_
  · intro x y hs'
    rw [dot_app_right0, dot_app_right0]
    have h1 := abs_dot_le_eucNorm_mul x v
    have h2 := (FrameHyp.abs_dot_le_ewid K hp hq x).trans hs'
    have h3 := h.eucNorm_le_supp hs'
    have hu := h.one_add_nonneg y
    calc |dot x v| * |dot x (eP p - eP q)| ≤
          (s / (2 * ρ) * (1 + 5 * (δ + RF) / t * eucNorm y) * eucNorm v) *
            (s * (1 + 5 * (δ + RF) / t * eucNorm y)) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _))) h2
            (abs_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg hs (by linarith only [hρ])) hu)
              (eucNorm_nonneg _))
      _ = _ := by ring
  · refine (hI.const_mul (s ^ 2 / (2 * ρ) * eucNorm v)).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hη)
    have heq : ∫ y, (2 + 3 * eucNorm y) *
        (s ^ 2 / (2 * ρ) * eucNorm v * (1 + 5 * (δ + RF) / t * eucNorm y) ^ 2) *
        (1 + 5 * (δ + RF) / t * eucNorm y) ^ k ∂stdGauss n =
        s ^ 2 / (2 * ρ) * eucNorm v * ∫ y, (2 + 3 * eucNorm y) * eucNorm y ^ 0 *
          (1 + 5 * (δ + RF) / t * eucNorm y) ^ (k + 2) ∂stdGauss n := by
      rw [← integral_mul_left]; congr 1; funext y; ring
    rw [heq]
    calc _ ≤ s ^ 2 / (2 * ρ) * eucNorm v *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hB hc
      _ = _ := by ring

/-- **(FE) block integral.** -/
theorem int_FE (h : PairTilt K L aF ρ RF δ t t') {s : ℝ} (hs : 0 ≤ s)
    (ε : (Fin (k + n) → ℝ) → ℝ) (v : Fin k → ℝ) (g : Fin n → ℝ)
    (hint : Integrable (fun z => |ε z| * (|dot z (Fin.append v (0 : Fin n → ℝ))| *
      |dot z (Fin.append (0 : Fin k → ℝ) g)|)) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 →
      ewid K x ≤ s * (1 + 5 * (δ + RF) / t * eucNorm y)) :
    ∫ z, |ε z| * (|dot z (Fin.append v (0 : Fin n → ℝ))| *
        |dot z (Fin.append (0 : Fin k → ℝ) g)|) ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * (δ / t) *
        (s / (2 * ρ) *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * (eucNorm v * eucNorm g)))) := by
  have hρ := h.hρ
  have hc : 0 ≤ s / (2 * ρ) * (eucNorm v * eucNorm g) :=
    mul_nonneg (div_nonneg hs (by linarith only [hρ]))
      (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
  obtain ⟨hI, hB⟩ := tilt_poly h.hn h.hτ' (p := k + 1) (P := k + 2) (by omega) h.hsmall
    (j := 1) (by norm_num)
  refine (h.int_le ε _ _ hint hεbd hεsupp
    (fun y => s / (2 * ρ) * (eucNorm v * eucNorm g) *
      (eucNorm y * (1 + 5 * (δ + RF) / t * eucNorm y)))
    (fun y => mul_nonneg hc (mul_nonneg (eucNorm_nonneg y) (h.one_add_nonneg y))) ?_ ?_).trans ?_
  · intro x y hs'
    rw [dot_app_right0, dot_app_left0]
    have h1 := abs_dot_le_eucNorm_mul x v
    have h2 := abs_dot_le_eucNorm_mul y g
    have h3 := h.eucNorm_le_supp hs'
    have hu := h.one_add_nonneg y
    calc |dot x v| * |dot y g| ≤
          (s / (2 * ρ) * (1 + 5 * (δ + RF) / t * eucNorm y) * eucNorm v) *
            (eucNorm y * eucNorm g) :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _))) h2
            (abs_nonneg _)
            (mul_nonneg (mul_nonneg (div_nonneg hs (by linarith only [hρ])) hu)
              (eucNorm_nonneg _))
      _ = _ := by ring
  · refine (hI.const_mul (s / (2 * ρ) * (eucNorm v * eucNorm g))).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only; ring
  · apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hη)
    have heq : ∫ y, (2 + 3 * eucNorm y) *
        (s / (2 * ρ) * (eucNorm v * eucNorm g) *
          (eucNorm y * (1 + 5 * (δ + RF) / t * eucNorm y))) *
        (1 + 5 * (δ + RF) / t * eucNorm y) ^ k ∂stdGauss n =
        s / (2 * ρ) * (eucNorm v * eucNorm g) * ∫ y, (2 + 3 * eucNorm y) * eucNorm y ^ 1 *
          (1 + 5 * (δ + RF) / t * eucNorm y) ^ (k + 1) ∂stdGauss n := by
      rw [← integral_mul_left]; congr 1; funext y; ring
    rw [heq]
    calc _ ≤ s / (2 * ρ) * (eucNorm v * eucNorm g) *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hB hc
      _ = _ := by ring

/-- **(FF) block of `Δ`.** -/
theorem pair_FF (h : PairTilt K L aF ρ RF δ t t') (f f' : Fin n → ℝ) :
    |dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ Fin.append (0 : Fin k → ℝ) f)
        (Fin.append (0 : Fin k → ℝ) f')| ≤
      baseMass K (t * (1 + 1 / (200 * k))) * ((k : ℝ) * (δ / t) *
        (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * (eucNorm f * eucNorm f'))) :=
  (abs_pair_le_int _ _).trans (h.int_FF _ f f' (pair_hint _ _)
    (fun x y => h.toPairHyp.abs_weight_pair_le x y) (fun x y hne => h.supp x y hne))

/-- **(EF) block of `Δ`** against a base difference `d = p_E - q_E`. -/
theorem pair_EF (h : PairTilt K L aF ρ RF δ t t') (f : Fin n → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) :
    |dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ Fin.append (0 : Fin k → ℝ) f)
        (Fin.append (eP p - eP q) (0 : Fin n → ℝ))| ≤
      baseMass K (t * (1 + 1 / (200 * k))) * ((k : ℝ) * (δ / t) *
        (t * (1 + 1 / (200 * k)) *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * eucNorm f))) :=
  (abs_pair_le_int _ _).trans (h.int_EF h.hs₀ _ f hp hq (pair_hint _ _)
    (fun x y => h.toPairHyp.abs_weight_pair_le x y) (fun x y hne => h.supp x y hne))

/-- **(EE) block of `Δ`** against a base difference `d = p_E - q_E`. -/
theorem pair_EE (h : PairTilt K L aF ρ RF δ t t') (v : Fin k → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) :
    |dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ Fin.append v (0 : Fin n → ℝ))
        (Fin.append (eP p - eP q) (0 : Fin n → ℝ))| ≤
      baseMass K (t * (1 + 1 / (200 * k))) * ((k : ℝ) * (δ / t) *
        ((t * (1 + 1 / (200 * k))) ^ 2 / (2 * ρ) *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * eucNorm v))) :=
  (abs_pair_le_int _ _).trans (h.int_EE h.hs₀ _ v hp hq (pair_hint _ _)
    (fun x y => h.toPairHyp.abs_weight_pair_le x y) (fun x y hne => h.supp x y hne))

/-- **(FE) block of `Δ`.** -/
theorem pair_FE (h : PairTilt K L aF ρ RF δ t t') (v : Fin k → ℝ) (g : Fin n → ℝ) :
    |dot ((coneMatrix k L t' - coneMatrix k K t) *ᵥ Fin.append v (0 : Fin n → ℝ))
        (Fin.append (0 : Fin k → ℝ) g)| ≤
      baseMass K (t * (1 + 1 / (200 * k))) * ((k : ℝ) * (δ / t) *
        (t * (1 + 1 / (200 * k)) / (2 * ρ) *
          (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 * (eucNorm v * eucNorm g)))) :=
  (abs_pair_le_int _ _).trans (h.int_FE h.hs₀ _ v g (pair_hint _ _)
    (fun x y => h.toPairHyp.abs_weight_pair_le x y) (fun x y hne => h.supp x y hne))

/-- The dilated base mass is at most three times the base mass. -/
lemma baseMass_s₀_le (h : PairTilt K L aF ρ RF δ t t') :
    baseMass K (t * (1 + 1 / (200 * k))) ≤ 3 * baseMass K t := by
  have hk1 := h.toPairHyp.hk1
  have hlam : (1 : ℝ) ≤ 1 + 1 / (200 * k) := by linarith only [h.hc0]
  have h1 : baseMass K (t * (1 + 1 / (200 * k))) ≤ (1 + 1 / (200 * k)) ^ k * baseMass K t := by
    rw [mul_comm t]; exact baseMass_dilate K t hlam
  have h2 : (1 + 1 / (200 * (k : ℝ))) ^ k ≤ 3 := by
    have e := one_add_mul_pow_le_exp h.hc0 zero_le_one k
    rw [mul_one, mul_one] at e
    have e2 : (k : ℝ) * (1 / (200 * k)) = 1 / 200 := by field_simp; ring
    rw [e2] at e
    have e3 := Real.abs_exp_sub_one_le (x := 1 / 200)
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]; norm_num)
    have e4 := (abs_le.mp e3).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)] at e4
    linarith only [e, e4]
  have hG0 := baseMass_nonneg K t
  calc _ ≤ _ := h1
    _ ≤ 3 * baseMass K t := mul_le_mul_of_nonneg_right h2 hG0

end PairTilt

/-- **Norm transfer:** `w_K ≤ 1.01 w_L` on `E`. -/
lemma PairHyp.ewid_le_ewid {K L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' : ℝ}
    (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) : ewid K x ≤ 101 / 100 * ewid L x := by
  have h1 : |ewid K x - ewid L x| ≤ 2 * δ * eucNorm x := by
    have := abs_cw_sub_le h.hH (Fin.append x (0 : Fin n → ℝ))
    rwa [eucNorm_append_zero] at this
  have h1' := (abs_le.mp h1).2
  have hb := h.hbase x
  have hδ := h.δ_le
  have hδρ : δ ≤ 51 / 40000 * ρ := by linarith only [hδ, h.htρ]
  have h2 : δ * eucNorm x ≤ 51 / 40000 * ρ * eucNorm x :=
    mul_le_mul_of_nonneg_right hδρ (eucNorm_nonneg x)
  have hL0 : 0 ≤ ewid L x := cw_nonneg L _
  linarith only [h1', hb, h2, hL0]

end Pair

section Change

variable {k n : ℕ}

/-- The accuracy radius is a small multiple of `t`. -/
lemma radius_le {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}
    (h : FrameHyp K aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100) :
    24 * k * Real.sqrt (n + 2) * RF ≤ 849 / 10000 * t := by
  have ht := h.ht
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hpoly2 : (n : ℝ) + 2 ≤ n * (n + 2) * (n + 4) := by
    have h1 : (1 : ℝ) ≤ n * (n + 4) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n + 2)
    linarith [show (n : ℝ) * (n + 2) * (n + 4) = (n + 2) * (n * (n + 4)) by ring]
  have hsq := Real.sqrt_le_sqrt hpoly2
  have hkτ : 0 ≤ (k : ℝ) * (2 * RF / t) := mul_nonneg hk0 h.hτ
  have hσ₃ : (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) hkτ).trans hσ
  obtain ⟨A, hA⟩ : ∃ A, A = (k : ℝ) * Real.sqrt ((n : ℝ) + 2) * RF := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (mul_nonneg hk0 (Real.sqrt_nonneg _)) h.hRF
  have heq : (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) * t =
      2 * Real.sqrt 2 * A := by rw [hA]; field_simp; ring
  have h1 : 2 * Real.sqrt 2 * A ≤ t / 100 := by
    rw [← heq]; have := mul_le_mul_of_nonneg_right hσ₃ ht.le; linarith only [this]
  have hs2 : 1414 / 1000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : 1414 / 1000 * A ≤ Real.sqrt 2 * A := mul_le_mul_of_nonneg_right hs2 hA0
  have e : 24 * (k : ℝ) * Real.sqrt ((n : ℝ) + 2) * RF = 24 * A := by rw [hA]; ring
  rw [e]; linarith only [h1, h2, ht]

/-- Pure numerics for the frame-change constant. -/
lemma change_numerics {Z G Gs σ σ₂ σ₃ q a1 a2 a2' w : ℝ}
    (hZ : 0 < Z) (hG0 : 0 ≤ G) (hG : G ≤ 4 * Z) (hGs : Gs ≤ 3 * G)
    (hσ : σ ≤ 1 / 100) (hσ₂0 : 0 ≤ σ₂) (hσ₂ : σ₂ ≤ σ) (hσ₃0 : 0 ≤ σ₃) (hσ₃ : σ₃ ≤ σ)
    (hq0 : 0 ≤ q) (hq : q ≤ 51 / 200) (ha10 : 0 ≤ a1) (ha1 : a1 ≤ 201 / 200)
    (ha20 : 0 ≤ a2) (ha2 : a2 ≤ 87 / 1000) (ha2'0 : 0 ≤ a2') (ha2' : a2' ≤ 87 / 1000)
    (hw : 0 ≤ w) :
    0 < (Z - G * σ) - G * σ₃ * q * (a2 * q) - (Z + G * σ₂) * q ^ 2 - a2' * q * (G * σ₃ * q) ∧
      Gs * w * (a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q)) ≤
        15 * w * ((Z - G * σ) - G * σ₃ * q * (a2 * q) - (Z + G * σ₂) * q ^ 2 -
          a2' * q * (G * σ₃ * q)) := by
  have hσ0 : 0 ≤ σ := hσ₂0.trans hσ₂
  have hGσ : G * σ ≤ 4 * Z * (1 / 100) := mul_le_mul hG hσ hσ0 (by linarith only [hZ])
  have hGσ₂ : G * σ₂ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₂.trans hσ) hσ₂0 (by linarith only [hZ])
  have hGσ₃ : G * σ₃ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₃.trans hσ) hσ₃0 (by linarith only [hZ])
  have hGσ₃0 : 0 ≤ G * σ₃ := mul_nonneg hG0 hσ₃0
  have hGq : G * σ₃ * q ≤ 4 * Z * (1 / 100) * (51 / 200) :=
    mul_le_mul hGσ₃ hq hq0 (by linarith only [hZ])
  have hGq0 : 0 ≤ G * σ₃ * q := mul_nonneg hGσ₃0 hq0
  have ha2q : a2 * q ≤ 87 / 1000 * (51 / 200) := mul_le_mul ha2 hq hq0 (by norm_num)
  have ha2q0 : 0 ≤ a2 * q := mul_nonneg ha20 hq0
  have ha2'q : a2' * q ≤ 87 / 1000 * (51 / 200) := mul_le_mul ha2' hq hq0 (by norm_num)
  have ha2'q0 : 0 ≤ a2' * q := mul_nonneg ha2'0 hq0
  have hq2 : q ^ 2 ≤ (51 / 200) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have t1 : G * σ₃ * q * (a2 * q) ≤ 4 * Z * (1 / 100) * (51 / 200) * (87 / 1000 * (51 / 200)) :=
    mul_le_mul hGq ha2q ha2q0 (by linarith only [hZ])
  have t2 : (Z + G * σ₂) * q ^ 2 ≤ (104 / 100 * Z) * (51 / 200) ^ 2 :=
    mul_le_mul (by linarith only [hGσ₂]) hq2 (sq_nonneg _) (by linarith only [hZ])
  have t3 : a2' * q * (G * σ₃ * q) ≤
      87 / 1000 * (51 / 200) * (4 * Z * (1 / 100) * (51 / 200)) :=
    mul_le_mul ha2'q hGq hGq0 (by norm_num)
  have hD : 889 / 1000 * Z ≤
      (Z - G * σ) - G * σ₃ * q * (a2 * q) - (Z + G * σ₂) * q ^ 2 - a2' * q * (G * σ₃ * q) := by
    linarith only [hGσ, t1, t2, t3, hZ]
  refine ⟨by linarith only [hD, hZ], ?_⟩
  -- the numerator factor
  have ha1q : a1 * q ≤ 201 / 200 * (51 / 200) := mul_le_mul ha1 hq hq0 (by norm_num)
  have ha1q0 : 0 ≤ a1 * q := mul_nonneg ha10 hq0
  have ha1q2 : (a1 * q) ^ 2 ≤ (201 / 200 * (51 / 200)) ^ 2 := pow_le_pow_left₀ ha1q0 ha1q 2
  have u1 : a2 * (a1 * q) ^ 2 ≤ 87 / 1000 * (201 / 200 * (51 / 200)) ^ 2 :=
    mul_le_mul ha2 ha1q2 (sq_nonneg _) (by norm_num)
  have u2 : a1 * q * a2 ≤ 201 / 200 * (51 / 200) * (87 / 1000) :=
    mul_le_mul ha1q ha2 ha20 (by norm_num)
  have u3 : a1 * q * a2 * (a2 * q) ≤ 201 / 200 * (51 / 200) * (87 / 1000) *
      (87 / 1000 * (51 / 200)) :=
    mul_le_mul u2 ha2q ha2q0 (by norm_num)
  have hc : a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q) ≤ 11 / 10 := by
    linarith only [ha1, ha2, u1, u3]
  have hc0 : 0 ≤ a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q) := by
    have := mul_nonneg ha20 (sq_nonneg (a1 * q))
    have := mul_nonneg (mul_nonneg ha1q0 ha20) ha2q0
    linarith only [ha10, ha20, this, ‹0 ≤ a2 * (a1 * q) ^ 2›]
  have hGs12 : Gs ≤ 12 * Z := by linarith only [hGs, hG]
  have hN : Gs * w * (a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q)) ≤
      12 * Z * (w * (11 / 10)) := by
    rw [mul_assoc]
    exact mul_le_mul hGs12 (mul_le_mul_of_nonneg_left hc hw) (mul_nonneg hw hc0)
      (by linarith only [hZ])
  have hwD := mul_le_mul_of_nonneg_left hD hw
  linarith only [hN, hwD, mul_nonneg hZ.le hw]

set_option maxHeartbeats 2000000 in
/-- **Frame change (Lipschitz dependence of the intrinsic frame).** The frames
`specSub N(K,t) = graph T` and `specSub N(L,t') = graph T'` satisfy
`w_K((T' - T) f) ≤ 15 k δ √(26 (n+4)^3) √2 |f|`. -/
theorem frame_change {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' : ℝ}
    (hK : FrameHyp K aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hL : FrameHyp L aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hP : PairTilt K L aF ρ RF δ t t') :
    ∃ T T' : Matrix (Fin k) (Fin n) ℝ,
      specSub (coneMatrix k K t) (frameThreshold (coneMatrix k K t)) = graphSub T ∧
      specProj (coneMatrix k K t) (frameThreshold (coneMatrix k K t)) = graphProj T ∧
      specSub (coneMatrix k L t') (frameThreshold (coneMatrix k L t')) = graphSub T' ∧
      specProj (coneMatrix k L t') (frameThreshold (coneMatrix k L t')) = graphProj T' ∧
      ∀ f, ewid K ((T' - T) *ᵥ f) ≤
        15 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by
  obtain ⟨T, hTK, hRK, hSK, hPK, -, -⟩ := coneFrame_accuracy hK hσK
  obtain ⟨T', hTL, hRL, hSL, hPL, -, -⟩ := coneFrame_accuracy hL hσL
  refine ⟨T, T', hSK, hPK, hSL, hPL, ?_⟩
  obtain ⟨hFF, hEE, -, -, hFE⟩ := frame_blocks hK
  have hρ := hK.hρ
  have ht := hK.ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK.hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk1]
  have hδ := hP.hδ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hK.hn
  -- opaque constants
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = refMass K t := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = baseMass K t := ⟨_, rfl⟩
  obtain ⟨Gs, hGsd⟩ : ∃ Gs, Gs = baseMass K (t * (1 + 1 / (200 * k))) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) := ⟨_, rfl⟩
  obtain ⟨σ₂, hσ₂d⟩ : ∃ σ₂, σ₂ = (k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2) :=
    ⟨_, rfl⟩
  obtain ⟨σ₃, hσ₃d⟩ : ∃ σ₃, σ₃ = (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = t / (2 * ρ) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀d⟩ : ∃ s₀, s₀ = t * (1 + 1 / (200 * k)) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = 24 * k * Real.sqrt (n + 2) * RF := ⟨_, rfl⟩
  obtain ⟨r', hr'd⟩ : ∃ r', r' = 101 / 100 * (24 * k * Real.sqrt (n + 2) * RF') := ⟨_, rfl⟩
  -- basic facts
  have hZ : 0 < Z := by rw [hZd]; exact refMass_pos K hK.hk ht
  have hG0 : 0 ≤ G := by rw [hGd]; exact baseMass_nonneg K t
  have hG : G ≤ 4 * Z := by
    rw [hGd, hZd]
    exact baseMass_le_four_refMass K hK.hk ht (fun s lam _ hlam => baseMass_dilate K s hlam)
  have hGs0 : 0 ≤ Gs := by rw [hGsd]; exact baseMass_nonneg K _
  have hGs : Gs ≤ 3 * G := by rw [hGsd, hGd]; exact hP.baseMass_s₀_le
  have hτ := hK.hτ
  have hkτ : 0 ≤ (k : ℝ) * (2 * RF / t) := mul_nonneg hk0 hτ
  have hpoly1 : (n : ℝ) ≤ n * (n + 2) * (n + 4) := by
    have h0 : (1 : ℝ) ≤ (n + 2) * (n + 4) := by nlinarith
    have := mul_le_mul_of_nonneg_left h0 (by linarith : (0 : ℝ) ≤ n)
    linarith [show (n : ℝ) * (n + 2) * (n + 4) = n * ((n + 2) * (n + 4)) by ring]
  have hpoly2 : (n : ℝ) + 2 ≤ n * (n + 2) * (n + 4) := by
    have h1 : (1 : ℝ) ≤ n * (n + 4) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n + 2)
    linarith [show (n : ℝ) * (n + 2) * (n + 4) = (n + 2) * (n * (n + 4)) by ring]
  have hσ : σ ≤ 1 / 100 := by rw [hσd]; exact hσK
  have hσ₂0 : 0 ≤ σ₂ := by rw [hσ₂d]; exact mul_nonneg hkτ (by positivity)
  have hσ₃0 : 0 ≤ σ₃ := by rw [hσ₃d]; exact mul_nonneg hkτ (by positivity)
  have hσ₂ : σ₂ ≤ σ := by
    rw [hσ₂d, hσd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpoly1)
      (Real.sqrt_nonneg _)) hkτ
  have hσ₃ : σ₃ ≤ σ := by
    rw [hσ₃d, hσd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpoly2)
      (Real.sqrt_nonneg _)) hkτ
  have hq0 : 0 ≤ q := by rw [hqd]; exact div_nonneg ht.le (by linarith only [hρ])
  have hq1 : q ≤ 51 / 200 := by
    rw [hqd, div_le_iff₀ (by linarith only [hρ])]; linarith only [hK.htρ]
  have hc200 : (0 : ℝ) ≤ 1 / (200 * k) := by positivity
  have hc200' : 1 / (200 * (k : ℝ)) ≤ 1 / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk1]
  have hs₀0 : 0 ≤ s₀ := by rw [hs₀d]; exact mul_nonneg ht.le (by linarith only [hc200])
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hr0 : 0 ≤ r := by
    rw [hrd]; exact mul_nonneg (by positivity) hK.hRF
  have hr'0 : 0 ≤ r' := by
    rw [hr'd]; exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) hL.hRF)
  have hrt : r ≤ 849 / 10000 * t := by rw [hrd]; exact radius_le hK hσK
  have hr't : r' ≤ 87 / 1000 * t := by
    have h1 := radius_le hL hσL
    have h2 := hP.toPairHyp.t'_le
    have h3 := hP.toPairHyp.δ_le
    rw [hr'd]; linarith only [h1, h2, h3, ht]
  -- frame hypotheses of `M = N(K, t)` in Sylvester form
  have hFF' : ∀ f, (Z - G * σ) * eucNormSq f ≤ dot (blkFF (coneMatrix k K t) *ᵥ f) f := by
    intro f
    have := (abs_le.mp (hFF f)).1
    rw [← hZd, ← hGd, ← hσd] at this
    linarith only [this]
  have hEE' : ∀ v, ewid K (blkEE (coneMatrix k K t) *ᵥ v) ≤ (Z + G * σ₂) * q ^ 2 * ewid K v := by
    intro v; rw [hZd, hGd, hσ₂d, hqd]; exact hEE v
  have hFE' : ∀ v, eucNorm (blkFE (coneMatrix k K t) *ᵥ v) ≤
      G * σ₃ * q / (2 * ρ) * ewid K v := by
    intro v; rw [hGd, hσ₃d, hqd]; exact hFE v
  have hT : ∀ f, ewid K (T *ᵥ f) ≤ r * eucNorm f := fun f => by rw [hrd]; exact hTK f
  have hT' : ∀ f, ewid K (T' *ᵥ f) ≤ r' * eucNorm f := by
    intro f
    have h1 := PairHyp.ewid_le_ewid hP.toPairHyp (T' *ᵥ f)
    have h2 := hTL f
    rw [hr'd]
    calc ewid K (T' *ᵥ f) ≤ 101 / 100 * ewid L (T' *ᵥ f) := h1
      _ ≤ 101 / 100 * (24 * k * Real.sqrt (n + 2) * RF' * eucNorm f) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  -- `Δ` blocks
  set Δ := coneMatrix k L t' - coneMatrix k K t with hΔ
  have hΔEF : ∀ f, ewid K (blkEF Δ *ᵥ f) ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ * B)) * eucNorm f := by
    intro f
    obtain ⟨p, hp, q', hq', hpq⟩ := exists_ewid_eq K (blkEF Δ *ᵥ f)
    rw [← hpq, bridge_EF]
    refine (le_abs_self _).trans ((hP.pair_EF f hp hq').trans_eq ?_)
    rw [hGsd, hs₀d, hBd]; ring
  have hΔEE : ∀ v, ewid K (blkEE Δ *ᵥ v) ≤
      Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) / (2 * ρ) * ewid K v := by
    intro v
    obtain ⟨p, hp, q', hq', hpq⟩ := exists_ewid_eq K (blkEE Δ *ᵥ v)
    rw [← hpq, bridge_EE]
    have h0 := hP.pair_EE v hp hq'
    rw [← hGsd, ← hs₀d, ← hBd] at h0
    have hc : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) :=
      mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη)
        (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hρ])) hB0))
    have hv := hP.toPairHyp.eucNorm_le_ewid v
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h0
      _ = Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) * eucNorm v := by ring
      _ ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) * (ewid K v / (2 * ρ)) :=
          mul_le_mul_of_nonneg_left hv hc
      _ = _ := by ring
  have hΔFF : ∀ f, eucNorm (blkFF Δ *ᵥ f) ≤ Gs * ((k : ℝ) * (δ / t) * B) * eucNorm f := by
    intro f
    have hc : 0 ≤ Gs * ((k : ℝ) * (δ / t) * B) * eucNorm f :=
      mul_nonneg (mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη) hB0)) (eucNorm_nonneg _)
    have hsq : eucNorm (blkFF Δ *ᵥ f) ^ 2 ≤
        (Gs * ((k : ℝ) * (δ / t) * B) * eucNorm f) * eucNorm (blkFF Δ *ᵥ f) := by
      rw [eucNorm_sq, eucNormSq_eq_dot, bridge_FF]
      refine (le_abs_self _).trans ((hP.pair_FF f _).trans_eq ?_)
      rw [hGsd, hBd]; ring
    exact le_of_sq_le_mul (eucNorm_nonneg _) hc hsq
  have hΔFE : ∀ v, eucNorm (blkFE Δ *ᵥ v) ≤
      Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) / (2 * ρ) * ewid K v := by
    intro v
    have hc : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) :=
      mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη)
        (mul_nonneg (div_nonneg hs₀0 (by linarith only [hρ])) hB0))
    have hsq : eucNorm (blkFE Δ *ᵥ v) ^ 2 ≤
        (Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) * eucNorm v) *
          eucNorm (blkFE Δ *ᵥ v) := by
      rw [eucNorm_sq, eucNormSq_eq_dot, bridge_FE]
      refine (le_abs_self _).trans ((hP.pair_FE v _).trans_eq ?_)
      rw [hGsd, hs₀d, hBd]; ring
    have h1 := le_of_sq_le_mul (eucNorm_nonneg _) (mul_nonneg hc (eucNorm_nonneg _)) hsq
    have hv := hP.toPairHyp.eucNorm_le_ewid v
    calc _ ≤ _ := h1
      _ ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) * (ewid K v / (2 * ρ)) :=
          mul_le_mul_of_nonneg_left hv hc
      _ = _ := by ring
  -- numerics
  have ha1 : s₀ / t ≤ 201 / 200 := by
    rw [hs₀d, div_le_iff₀ ht]; nlinarith [hc200']
  have ha10 : 0 ≤ s₀ / t := div_nonneg hs₀0 ht.le
  have ha2 : r' / t ≤ 87 / 1000 := by rw [div_le_iff₀ ht]; linarith only [hr't]
  have ha2' : r / t ≤ 87 / 1000 := by rw [div_le_iff₀ ht]; linarith only [hrt, ht]
  obtain ⟨hpos', hnum⟩ := change_numerics (a1 := s₀ / t) (a2 := r' / t) (a2' := r / t)
    (w := (k : ℝ) * δ * B) hZ hG0 hG hGs hσ hσ₂0 hσ₂ hσ₃0 hσ₃ hq0 hq1 ha10 ha1
    (div_nonneg hr'0 ht.le) ha2 (div_nonneg hr0 ht.le) ha2'
    (mul_nonneg (mul_nonneg hk0 hδ) hB0)
  have ht0 : t ≠ 0 := ht.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hDeq : (Z - G * σ) - G * σ₃ * q / (2 * ρ) * r' - (Z + G * σ₂) * q ^ 2 -
      r * (G * σ₃ * q / (2 * ρ)) =
      (Z - G * σ) - G * σ₃ * q * (r' / t * q) - (Z + G * σ₂) * q ^ 2 -
        r / t * q * (G * σ₃ * q) := by
    rw [hqd]; field_simp
  have hNeq : Gs * ((k : ℝ) * (δ / t) * (s₀ * B)) +
      Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) / (2 * ρ) * r' +
      r' * (Gs * ((k : ℝ) * (δ / t) * B)) +
      Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) / (2 * ρ) * r' ^ 2 =
      Gs * ((k : ℝ) * δ * B) * (s₀ / t + r' / t + r' / t * (s₀ / t * q) ^ 2 +
        s₀ / t * q * (r' / t) * (r' / t * q)) := by
    rw [hqd]; field_simp; ring
  have hpos : 0 < (Z - G * σ) - G * σ₃ * q / (2 * ρ) * r' - (Z + G * σ₂) * q ^ 2 -
      r * (G * σ₃ * q / (2 * ρ)) := by rw [hDeq]; exact hpos'
  have hγ0 : 0 ≤ G * σ₃ * q / (2 * ρ) :=
    div_nonneg (mul_nonneg (mul_nonneg hG0 hσ₃0) hq0) (by linarith only [hρ])
  have hβ0 : 0 ≤ (Z + G * σ₂) * q ^ 2 :=
    mul_nonneg (by linarith only [hZ, mul_nonneg hG0 hσ₂0]) (sq_nonneg _)
  have hεΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ * B)) :=
    mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη) (mul_nonneg hs₀0 hB0))
  have hβΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ ^ 2 / (2 * ρ) * B)) / (2 * ρ) :=
    div_nonneg (mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη)
      (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith only [hρ])) hB0)))
      (by linarith only [hρ])
  have hφΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * B) :=
    mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη) hB0)
  have hγΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₀ / (2 * ρ) * B)) / (2 * ρ) :=
    div_nonneg (mul_nonneg hGs0 (mul_nonneg (mul_nonneg hk0 hP.hη)
      (mul_nonneg (div_nonneg hs₀0 (by linarith only [hρ])) hB0))) (by linarith only [hρ])
  intro f
  have hsyl := sylvester_diff_bound (ewid K) (ewid_add_le K) (ewid_smul K) hRK hRL
    hβ0 hγ0 hr0 hr'0 hεΔ0 hβΔ0 hφΔ0 hγΔ0 hFF' hEE' hFE' hT hT' hΔEF hΔEE hΔFF hΔFE hpos f
  refine hsyl.trans (mul_le_mul_of_nonneg_right ?_ (eucNorm_nonneg f))
  rw [div_le_iff₀ hpos, hNeq, hDeq, ← hBd]
  calc _ ≤ _ := hnum
    _ = _ := by ring

end Change

end ConeFramePair
end DefinableSelector
