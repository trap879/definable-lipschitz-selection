import DefinableSelector.DesignFrame

/-!
# DefinableSelector.DesignChange

Lipschitz dependence of the rational design frame.

The design weight change `ψ(w_L(z_l)/t') - ψ(w_K(z_l)/t)` is dominated at every design point by a
nonnegative majorant `majEps` that is Lipschitz on the design cube and supported in the slightly
dilated region `{w_P(x) ≤ s₁ (1 + τ' |y|)}`. The one-sided quadrature bound `GaussDesignData.hup`
then turns the Gaussian block integrals (`ConeFramePair.PairTilt.int_*`) into design block bounds
whose additive error is still proportional to `δ`.

* `design_pair_le`: `|⟨(N_ν(L,t') - N_ν(K,t)) a, b⟩| ≤ ∫ majEps |⟨z,a⟩| |⟨z,b⟩| + k (δ/t) Λ₀ |a| |b| h`.
* `designFrame_change`: the design frames satisfy `w_K((T' - T) f) ≤ 16 k δ √(26 (n+4)^3) √2 |f|`.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace DesignChange

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame

section Lip

variable {m : ℕ}

/-- Lipschitz bound on a set. `LipOnCube R` is `LipOn (cube m R)`. -/
def LipOn (S : Set (Fin m → ℝ)) (L : ℝ) (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ L * eucNorm (x - y)

lemma lip_mul {S : Set (Fin m → ℝ)} {L₁ L₂ M₁ M₂ : ℝ} {f g : (Fin m → ℝ) → ℝ}
    (hf : LipOn S L₁ f) (hg : LipOn S L₂ g) (hM₁ : ∀ x ∈ S, |f x| ≤ M₁)
    (hM₂ : ∀ x ∈ S, |g x| ≤ M₂) (hL₁ : 0 ≤ L₁) (hM₁0 : 0 ≤ M₁) :
    LipOn S (M₁ * L₂ + M₂ * L₁) (fun z => f z * g z) := by
  intro x hx y hy
  have e : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by ring
  show |f x * g x - f y * g y| ≤ _
  rw [e]
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := hf x hx y hy
  have h2 := hg x hx y hy
  have hd := eucNorm_nonneg (x - y)
  have u1 : |f x - f y| * |g x| ≤ L₁ * eucNorm (x - y) * M₂ :=
    mul_le_mul h1 (hM₂ x hx) (abs_nonneg _) (mul_nonneg hL₁ hd)
  have u2 : |f y| * |g x - g y| ≤ M₁ * (L₂ * eucNorm (x - y)) :=
    mul_le_mul (hM₁ y hy) h2 (abs_nonneg _) hM₁0
  calc _ ≤ L₁ * eucNorm (x - y) * M₂ + M₁ * (L₂ * eucNorm (x - y)) := add_le_add u1 u2
    _ = _ := by ring

lemma lip_abs_dot {S : Set (Fin m → ℝ)} (a : Fin m → ℝ) :
    LipOn S (eucNorm a) (fun z => |dot z a|) := by
  intro x _ y _
  show |(|dot x a| - |dot y a|)| ≤ _
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← dot_sub_left, mul_comm]; exact abs_dot_le_eucNorm_mul _ _

lemma abs_eucNorm_sub_le (u v : Fin m → ℝ) : |eucNorm u - eucNorm v| ≤ eucNorm (u - v) := by
  have h1 : eucNorm u ≤ eucNorm (u - v) + eucNorm v := by
    have := eucNorm_add_le (u - v) v; rwa [sub_add_cancel] at this
  have h2 : eucNorm v ≤ eucNorm (u - v) + eucNorm u := by
    have := eucNorm_add_le (v - u) u; rw [sub_add_cancel, eucNorm_sub_rev] at this; exact this
  rw [abs_le]; constructor <;> linarith

end Lip

section Majorant

variable {k n : ℕ}

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp01 (u : ℝ) : ℝ := max (min u 1) 0

lemma clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := le_max_right _ _

lemma clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 := max_le (min_le_right _ _) zero_le_one

lemma abs_clamp01_sub (u v : ℝ) : |clamp01 u - clamp01 v| ≤ |u - v| := by
  unfold clamp01
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

lemma clamp01_eq_one {u : ℝ} (h : 1 ≤ u) : clamp01 u = 1 := by
  unfold clamp01; rw [min_eq_right h, max_eq_left zero_le_one]

lemma clamp01_eq_zero {u : ℝ} (h : u ≤ 0) : clamp01 u = 0 := by
  unfold clamp01; rw [min_eq_left (h.trans zero_le_one), max_eq_right h]

lemma continuous_clamp01 : Continuous clamp01 :=
  (continuous_id.min continuous_const).max continuous_const

/-- Lipschitz cutoff: `1` on `{w_P(x) ≤ s₀ + s₁ τ |y|}`, `0` off `{w_P(x) < s₁ (1 + τ |y|)}`. -/
noncomputable def cutoff (K : CompactConvex (k + n)) (s₀ s₁ τ : ℝ) (z : Fin (k + n) → ℝ) : ℝ :=
  clamp01 ((s₁ * (1 + τ * eucNorm (fP z)) - ewid K (eP z)) / (s₁ - s₀))

lemma cutoff_nonneg (K : CompactConvex (k + n)) (s₀ s₁ τ : ℝ) (z : Fin (k + n) → ℝ) :
    0 ≤ cutoff K s₀ s₁ τ z := clamp01_nonneg _

lemma cutoff_le_one (K : CompactConvex (k + n)) (s₀ s₁ τ : ℝ) (z : Fin (k + n) → ℝ) :
    cutoff K s₀ s₁ τ z ≤ 1 := clamp01_le_one _

lemma cutoff_eq_one {K : CompactConvex (k + n)} {s₀ s₁ τ : ℝ} (h01 : s₀ < s₁) (hτ : 0 ≤ τ)
    {x : Fin k → ℝ} {y : Fin n → ℝ} (hx : ewid K x ≤ s₀ * (1 + τ * eucNorm y)) :
    cutoff K s₀ s₁ τ (Fin.append x y) = 1 := by
  unfold cutoff; rw [eP_append, fP_append]
  apply clamp01_eq_one
  rw [le_div_iff₀ (by linarith)]
  have h1 := mul_nonneg hτ (eucNorm_nonneg y)
  have h2 : 0 ≤ (s₁ - s₀) * (τ * eucNorm y) := mul_nonneg (by linarith) h1
  linarith

lemma cutoff_supp {K : CompactConvex (k + n)} {s₀ s₁ τ : ℝ} (h01 : s₀ < s₁)
    {x : Fin k → ℝ} {y : Fin n → ℝ} (hne : cutoff K s₀ s₁ τ (Fin.append x y) ≠ 0) :
    ewid K x ≤ s₁ * (1 + τ * eucNorm y) := by
  by_contra hlt
  push_neg at hlt
  apply hne; unfold cutoff; rw [eP_append, fP_append]; apply clamp01_eq_zero
  rw [div_le_iff₀ (by linarith)]; linarith

lemma continuous_cutoff (K : CompactConvex (k + n)) (s₀ s₁ τ : ℝ) :
    Continuous (cutoff K s₀ s₁ τ) :=
  continuous_clamp01.comp
    (((continuous_const.mul (continuous_const.add (continuous_const.mul
      (continuous_eucNorm.comp continuous_fP)))).sub
        ((continuous_ewid K).comp continuous_eP)).div_const _)

lemma abs_ewid_sub_le {K : CompactConvex (k + n)} {B : ℝ} (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (u v : Fin k → ℝ) : |ewid K u - ewid K v| ≤ 2 * B * eucNorm (u - v) := by
  have h1 := ewid_add_le K v (u - v)
  have h2 := ewid_add_le K u (v - u)
  rw [add_sub_cancel] at h1 h2
  have h3 := ewid_le_two_B hK (u - v)
  have h4 := ewid_le_two_B hK (v - u)
  rw [eucNorm_sub_rev] at h4
  rw [abs_le]; constructor <;> linarith

/-- Global Lipschitz bound for the cutoff. -/
lemma abs_cutoff_sub_le {K : CompactConvex (k + n)} {B s₀ s₁ τ : ℝ}
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) (h01 : s₀ < s₁) (hτ : 0 ≤ τ) (hs₁ : 0 ≤ s₁)
    (z z' : Fin (k + n) → ℝ) :
    |cutoff K s₀ s₁ τ z - cutoff K s₀ s₁ τ z'| ≤
      (s₁ * τ + 2 * B) / (s₁ - s₀) * eucNorm (z - z') := by
  have hB := B_nonneg hK
  unfold cutoff
  refine (abs_clamp01_sub _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < s₁ - s₀), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have e : s₁ * (1 + τ * eucNorm (fP z)) - ewid K (eP z) -
      (s₁ * (1 + τ * eucNorm (fP z')) - ewid K (eP z')) =
      s₁ * τ * (eucNorm (fP z) - eucNorm (fP z')) - (ewid K (eP z) - ewid K (eP z')) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg hs₁ hτ)]
  have h1 := abs_eucNorm_sub_le (fP z) (fP z')
  have h1' : |eucNorm (fP z) - eucNorm (fP z')| ≤ eucNorm (z - z') :=
    h1.trans (FrameHyp.eucNorm_fP_le (z - z'))
  have h2 := abs_ewid_sub_le hK (eP z) (eP z')
  have h2' : |ewid K (eP z) - ewid K (eP z')| ≤ 2 * B * eucNorm (z - z') :=
    h2.trans (mul_le_mul_of_nonneg_left (FrameHyp.eucNorm_eP_le (z - z')) (by linarith))
  have h3 := mul_le_mul_of_nonneg_left h1' (mul_nonneg hs₁ hτ)
  linarith

/-- The design weight-change majorant. -/
noncomputable def majEps (K : CompactConvex (k + n)) (η s₀ s₁ τ c : ℝ) (z : Fin (k + n) → ℝ) :
    ℝ :=
  (k : ℝ) * η * (2 + 3 * min (eucNorm (fP z)) c) * cutoff K s₀ s₁ τ z

variable {K : CompactConvex (k + n)} {η s₀ s₁ τ c : ℝ}

lemma min_nonneg' {c : ℝ} (hc : 0 ≤ c) (z : Fin (k + n) → ℝ) : 0 ≤ min (eucNorm (fP z)) c :=
  le_min (eucNorm_nonneg _) hc

lemma majEps_nonneg (hη : 0 ≤ η) (hc : 0 ≤ c) (z : Fin (k + n) → ℝ) :
    0 ≤ majEps K η s₀ s₁ τ c z := by
  unfold majEps
  have := min_nonneg' hc z
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hη) (by linarith))
    (cutoff_nonneg _ _ _ _ _)

lemma majEps_le_const (hη : 0 ≤ η) (hc : 0 ≤ c) (z : Fin (k + n) → ℝ) :
    majEps K η s₀ s₁ τ c z ≤ (k : ℝ) * η * (2 + 3 * c) := by
  unfold majEps
  have h1 := min_le_right (eucNorm (fP z)) c
  have h0 := min_nonneg' hc z
  have hkη := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη
  calc _ ≤ (k : ℝ) * η * (2 + 3 * c) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hkη) (cutoff_le_one _ _ _ _ _)
          (cutoff_nonneg _ _ _ _ _) (mul_nonneg hkη (by linarith))
    _ = _ := mul_one _

lemma abs_majEps_le (hη : 0 ≤ η) (hc : 0 ≤ c) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    |majEps K η s₀ s₁ τ c (Fin.append x y)| ≤ (k : ℝ) * η * (2 + 3 * eucNorm y) := by
  rw [abs_of_nonneg (majEps_nonneg hη hc _)]
  unfold majEps
  rw [fP_append]
  have h1 := min_le_left (eucNorm y) c
  have h0 := le_min (eucNorm_nonneg y) hc
  have hkη := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη
  calc _ ≤ (k : ℝ) * η * (2 + 3 * eucNorm y) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hkη) (cutoff_le_one _ _ _ _ _)
          (cutoff_nonneg _ _ _ _ _)
          (mul_nonneg hkη (by linarith [eucNorm_nonneg y]))
    _ = _ := mul_one _

lemma majEps_supp (h01 : s₀ < s₁) (x : Fin k → ℝ) (y : Fin n → ℝ)
    (hne : majEps K η s₀ s₁ τ c (Fin.append x y) ≠ 0) : ewid K x ≤ s₁ * (1 + τ * eucNorm y) := by
  apply cutoff_supp h01 (s₀ := s₀)
  intro h0; apply hne; unfold majEps; rw [h0, mul_zero]

lemma continuous_majEps : Continuous (majEps K η s₀ s₁ τ c) :=
  (continuous_const.mul (continuous_const.add (continuous_const.mul
    ((continuous_eucNorm.comp continuous_fP).min continuous_const)))).mul
    (continuous_cutoff K s₀ s₁ τ)

lemma majEps_hint (hη : 0 ≤ η) (hc : 0 ≤ c) (a b : Fin (k + n) → ℝ) :
    Integrable (fun z => |majEps K η s₀ s₁ τ c z| * (|dot z a| * |dot z b|))
      (stdGauss (k + n)) := by
  refine integrable_of_le_eucNormSq (continuous_majEps.abs.mul
    ((continuous_dot_left a).abs.mul (continuous_dot_left b).abs))
    (C := (k : ℝ) * η * (2 + 3 * c) * (eucNorm a * eucNorm b)) fun z => ?_
  have hm0 := majEps_nonneg (K := K) (s₀ := s₀) (s₁ := s₁) (τ := τ) hη hc z
  have hm1 := majEps_le_const (K := K) (s₀ := s₀) (s₁ := s₁) (τ := τ) hη hc z
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))),
    abs_of_nonneg hm0]
  have h1 := abs_dot_le_eucNorm_mul z a
  have h2 := abs_dot_le_eucNorm_mul z b
  have hP : |dot z a| * |dot z b| ≤ eucNorm a * eucNorm b * eucNormSq z := by
    calc |dot z a| * |dot z b| ≤ (eucNorm z * eucNorm a) * (eucNorm z * eucNorm b) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
      _ = eucNorm a * eucNorm b * eucNormSq z := by rw [← eucNorm_sq]; ring
  calc _ ≤ (k : ℝ) * η * (2 + 3 * c) * (eucNorm a * eucNorm b * eucNormSq z) :=
        mul_le_mul hm1 hP (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by
          have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη; nlinarith)
    _ = _ := by ring

/-- The majorant dominates the weight change inside the radius `c`. -/
lemma abs_pairEps_le_majEps {L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' : ℝ}
    (hP : PairTilt K L aF ρ RF δ t t') (h01 : t * (1 + 1 / (200 * k)) < s₁) (hc : 0 ≤ c)
    (z : Fin (k + n) → ℝ) (hz : eucNorm (fP z) ≤ c) :
    |pairEps K L t t' z| ≤
      majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c z := by
  by_cases hne : pairEps K L t t' z = 0
  · rw [hne, abs_zero]; exact majEps_nonneg hP.hη hc z
  rw [← append_eP_fP z] at hne ⊢
  have hs := hP.supp (eP z) (fP z) hne
  unfold majEps
  rw [cutoff_eq_one h01 hP.hτ' hs, mul_one, fP_append, min_eq_left hz]
  exact hP.toPairHyp.abs_weight_pair_le (eP z) (fP z)

/-- The Lipschitz constant of the cutoff. -/
noncomputable def lipPhi (s₀ s₁ τ B : ℝ) : ℝ := (s₁ * τ + 2 * B) / (s₁ - s₀)

/-- The normalised Lipschitz constant of the majorant integrand. -/
noncomputable def lam0 (c Lφ : ℝ) : ℝ := (2 + 3 * c) * (2 * c) + c ^ 2 * ((2 + 3 * c) * Lφ + 3)

/-- Lipschitz bound, on any set of norm at most `c`, for the majorant integrand. -/
lemma lip_majorant {S : Set (Fin (k + n) → ℝ)} {B : ℝ} (hS : ∀ x ∈ S, eucNorm x ≤ c)
    (hc0 : 0 ≤ c) (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (h01 : s₀ < s₁) (hτ : 0 ≤ τ) (hs₁ : 0 ≤ s₁) (hη : 0 ≤ η) (a b : Fin (k + n) → ℝ) :
    LipOn S ((k : ℝ) * η * lam0 c (lipPhi s₀ s₁ τ B) * (eucNorm a * eucNorm b))
      (fun z => majEps K η s₀ s₁ τ c z * (|dot z a| * |dot z b|)) := by
  have hB := B_nonneg hK
  have hLφ : 0 ≤ lipPhi s₀ s₁ τ B :=
    div_nonneg (by have := mul_nonneg hs₁ hτ; linarith) (by linarith)
  have hkη := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hη
  -- first factor
  have hF1 : LipOn S (3 * ((k : ℝ) * η))
      (fun z : Fin (k + n) → ℝ => (k : ℝ) * η * (2 + 3 * min (eucNorm (fP z)) c)) := by
    intro x _ y _
    show |(k : ℝ) * η * (2 + 3 * min (eucNorm (fP x)) c) -
      (k : ℝ) * η * (2 + 3 * min (eucNorm (fP y)) c)| ≤ _
    have e : (k : ℝ) * η * (2 + 3 * min (eucNorm (fP x)) c) -
        (k : ℝ) * η * (2 + 3 * min (eucNorm (fP y)) c) =
        3 * ((k : ℝ) * η) * (min (eucNorm (fP x)) c - min (eucNorm (fP y)) c) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact (abs_eucNorm_sub_le _ _).trans (FrameHyp.eucNorm_fP_le (x - y))
  have hM1 : ∀ x ∈ S,
      |(k : ℝ) * η * (2 + 3 * min (eucNorm (fP x)) c)| ≤ (k : ℝ) * η * (2 + 3 * c) := by
    intro x _
    have h1 := min_le_right (eucNorm (fP x)) c
    have h0 := min_nonneg' hc0 x
    rw [abs_of_nonneg (mul_nonneg hkη (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hkη
  have hF2 : LipOn S (lipPhi s₀ s₁ τ B) (cutoff K s₀ s₁ τ) := fun x _ y _ =>
    abs_cutoff_sub_le hK h01 hτ hs₁ x y
  have hM2 : ∀ x ∈ S, |cutoff K s₀ s₁ τ x| ≤ 1 := fun x _ => by
    rw [abs_of_nonneg (cutoff_nonneg _ _ _ _ _)]; exact cutoff_le_one _ _ _ _ _
  have hMaj := lip_mul hF1 hF2 hM1 hM2 (by linarith) (mul_nonneg hkη (by linarith))
  -- dot factors
  have hcube : ∀ (u : Fin (k + n) → ℝ), ∀ x ∈ S, |dot x u| ≤ c * eucNorm u := by
    intro u x hx
    exact (abs_dot_le_eucNorm_mul x u).trans
      (mul_le_mul_of_nonneg_right (hS x hx) (eucNorm_nonneg _))
  have hD := lip_mul (lip_abs_dot (S := S) a) (lip_abs_dot (S := S) b)
    (fun x hx => by rw [abs_abs]; exact hcube a x hx)
    (fun x hx => by rw [abs_abs]; exact hcube b x hx) (eucNorm_nonneg _)
    (mul_nonneg hc0 (eucNorm_nonneg _))
  have hMM : ∀ x ∈ S, |majEps K η s₀ s₁ τ c x| ≤ (k : ℝ) * η * (2 + 3 * c) * 1 :=
    fun x _ => by
      rw [abs_of_nonneg (majEps_nonneg hη hc0 x), mul_one]; exact majEps_le_const hη hc0 x
  have hDD : ∀ x ∈ S, |(|dot x a| * |dot x b|)| ≤
      c * eucNorm a * (c * eucNorm b) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact mul_le_mul (hcube a x hx) (hcube b x hx) (abs_nonneg _)
      (mul_nonneg hc0 (eucNorm_nonneg _))
  have hG := lip_mul (f := majEps K η s₀ s₁ τ c) hMaj hD hMM hDD
    (by have := mul_nonneg hkη (by linarith : (0 : ℝ) ≤ 2 + 3 * c)
        have := mul_nonneg this hLφ
        nlinarith)
    (by have := mul_nonneg hkη (by linarith : (0 : ℝ) ≤ 2 + 3 * c); linarith)
  have e : (k : ℝ) * η * (2 + 3 * c) * 1 * (c * eucNorm a * eucNorm b + c * eucNorm b * eucNorm a) +
      c * eucNorm a * (c * eucNorm b) *
        ((k : ℝ) * η * (2 + 3 * c) * lipPhi s₀ s₁ τ B + 1 * (3 * ((k : ℝ) * η))) =
      (k : ℝ) * η * lam0 c (lipPhi s₀ s₁ τ B) * (eucNorm a * eucNorm b) := by
    unfold lam0; ring
  rw [e] at hG
  exact hG

/-- **Design pair bound.** -/
theorem design_pair_le {R : ℕ} {h ε : ℝ} (D : GaussDesignData (k + n) R h ε)
    {L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' B : ℝ}
    (hP : PairTilt K L aF ρ RF δ t t') (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (h01 : t * (1 + 1 / (200 * k)) < s₁) (hs₁ : 0 ≤ s₁)
    (hc : c = Real.sqrt ((k + n : ℕ) : ℝ) * R) (a b : Fin (k + n) → ℝ) :
    |dot ((designMatrix D k L t' - designMatrix D k K t) *ᵥ a) b| ≤
      ∫ z, |majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c z| *
          (|dot z a| * |dot z b|) ∂stdGauss (k + n) +
        (k : ℝ) * (δ / t) * lam0 c (lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B) *
          (eucNorm a * eucNorm b) * h := by
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hη := hP.hη
  set φ := majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c with hφ
  set g : (Fin (k + n) → ℝ) → ℝ := fun z => φ z * (|dot z a| * |dot z b|) with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    mul_nonneg (majEps_nonneg hη hc0 z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hgi : Integrable g (stdGauss (k + n)) := by
    refine (majEps_hint (K := K) (s₀ := t * (1 + 1 / (200 * k))) (s₁ := s₁)
      (τ := 5 * (δ + RF) / t) hη hc0 a b).congr (Filter.Eventually.of_forall fun z => ?_)
    show |φ z| * _ = φ z * _
    rw [abs_of_nonneg (majEps_nonneg hη hc0 z)]
  have hLip : LipOnCube R _ _ := lip_majorant (K := K) (s₀ := t * (1 + 1 / (200 * k)))
    (s₁ := s₁) (τ := 5 * (δ + RF) / t) (S := cube (k + n) R)
    (fun x hx => by rw [hc]; exact eucNorm_le_of_mem_cube hR0 hx) hc0 hK h01 hP.hτ' hs₁ hη a b
  have hL0 : 0 ≤ (k : ℝ) * (δ / t) *
      lam0 c (lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B) *
        (eucNorm a * eucNorm b) := by
    have hB := B_nonneg hK
    have hLφ : 0 ≤ lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B :=
      div_nonneg (by have := mul_nonneg hs₁ hP.hτ'; linarith) (by linarith)
    have hlam : 0 ≤ lam0 c (lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (sq_nonneg c) (add_nonneg (mul_nonneg (by linarith) hLφ) (by norm_num)))
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hη) hlam)
      (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
  have hup := D.hup g hgi hg0 _ hL0 hLip
  -- the design difference as a weighted sum
  have hsum : dot ((designMatrix D k L t' - designMatrix D k K t) *ᵥ a) b =
      ∑ l, (D.w l : ℝ) * (pairEps K L t t' (zR D l) * (dot (zR D l) a * dot (zR D l) b)) := by
    rw [sub_mulVec, dot_sub_left, dot_designMatrix_mulVec, dot_designMatrix_mulVec,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold pairEps; ring
  rw [hsum]
  have hint_eq : ∫ z, |φ z| * (|dot z a| * |dot z b|) ∂stdGauss (k + n) =
      ∫ z, g z ∂stdGauss (k + n) := by
    congr 1; funext z; rw [hg]; dsimp only; rw [abs_of_nonneg (majEps_nonneg hη hc0 z)]
  rw [hint_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hup)
  refine Finset.sum_le_sum fun l _ => ?_
  have hw := D.hw l
  have hzl : eucNorm (fP (zR D l)) ≤ c := by
    rw [hc]
    exact (FrameHyp.eucNorm_fP_le _).trans (eucNorm_le_of_mem_cube hR0 (D.hz l))
  have hpe := abs_pairEps_le_majEps hP h01 hc0 (zR D l) hzl
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by exact_mod_cast hw : (0 : ℝ) ≤ (D.w l : ℝ))]
  show (D.w l : ℝ) * (|pairEps K L t t' (zR D l)| * (|dot (zR D l) a| * |dot (zR D l) b|)) ≤
    (D.w l : ℝ) * g (fun i => (D.z l i : ℝ))
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw)
  exact mul_le_mul_of_nonneg_right hpe (mul_nonneg (abs_nonneg _) (abs_nonneg _))


/-- **Design difference blocks.** -/
theorem design_blocks (MK ML : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    {L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' B : ℝ}
    (hP : PairTilt K L aF ρ RF δ t t') (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (h01 : t * (1 + 1 / (200 * k)) < s₁) (hs₁ : 0 ≤ s₁) (hc0 : 0 ≤ c) {X : ℝ} (hX0 : 0 ≤ X)
    (hpair : ∀ a b : Fin (k + n) → ℝ, |dot ((ML - MK) *ᵥ a) b| ≤
      ∫ z, |majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c z| *
          (|dot z a| * |dot z b|) ∂stdGauss (k + n) +
        (k : ℝ) * (δ / t) * X * (eucNorm a * eucNorm b)) :
    (∀ f, ewid K (blkEF (ML - MK) *ᵥ f) ≤
      (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) *
        Real.sqrt 2))) + (k : ℝ) * (δ / t) * X * (2 * B)) * eucNorm f) ∧
    (∀ v, ewid K (blkEE (ML - MK) *ᵥ v) ≤
      (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) *
        (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2))) +
          (k : ℝ) * (δ / t) * X * (2 * B)) / (2 * ρ) * ewid K v) ∧
    (∀ f, eucNorm (blkFF (ML - MK) *ᵥ f) ≤
      (baseMass K s₁ * ((k : ℝ) * (δ / t) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) *
        Real.sqrt 2)) + (k : ℝ) * (δ / t) * X) * eucNorm f) ∧
    (∀ v, eucNorm (blkFE (ML - MK) *ᵥ v) ≤
      (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) *
        (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2))) + (k : ℝ) * (δ / t) * X) /
          (2 * ρ) * ewid K v) := by
  have hη := hP.hη
  have hρ := hP.hρ
  have hB := B_nonneg hK
  have hkη : 0 ≤ (k : ℝ) * (δ / t) := mul_nonneg (Nat.cast_nonneg k) hη
  have hkηX : 0 ≤ (k : ℝ) * (δ / t) * X := mul_nonneg hkη hX0
  have hGs0 := baseMass_nonneg K s₁
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  rw [← hB2]
  set Δ := ML - MK with hΔ
  have hd : ∀ p ∈ K.carrier, ∀ q ∈ K.carrier, eucNorm (eP p - eP q) ≤ 2 * B := by
    intro p hp q hq
    have e : eP p - eP q = eP (p - q) := rfl
    rw [e]
    have := (FrameHyp.eucNorm_eP_le (p - q)).trans (eucNorm_sub_le p q)
    linarith [hK p hp, hK q hq]
  refine ⟨fun f => ?_, fun v => ?_, fun f => ?_, fun v => ?_⟩
  · obtain ⟨p, hp, q', hq', hpq⟩ := exists_ewid_eq K (blkEF Δ *ᵥ f)
    rw [← hpq, bridge_EF]
    have h1 := hpair (Fin.append 0 f)
      (Fin.append (eP p - eP q') 0)
    have h2 := hP.int_EF hs₁ (majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁
      (5 * (δ + RF) / t) c) f hp hq' (majEps_hint hη hc0 _ _) (abs_majEps_le hη hc0)
      (majEps_supp h01)
    rw [eucNorm_zero_append, eucNorm_append_zero] at h1
    rw [← hB2] at h2
    have h3 : (k : ℝ) * (δ / t) * X * (eucNorm f * eucNorm (eP p - eP q')) ≤
        (k : ℝ) * (δ / t) * X * (eucNorm f * (2 * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd p hp q' hq') (eucNorm_nonneg _))
        hkηX
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h1
      _ ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ * (B2 * eucNorm f))) +
          (k : ℝ) * (δ / t) * X * (eucNorm f * (2 * B)) := add_le_add h2 h3
      _ = _ := by ring
  · obtain ⟨p, hp, q', hq', hpq⟩ := exists_ewid_eq K (blkEE Δ *ᵥ v)
    rw [← hpq, bridge_EE]
    have h1 := hpair (Fin.append v 0)
      (Fin.append (eP p - eP q') 0)
    have h2 := hP.int_EE hs₁ (majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁
      (5 * (δ + RF) / t) c) v hp hq' (majEps_hint hη hc0 _ _) (abs_majEps_le hη hc0)
      (majEps_supp h01)
    rw [eucNorm_append_zero, eucNorm_append_zero] at h1
    rw [← hB2] at h2
    have h3 : (k : ℝ) * (δ / t) * X * (eucNorm v * eucNorm (eP p - eP q')) ≤
        (k : ℝ) * (δ / t) * X * (eucNorm v * (2 * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd p hp q' hq') (eucNorm_nonneg _))
        hkηX
    have hC : 0 ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * B2)) +
        (k : ℝ) * (δ / t) * X * (2 * B) :=
      add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη (mul_nonneg
        (div_nonneg (sq_nonneg _) (by linarith)) hB20))) (mul_nonneg hkηX (by linarith))
    have hv := hP.toPairHyp.eucNorm_le_ewid v
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h1
      _ ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * (B2 * eucNorm v))) +
          (k : ℝ) * (δ / t) * X * (eucNorm v * (2 * B)) := add_le_add h2 h3
      _ = (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * B2)) +
          (k : ℝ) * (δ / t) * X * (2 * B)) * eucNorm v := by ring
      _ ≤ (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * B2)) +
          (k : ℝ) * (δ / t) * X * (2 * B)) * (ewid K v / (2 * ρ)) :=
          mul_le_mul_of_nonneg_left hv hC
      _ = _ := by ring
  · have hC : 0 ≤ (baseMass K s₁ * ((k : ℝ) * (δ / t) * B2) + (k : ℝ) * (δ / t) * X) *
        eucNorm f :=
      mul_nonneg (add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη hB20)) hkηX) (eucNorm_nonneg _)
    have hsq : eucNorm (blkFF Δ *ᵥ f) ^ 2 ≤
        ((baseMass K s₁ * ((k : ℝ) * (δ / t) * B2) + (k : ℝ) * (δ / t) * X) * eucNorm f) *
          eucNorm (blkFF Δ *ᵥ f) := by
      rw [eucNorm_sq, eucNormSq_eq_dot, bridge_FF]
      have h1 := hpair (Fin.append 0 f)
        (Fin.append 0 (blkFF Δ *ᵥ f))
      have h2 := hP.int_FF (s := s₁) (majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁
        (5 * (δ + RF) / t) c) f (blkFF Δ *ᵥ f) (majEps_hint hη hc0 _ _) (abs_majEps_le hη hc0)
        (majEps_supp h01)
      rw [eucNorm_zero_append, eucNorm_zero_append] at h1
      rw [← hB2] at h2
      calc _ ≤ _ := le_abs_self _
        _ ≤ _ := h1
        _ ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (B2 * (eucNorm f * eucNorm (blkFF Δ *ᵥ f)))) +
            (k : ℝ) * (δ / t) * X * (eucNorm f * eucNorm (blkFF Δ *ᵥ f)) :=
            add_le_add h2 le_rfl
        _ = _ := by ring
    exact le_of_sq_le_mul (eucNorm_nonneg _) hC hsq
  · have hC0 : 0 ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) * B2)) +
        (k : ℝ) * (δ / t) * X :=
      add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη (mul_nonneg
        (div_nonneg hs₁ (by linarith)) hB20))) hkηX
    have hsq : eucNorm (blkFE Δ *ᵥ v) ^ 2 ≤
        ((baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) * B2)) + (k : ℝ) * (δ / t) * X) *
          eucNorm v) * eucNorm (blkFE Δ *ᵥ v) := by
      rw [eucNorm_sq, eucNormSq_eq_dot, bridge_FE]
      have h1 := hpair (Fin.append v 0)
        (Fin.append 0 (blkFE Δ *ᵥ v))
      have h2 := hP.int_FE hs₁ (majEps K (δ / t) (t * (1 + 1 / (200 * k))) s₁
        (5 * (δ + RF) / t) c) v (blkFE Δ *ᵥ v) (majEps_hint hη hc0 _ _) (abs_majEps_le hη hc0)
        (majEps_supp h01)
      rw [eucNorm_append_zero, eucNorm_zero_append] at h1
      rw [← hB2] at h2
      calc _ ≤ _ := le_abs_self _
        _ ≤ _ := h1
        _ ≤ baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) *
              (B2 * (eucNorm v * eucNorm (blkFE Δ *ᵥ v))))) +
            (k : ℝ) * (δ / t) * X * (eucNorm v * eucNorm (blkFE Δ *ᵥ v)) :=
            add_le_add h2 le_rfl
        _ = _ := by ring
    have h1 := le_of_sq_le_mul (eucNorm_nonneg _) (mul_nonneg hC0 (eucNorm_nonneg _)) hsq
    have hv := hP.toPairHyp.eucNorm_le_ewid v
    calc _ ≤ _ := h1
      _ ≤ (baseMass K s₁ * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) * B2)) + (k : ℝ) * (δ / t) * X) *
          (ewid K v / (2 * ρ)) := mul_le_mul_of_nonneg_left hv hC0
      _ = _ := by ring

end Majorant

section Change

variable {k n : ℕ}

/-- Pure numerics for the design frame-change constant. -/
lemma design_change_numerics {Z G Gs α βw γ2 q a1 a2 a2' w u : ℝ}
    (hZ : 0 < Z) (hG : G ≤ 4 * Z) (hGs : Gs ≤ 3 * G)
    (hα : 95 / 100 * Z ≤ α) (hβ : βw ≤ 75 / 1000 * Z)
    (hγ0 : 0 ≤ γ2) (hγ : γ2 ≤ 12 / 1000 * Z) (hq0 : 0 ≤ q) (hq : q ≤ 51 / 200)
    (ha10 : 0 ≤ a1) (ha1 : a1 ≤ 10101 / 10000) (ha20 : 0 ≤ a2) (ha2 : a2 ≤ 92 / 1000)
    (ha2'0 : 0 ≤ a2') (ha2' : a2' ≤ 92 / 1000) (hw : 0 ≤ w) (hu : u ≤ 21 / 10000 * Z * w) :
    0 < α - γ2 * (a2 * q) - βw - a2' * q * γ2 ∧
      Gs * w * (a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q)) + u ≤
        16 * w * (α - γ2 * (a2 * q) - βw - a2' * q * γ2) := by
  have ha2q : a2 * q ≤ 92 / 1000 * (51 / 200) := mul_le_mul ha2 hq hq0 (by norm_num)
  have ha2q0 : 0 ≤ a2 * q := mul_nonneg ha20 hq0
  have ha2'q : a2' * q ≤ 92 / 1000 * (51 / 200) := mul_le_mul ha2' hq hq0 (by norm_num)
  have ha2'q0 : 0 ≤ a2' * q := mul_nonneg ha2'0 hq0
  have t1 : γ2 * (a2 * q) ≤ 12 / 1000 * Z * (92 / 1000 * (51 / 200)) :=
    mul_le_mul hγ ha2q ha2q0 (by linarith only [hZ])
  have t3 : a2' * q * γ2 ≤ 92 / 1000 * (51 / 200) * (12 / 1000 * Z) :=
    mul_le_mul ha2'q hγ hγ0 (by norm_num)
  have hD : 874 / 1000 * Z ≤ α - γ2 * (a2 * q) - βw - a2' * q * γ2 := by
    linarith only [hα, hβ, t1, t3, hZ]
  refine ⟨by linarith only [hD, hZ], ?_⟩
  have ha1q : a1 * q ≤ 10101 / 10000 * (51 / 200) := mul_le_mul ha1 hq hq0 (by norm_num)
  have ha1q0 : 0 ≤ a1 * q := mul_nonneg ha10 hq0
  have ha1q2 : (a1 * q) ^ 2 ≤ (10101 / 10000 * (51 / 200)) ^ 2 := pow_le_pow_left₀ ha1q0 ha1q 2
  have u1 : a2 * (a1 * q) ^ 2 ≤ 92 / 1000 * (10101 / 10000 * (51 / 200)) ^ 2 :=
    mul_le_mul ha2 ha1q2 (sq_nonneg _) (by norm_num)
  have u2 : a1 * q * a2 ≤ 10101 / 10000 * (51 / 200) * (92 / 1000) :=
    mul_le_mul ha1q ha2 ha20 (by norm_num)
  have u3 : a1 * q * a2 * (a2 * q) ≤ 10101 / 10000 * (51 / 200) * (92 / 1000) *
      (92 / 1000 * (51 / 200)) :=
    mul_le_mul u2 ha2q ha2q0 (by norm_num)
  have hc : a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q) ≤ 111 / 100 := by
    linarith only [ha1, ha2, u1, u3]
  have hc0 : 0 ≤ a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q) := by
    have h1 := mul_nonneg ha20 (sq_nonneg (a1 * q))
    have h2 := mul_nonneg (mul_nonneg ha1q0 ha20) ha2q0
    linarith only [ha10, ha20, h1, h2]
  have hGs12 : Gs ≤ 12 * Z := by linarith only [hGs, hG]
  have hN : Gs * w * (a1 + a2 + a2 * (a1 * q) ^ 2 + a1 * q * a2 * (a2 * q)) ≤
      12 * Z * (w * (111 / 100)) := by
    rw [mul_assoc]
    exact mul_le_mul hGs12 (mul_le_mul_of_nonneg_left hc hw) (mul_nonneg hw hc0)
      (by linarith only [hZ])
  have hwD := mul_le_mul_of_nonneg_left hD hw
  linarith only [hN, hwD, hu, mul_nonneg hZ.le hw]

lemma one_add_pow_le {k : ℕ} : (1 + 1 / (200 * (k : ℝ))) ^ k ≤ 101 / 100 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; norm_num
  have hc0 : (0 : ℝ) ≤ 1 / (200 * k) := by positivity
  have e := one_add_mul_pow_le_exp hc0 zero_le_one k
  rw [mul_one, mul_one] at e
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e2 : (k : ℝ) * (1 / (200 * k)) = 1 / 200 := by field_simp; ring
  rw [e2] at e
  have e3 := Real.abs_exp_sub_one_le (x := 1 / 200)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]; norm_num)
  have e4 := (abs_le.mp e3).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)] at e4
  linarith only [e, e4]

lemma sqrtB_ge_one (n : ℕ) : 1 ≤ Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 := by
  have h1 : 1 ≤ Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [pow_le_pow_left₀ (by norm_num) this 3]
  have h2 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Frame change for two symmetric matrices close to the Gaussian cone matrices.** Their
frames `specSub M_K = graph T` and `specSub M_L = graph T'` satisfy
`w_K((T' - T) f) ≤ 16 k δ √(26 (n+4)^3) √2 |f|`, provided the difference `M_L - M_K` obeys the
majorant pair bound with additive constant `X`, and `X (1 + B/t) ≤ Z/1000`. -/
theorem matFrame_change {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' B B' EK EL c X : ℝ}
    (MK ML : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hMKs : MKᵀ = MK) (hMLs : MLᵀ = ML)
    (hEK0 : 0 ≤ EK) (hEL0 : 0 ≤ EL)
    (hDK : ∀ a b, |dot (MK *ᵥ a) b - dot (coneMatrix k K t *ᵥ a) b| ≤
      EK * (eucNorm a * eucNorm b))
    (hDL : ∀ a b, |dot (ML *ᵥ a) b - dot (coneMatrix k L t' *ᵥ a) b| ≤
      EL * (eucNorm a * eucNorm b))
    (hK : FrameHyp K aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : EK * (1 + B / t) ≤ refMass K t / 1000)
    (hL : FrameHyp L aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : EL * (1 + B' / t') ≤ refMass L t' / 1000)
    (hP : PairTilt K L aF ρ RF δ t t') (hc0 : 0 ≤ c) (hX0 : 0 ≤ X)
    (hpair : ∀ a b : Fin (k + n) → ℝ, |dot ((ML - MK) *ᵥ a) b| ≤
      ∫ z, |majEps K (δ / t) (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2)
          (5 * (δ + RF) / t) c z| * (|dot z a| * |dot z b|) ∂stdGauss (k + n) +
        (k : ℝ) * (δ / t) * X * (eucNorm a * eucNorm b))
    (hΛ : X * (1 + B / t) ≤ refMass K t / 1000) :
    ∃ T T' : Matrix (Fin k) (Fin n) ℝ,
      specSub (MK) (frameThreshold (MK)) = graphSub T ∧
      specProj (MK) (frameThreshold (MK)) = graphProj T ∧
      specSub (ML) (frameThreshold (ML)) = graphSub T' ∧
      specProj (ML) (frameThreshold (ML)) = graphProj T' ∧
      ∀ f, ewid K ((T' - T) *ᵥ f) ≤
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by
  obtain ⟨T, hTK, hRK, hSK, hPK, -, -, α, βw, γ, hα, hβ0, hβ1, hγ0, hγ1, hFF, hEE, hFE⟩ :=
    matFrame_accuracy MK hMKs hEK0 hDK hK hσK hKB hEK
  obtain ⟨T', hTL, hRL, hSL, hPL, -, -, -⟩ := matFrame_accuracy ML hMLs hEL0 hDL hL hσL hLB hEL
  refine ⟨T, T', hSK, hPK, hSL, hPL, ?_⟩
  have hρ := hK.hρ
  have ht := hK.ht
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK.hk
  have hk0 : (0 : ℝ) ≤ k := by linarith only [hk1]
  have hδ := hP.hδ
  have hB := B_nonneg hKB
  -- opaque constants
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = refMass K t := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = baseMass K t := ⟨_, rfl⟩
  obtain ⟨cc, hccd⟩ : ∃ cc, cc = 1 / (200 * (k : ℝ)) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀d⟩ : ∃ s₀, s₀ = t * (1 + 1 / (200 * k)) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁d⟩ : ∃ s₁, s₁ = t * (1 + 1 / (200 * k)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Gs, hGsd⟩ : ∃ Gs, Gs = baseMass K s₁ := ⟨_, rfl⟩
  obtain ⟨B2, hB2d⟩ : ∃ B2, B2 = Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = t / (2 * ρ) := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = 24 * k * Real.sqrt (n + 2) * RF + t / 200 := ⟨_, rfl⟩
  obtain ⟨r', hr'd⟩ : ∃ r', r' = 101 / 100 * (24 * k * Real.sqrt (n + 2) * RF' + t' / 200) :=
    ⟨_, rfl⟩
  rw [← hB2d]
  rw [← hZd] at hα hβ1 hγ1
  rw [← hZd] at hΛ
  rw [← hs₁d] at hpair
  -- basic facts
  have hZ : 0 < Z := by rw [hZd]; exact refMass_pos K hK.hk ht
  have hG : G ≤ 4 * Z := by
    rw [hGd, hZd]
    exact baseMass_le_four_refMass K hK.hk ht (fun s lam _ hlam => baseMass_dilate K s hlam)
  have hcc0 : 0 < cc := by rw [hccd]; positivity
  have hcc1 : cc ≤ 1 / 200 := by
    rw [hccd, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk1]
  have hs₀c : s₀ = t * (1 + cc) := by rw [hs₀d, hccd]
  have hs₁c : s₁ = t * (1 + cc) ^ 2 := by rw [hs₁d, hccd]
  have h01 : t * (1 + 1 / (200 * k)) < s₁ := by
    rw [hs₁c, ← hccd]
    have : 0 < t * (1 + cc) * cc := mul_pos (mul_pos ht (by linarith only [hcc0])) hcc0
    nlinarith
  have hs₁0 : 0 ≤ s₁ := by rw [hs₁c]; positivity
  have hGs0 : 0 ≤ Gs := by rw [hGsd]; exact baseMass_nonneg K _
  have hGs : Gs ≤ 3 * G := by
    rw [hGsd, hGd, hs₁c, mul_comm t]
    have hlam : (1 : ℝ) ≤ (1 + cc) ^ 2 := by nlinarith
    have h1 := baseMass_dilate K t hlam
    have h2 : ((1 + cc) ^ 2) ^ k ≤ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      have h3 : (1 + cc) ^ k ≤ 101 / 100 := by rw [hccd]; exact one_add_pow_le
      have h4 : 0 ≤ (1 + cc) ^ k := by positivity
      nlinarith
    calc _ ≤ _ := h1
      _ ≤ 3 * baseMass K t := mul_le_mul_of_nonneg_right h2 (baseMass_nonneg K t)
  have hB20 : 1 ≤ B2 := by rw [hB2d]; exact sqrtB_ge_one n
  have hq0 : 0 ≤ q := by rw [hqd]; exact div_nonneg ht.le (by linarith only [hρ])
  have hq1 : q ≤ 51 / 200 := by
    rw [hqd, div_le_iff₀ (by linarith only [hρ])]; linarith only [hK.htρ]
  have hrt : r ≤ 899 / 10000 * t := by
    rw [hrd]; have := radius_le hK hσK; linarith only [this]
  have hr0 : 0 ≤ r := by
    rw [hrd]; exact add_nonneg (mul_nonneg (by positivity) hK.hRF) (by linarith only [ht])
  have hr't : r' ≤ 92 / 1000 * t := by
    have h1 := radius_le hL hσL
    have h2 := hP.toPairHyp.t'_le
    have h3 := hP.toPairHyp.δ_le
    rw [hr'd]; linarith only [h1, h2, h3, ht]
  have hr'0 : 0 ≤ r' := by
    rw [hr'd]
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity) hL.hRF)
      (by linarith only [hL.ht]))
  -- Sylvester ingredients
  have hT : ∀ f, ewid K (T *ᵥ f) ≤ r * eucNorm f := fun f => by rw [hrd]; exact hTK f
  have hT' : ∀ f, ewid K (T' *ᵥ f) ≤ r' * eucNorm f := by
    intro f
    have h1 := PairHyp.ewid_le_ewid hP.toPairHyp (T' *ᵥ f)
    have h2 := hTL f
    rw [hr'd]
    calc ewid K (T' *ᵥ f) ≤ 101 / 100 * ewid L (T' *ᵥ f) := h1
      _ ≤ 101 / 100 * ((24 * k * Real.sqrt (n + 2) * RF' + t' / 200) * eucNorm f) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by ring
  obtain ⟨hΔEF, hΔEE, hΔFF, hΔFE⟩ := design_blocks MK ML hP hKB h01 hs₁0 hc0 hX0 hpair
  rw [← hGsd, ← hB2d] at hΔEF hΔEE hΔFF hΔFE
  have hkη : 0 ≤ (k : ℝ) * (δ / t) := mul_nonneg hk0 hP.hη
  have hkηX : 0 ≤ (k : ℝ) * (δ / t) * X := mul_nonneg hkη hX0
  have hB2' : 0 ≤ B2 := by linarith only [hB20]
  have hρ2 : (0 : ℝ) < 2 * ρ := by linarith only [hρ]
  have hεΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * (s₁ * B2)) + (k : ℝ) * (δ / t) * X * (2 * B) :=
    add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη (mul_nonneg hs₁0 hB2')))
      (mul_nonneg hkηX (by linarith only [hB]))
  have hβΔ0 : 0 ≤ (Gs * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * B2)) +
      (k : ℝ) * (δ / t) * X * (2 * B)) / (2 * ρ) :=
    div_nonneg (add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη (mul_nonneg
      (div_nonneg (sq_nonneg _) hρ2.le) hB2'))) (mul_nonneg hkηX (by linarith only [hB])))
      hρ2.le
  have hφΔ0 : 0 ≤ Gs * ((k : ℝ) * (δ / t) * B2) + (k : ℝ) * (δ / t) * X :=
    add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη hB2')) hkηX
  have hγΔ0 : 0 ≤ (Gs * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) * B2)) + (k : ℝ) * (δ / t) * X) /
      (2 * ρ) :=
    div_nonneg (add_nonneg (mul_nonneg hGs0 (mul_nonneg hkη (mul_nonneg
      (div_nonneg hs₁0 hρ2.le) hB2'))) hkηX) hρ2.le
  -- numerics
  have ht0 : t ≠ 0 := ht.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have ha1 : s₁ / t ≤ 10101 / 10000 := by
    rw [hs₁c, div_le_iff₀ ht]
    have h1 : (1 + cc) ^ 2 ≤ (1 + 1 / 200) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hcc0]) (by linarith only [hcc1]) 2
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    linarith only [h2, ht]
  have ha10 : 0 ≤ s₁ / t := div_nonneg hs₁0 ht.le
  have ha2 : r' / t ≤ 92 / 1000 := by rw [div_le_iff₀ ht]; linarith only [hr't]
  have ha2' : r / t ≤ 92 / 1000 := by rw [div_le_iff₀ ht]; linarith only [hrt, ht]
  -- the additive design term
  obtain ⟨u, hud⟩ : ∃ u, u = (k : ℝ) * (δ / t) * X *
      (2 * B + 2 * B * (r' / (2 * ρ)) + r' + r' * (r' / (2 * ρ))) := ⟨_, rfl⟩
  have hr'ρ : r' / (2 * ρ) ≤ 92 / 1000 * (51 / 200) := by
    have e : r' / (2 * ρ) = r' / t * q := by rw [hqd]; field_simp
    rw [e]; exact mul_le_mul ha2 hq1 hq0 (by norm_num)
  have hr'ρ0 : 0 ≤ r' / (2 * ρ) := div_nonneg hr'0 hρ2.le
  have hu : u ≤ 21 / 10000 * Z * ((k : ℝ) * δ * B2) := by
    have hbr : 2 * B + 2 * B * (r' / (2 * ρ)) + r' + r' * (r' / (2 * ρ)) ≤
        205 / 100 * (B + t) := by
      have h1 := mul_le_mul_of_nonneg_left hr'ρ (by linarith only [hB] : (0 : ℝ) ≤ 2 * B)
      have h2 := mul_le_mul hr't hr'ρ hr'ρ0 (by linarith only [ht])
      linarith only [h1, h2, hr't, hB, ht]
    have hu1 : u ≤ (k : ℝ) * (δ / t) * X * (205 / 100 * (B + t)) := by
      rw [hud]; exact mul_le_mul_of_nonneg_left hbr hkηX
    have e : (k : ℝ) * (δ / t) * X * (205 / 100 * (B + t)) =
        205 / 100 * ((k : ℝ) * δ) * (X * (1 + B / t)) := by field_simp; ring
    have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg hk0 hδ
    have hu2 : 205 / 100 * ((k : ℝ) * δ) * (X * (1 + B / t)) ≤
        205 / 100 * ((k : ℝ) * δ) * (Z / 1000) :=
      mul_le_mul_of_nonneg_left hΛ (by linarith only [hkδ])
    have hu3 : (k : ℝ) * δ * Z ≤ Z * ((k : ℝ) * δ * B2) := by
      have := mul_le_mul_of_nonneg_left hB20 (mul_nonneg hkδ hZ.le)
      linarith only [this]
    have hkδZ : 0 ≤ (k : ℝ) * δ * Z := mul_nonneg hkδ hZ.le
    rw [e] at hu1
    linarith only [hu1, hu2, hu3, hkδZ]
  obtain ⟨hpos', hnum⟩ := design_change_numerics (α := α) (βw := βw) (γ2 := γ * (2 * ρ))
    (a1 := s₁ / t) (a2 := r' / t) (a2' := r / t) (w := (k : ℝ) * δ * B2) (u := u)
    hZ hG hGs hα hβ1 (mul_nonneg hγ0 hρ2.le) hγ1 hq0 hq1 ha10 ha1
    (div_nonneg hr'0 ht.le) ha2 (div_nonneg hr0 ht.le) ha2'
    (mul_nonneg (mul_nonneg hk0 hδ) hB2') hu
  have hDeq : α - γ * r' - βw - r * γ =
      α - γ * (2 * ρ) * (r' / t * q) - βw - r / t * q * (γ * (2 * ρ)) := by
    rw [hqd]; field_simp; ring
  have hNeq : Gs * ((k : ℝ) * (δ / t) * (s₁ * B2)) + (k : ℝ) * (δ / t) * X * (2 * B) +
      (Gs * ((k : ℝ) * (δ / t) * (s₁ ^ 2 / (2 * ρ) * B2)) +
        (k : ℝ) * (δ / t) * X * (2 * B)) / (2 * ρ) * r' +
      r' * (Gs * ((k : ℝ) * (δ / t) * B2) + (k : ℝ) * (δ / t) * X) +
      (Gs * ((k : ℝ) * (δ / t) * (s₁ / (2 * ρ) * B2)) + (k : ℝ) * (δ / t) * X) / (2 * ρ) *
        r' ^ 2 =
      Gs * ((k : ℝ) * δ * B2) * (s₁ / t + r' / t + r' / t * (s₁ / t * q) ^ 2 +
        s₁ / t * q * (r' / t) * (r' / t * q)) + u := by
    rw [hqd, hud]; field_simp; ring
  have hpos : 0 < α - γ * r' - βw - r * γ := by rw [hDeq]; exact hpos'
  intro f
  have hsyl := sylvester_diff_bound (ewid K) (ewid_add_le K) (ewid_smul K) hRK hRL
    hβ0 hγ0 hr0 hr'0 hεΔ0 hβΔ0 hφΔ0 hγΔ0 hFF hEE hFE hT hT' hΔEF hΔEE hΔFF hΔFE hpos f
  refine hsyl.trans (mul_le_mul_of_nonneg_right ?_ (eucNorm_nonneg f))
  rw [div_le_iff₀ hpos, hNeq, hDeq]
  calc _ ≤ _ := hnum
    _ = _ := by ring


/-- **Design frame change.** The design frames `specSub N_ν(K,t) = graph T` and
`specSub N_ν(L,t') = graph T'` (same rational design `ν`) satisfy
`w_K((T' - T) f) ≤ 16 k δ √(26 (n+4)^3) √2 |f|`. -/
theorem designFrame_change {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε)
    {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ} {ρ ρ' RF RF' δ t t' B B' : ℝ}
    (hK : FrameHyp K aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass K t / 1000)
    (hL : FrameHyp L aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : designErr (k + n) R h ε k B' t' * (1 + B' / t') ≤ refMass L t' / 1000)
    (hP : PairTilt K L aF ρ RF δ t t')
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h * (1 + B / t) ≤ refMass K t / 1000) :
    ∃ T T' : Matrix (Fin k) (Fin n) ℝ,
      specSub (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) = graphSub T ∧
      specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) = graphProj T ∧
      specSub (designMatrix D k L t') (frameThreshold (designMatrix D k L t')) = graphSub T' ∧
      specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')) = graphProj T' ∧
      ∀ f, ewid K ((T' - T) *ᵥ f) ≤
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by
  have hX0 : 0 ≤ lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h := by
    have ht := hK.ht
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK.hk
    have hc : (0 : ℝ) < 1 / (200 * k) := by positivity
    have hB := B_nonneg hKB
    have h01 : t * (1 + 1 / (200 * k)) < t * (1 + 1 / (200 * k)) ^ 2 := by
      have : 0 < t * (1 + 1 / (200 * k)) * (1 / (200 * k)) := by positivity
      nlinarith
    have hs₁0 : 0 ≤ t * (1 + 1 / (200 * k)) ^ 2 := by positivity
    have hLφ : 0 ≤ lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2)
        (5 * (δ + RF) / t) B :=
      div_nonneg (by have := mul_nonneg hs₁0 hP.hτ'; linarith) (by linarith)
    have hc0 : 0 ≤ Real.sqrt ((k + n : ℕ) : ℝ) * R := by positivity
    exact mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by linarith) hLφ) (by norm_num)))) hh
  have h01 : t * (1 + 1 / (200 * k)) < t * (1 + 1 / (200 * k)) ^ 2 := by
    have ht := hK.ht
    have hc : (0 : ℝ) < 1 / (200 * k) := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK.hk
      positivity
    have : 0 < t * (1 + 1 / (200 * k)) * (1 / (200 * k)) := by positivity
    nlinarith
  refine matFrame_change (c := Real.sqrt ((k + n : ℕ) : ℝ) * R) (designMatrix D k K t)
    (designMatrix D k L t')
    (designMatrix_symm D k K t) (designMatrix_symm D k L t')
    (designErr_nonneg _ _ hh hε _ (B_nonneg hKB) hK.ht)
    (designErr_nonneg _ _ hh hε _ (B_nonneg hLB) hL.ht)
    (fun a b => abs_design_sub_le hR D k (B_nonneg hKB) hK.ht hKB a b)
    (fun a b => abs_design_sub_le hR D k (B_nonneg hLB) hL.ht hLB a b)
    hK hσK hKB hEK hL hσL hLB hEL hP (by positivity) hX0 (fun a b => ?_) hΛ
  have := design_pair_le D hP hKB h01 (by have := hK.ht; positivity) rfl a b
  calc _ ≤ _ := this
    _ = _ := by ring

end Change

end DesignChange
end DefinableSelector
