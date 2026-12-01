import DefinableSelector.DesignChange

/-!
# DefinableSelector.RotatedFrame

The design frame for a body whose thin/fat splitting `E ⊕ F` is an arbitrary orthogonal frame,
not the coordinate splitting `ℝ^k ⊕ ℝ^n`.

The finite design `ν` is not rotation invariant, so the selector keeps its design matrix
`N_ν(K, t)` on the body itself. The analysis rotates only the Gaussian comparison: for an
orthogonal `A` taking `K`'s splitting to the coordinate one, `N(AK) = A N(K) Aᵀ` (Gaussian
rotation invariance), and the spectral subspace, projector and threshold of `A N_ν(K) Aᵀ` are the
`A`-images of those of `N_ν(K)`.

* `IsOrthMat`, `rotCC`, `cw_rotCC_mulVec`, `integral_orth`.
* `dot_coneMatrix_rot`: `⟨N(AK) a, b⟩ = ⟨N(K) Aᵀa, Aᵀb⟩`.
* `specSub_conj`, `specProj_conj`, `frameThreshold_conj`.
* `designFrame_accuracy_rot`: under the frame hypotheses on `AK`, the design frame of `K` is
  `Aᵀ (graph T)`, with the same accuracy as in the coordinate case.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace RotatedFrame

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange

section Orth

variable {m : ℕ}

/-- An orthogonal matrix. -/
def IsOrthMat (A : Matrix (Fin m) (Fin m) ℝ) : Prop := Aᵀ * A = 1 ∧ A * Aᵀ = 1

variable {A : Matrix (Fin m) (Fin m) ℝ}

lemma IsOrthMat.transpose (hA : IsOrthMat A) : IsOrthMat Aᵀ :=
  ⟨by rw [transpose_transpose]; exact hA.2, by rw [transpose_transpose]; exact hA.1⟩

lemma IsOrthMat.transpose_mulVec_mulVec (hA : IsOrthMat A) (x : Fin m → ℝ) :
    Aᵀ *ᵥ (A *ᵥ x) = x := by rw [mulVec_mulVec, hA.1, one_mulVec]

lemma IsOrthMat.mulVec_transpose_mulVec (hA : IsOrthMat A) (x : Fin m → ℝ) :
    A *ᵥ (Aᵀ *ᵥ x) = x := by rw [mulVec_mulVec, hA.2, one_mulVec]

lemma IsOrthMat.dot_mulVec (hA : IsOrthMat A) (x y : Fin m → ℝ) :
    dot (A *ᵥ x) (A *ᵥ y) = dot x y := by
  rw [dot_mulVec_left, hA.transpose_mulVec_mulVec]

lemma IsOrthMat.eucNormSq_mulVec (hA : IsOrthMat A) (x : Fin m → ℝ) :
    eucNormSq (A *ᵥ x) = eucNormSq x := by
  rw [eucNormSq_eq_dot, eucNormSq_eq_dot, hA.dot_mulVec]

lemma IsOrthMat.eucNorm_mulVec (hA : IsOrthMat A) (x : Fin m → ℝ) :
    eucNorm (A *ᵥ x) = eucNorm x := by
  unfold eucNorm; rw [hA.eucNormSq_mulVec]

/-- The orthogonal equivalence of an orthogonal matrix. -/
noncomputable def orthEquiv (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsOrthMat A) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' Aᵀ)
    (LinearMap.ext fun x => by
      show A *ᵥ (Aᵀ *ᵥ x) = x; exact hA.mulVec_transpose_mulVec x)
    (LinearMap.ext fun x => by
      show Aᵀ *ᵥ (A *ᵥ x) = x; exact hA.transpose_mulVec_mulVec x)

lemma orthEquiv_apply (hA : IsOrthMat A) (x : Fin m → ℝ) : orthEquiv A hA x = A *ᵥ x := rfl

lemma orthEquiv_symm_apply (hA : IsOrthMat A) (x : Fin m → ℝ) :
    (orthEquiv A hA).symm x = Aᵀ *ᵥ x := rfl

/-- The rotated body `A K`. -/
noncomputable def rotCC (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsOrthMat A) (K : CompactConvex m) :
    CompactConvex m :=
  orthImageCC (orthEquiv A hA) K

lemma mem_rotCC (hA : IsOrthMat A) (K : CompactConvex m) {p : Fin m → ℝ} :
    p ∈ (rotCC A hA K).carrier ↔ ∃ x ∈ K.carrier, A *ᵥ x = p := Iff.rfl

lemma rotCC_bound (hA : IsOrthMat A) {K : CompactConvex m} {B : ℝ}
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) : ∀ p ∈ (rotCC A hA K).carrier, eucNorm p ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  show eucNorm (A *ᵥ x) ≤ B
  rw [hA.eucNorm_mulVec]; exact hK x hx

lemma supp_rotCC (hA : IsOrthMat A) (K : CompactConvex m) (u : Fin m → ℝ) :
    supp (rotCC A hA K) u = supp K (Aᵀ *ᵥ u) :=
  supp_orthImageCC (orthEquiv A hA) (fun x => hA.eucNormSq_mulVec x) K u

lemma cw_rotCC (hA : IsOrthMat A) (K : CompactConvex m) (u : Fin m → ℝ) :
    cw (rotCC A hA K) u = cw K (Aᵀ *ᵥ u) := by
  unfold cw; rw [supp_rotCC, supp_rotCC, mulVec_neg]

lemma cw_rotCC_mulVec (hA : IsOrthMat A) (K : CompactConvex m) (z : Fin m → ℝ) :
    cw (rotCC A hA K) (A *ᵥ z) = cw K z := by
  rw [cw_rotCC, hA.transpose_mulVec_mulVec]

lemma measurePreserving_orthMat (hA : IsOrthMat A) :
    MeasurePreserving (fun z : Fin m → ℝ => A *ᵥ z) (stdGauss m) (stdGauss m) :=
  measurePreserving_orth_stdGauss (orthEquiv A hA) (fun x => hA.eucNormSq_mulVec x)

lemma integral_orth (hA : IsOrthMat A) (f : (Fin m → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f (stdGauss m)) :
    ∫ z, f (A *ᵥ z) ∂stdGauss m = ∫ z, f z ∂stdGauss m :=
  mp_integral_comp (measurePreserving_orthMat hA) hf

/-- **Gaussian rotation of the cone matrix.** -/
lemma dot_coneMatrix_rot (hA : IsOrthMat A) (s : ℕ) (K : CompactConvex m) (t : ℝ)
    (a b : Fin m → ℝ) :
    dot (coneMatrix s (rotCC A hA K) t *ᵥ a) b =
      dot (coneMatrix s K t *ᵥ (Aᵀ *ᵥ a)) (Aᵀ *ᵥ b) := by
  rw [dot_coneMatrix_mulVec, dot_coneMatrix_mulVec]
  have h := integral_orth hA
    (fun z => coneWeight s (cw (rotCC A hA K) z / t) * (dot z a * dot z b))
    ((continuous_coneWeight_cw s _ t).mul
      ((continuous_dot_left a).mul (continuous_dot_left b))).aestronglyMeasurable
  simp only at h
  rw [← h]
  congr 1; funext z
  rw [cw_rotCC_mulVec, dot_mulVec_left, dot_mulVec_left]

/-- The conjugate matrix `A M Aᵀ`. -/
lemma conj_mulVec (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (A * M * Aᵀ) *ᵥ v = A *ᵥ (M *ᵥ (Aᵀ *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]

lemma dot_conj_mulVec (M : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) :
    dot ((A * M * Aᵀ) *ᵥ a) b = dot (M *ᵥ (Aᵀ *ᵥ a)) (Aᵀ *ᵥ b) := by
  rw [conj_mulVec, dot_mulVec_left]

lemma conj_transpose {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M) : (A * M * Aᵀ)ᵀ = A * M * Aᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]

lemma conj_conj (hA : IsOrthMat A) (M : Matrix (Fin m) (Fin m) ℝ) :
    Aᵀ * (A * M * Aᵀ) * Aᵀᵀ = M := by
  rw [transpose_transpose]
  calc Aᵀ * (A * M * Aᵀ) * A = (Aᵀ * A) * M * (Aᵀ * A) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hA.1, Matrix.one_mul, Matrix.mul_one]

/-- **Spectral subspaces of a conjugate.** -/
theorem specSub_conj (hA : IsOrthMat A) (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    specSub (A * M * Aᵀ) θ = (specSub M θ).map (Matrix.toLin' A) := by
  unfold specSub
  rw [Submodule.map_iSup]
  congr 1; funext μ
  rw [Submodule.map_iSup]
  congr 1; funext _
  ext v
  rw [Submodule.mem_map, mem_ker_sub_smul_iff]
  constructor
  · intro hv
    refine ⟨Aᵀ *ᵥ v, ?_, ?_⟩
    · rw [mem_ker_sub_smul_iff]
      have h := congrArg (fun x => Aᵀ *ᵥ x) hv
      simp only at h
      rw [conj_mulVec, hA.transpose_mulVec_mulVec, mulVec_smul] at h
      exact h
    · show A *ᵥ (Aᵀ *ᵥ v) = v; exact hA.mulVec_transpose_mulVec v
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ker_sub_smul_iff] at hw
    show (A * M * Aᵀ) *ᵥ (A *ᵥ w) = μ • (A *ᵥ w)
    rw [conj_mulVec, hA.transpose_mulVec_mulVec, hw, mulVec_smul]

lemma isDotProj_conj (hA : IsOrthMat A) {W : Submodule ℝ (Fin m → ℝ)}
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : IsDotProj W P) :
    IsDotProj (W.map (Matrix.toLin' A)) (A * P * Aᵀ) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    show (A * P * Aᵀ) *ᵥ (A *ᵥ w) = A *ᵥ w
    rw [conj_mulVec, hA.transpose_mulVec_mulVec, hP.1 w hw]
  · have hz' : Aᵀ *ᵥ z ∈ dotOrth W := by
      rw [mem_dotOrth]
      intro w hw
      have := (mem_dotOrth.mp hz) (A *ᵥ w) ⟨w, hw, rfl⟩
      rw [dot_mulVec_left, transpose_transpose]; exact this
    rw [conj_mulVec, hP.2 _ hz', mulVec_zero]

/-- **Spectral projectors of a conjugate.** -/
theorem specProj_conj (hA : IsOrthMat A) (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    specProj (A * M * Aᵀ) θ = A * specProj M θ * Aᵀ := by
  have h1 := specProj_isDotProj (A * M * Aᵀ) θ
  rw [specSub_conj hA] at h1
  exact h1.unique (isDotProj_conj hA (specProj_isDotProj M θ))

/-- **The threshold of a conjugate.** -/
theorem frameThreshold_conj (hA : IsOrthMat A) (M : Matrix (Fin m) (Fin m) ℝ) :
    frameThreshold (A * M * Aᵀ) = frameThreshold M := by
  unfold frameThreshold topRayleigh
  congr 2
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Aᵀ *ᵥ z, ?_, ?_⟩
    · show eucNormSq (Aᵀ *ᵥ z) = 1
      rw [hA.transpose.eucNormSq_mulVec]; exact hz
    · show dot (M *ᵥ (Aᵀ *ᵥ z)) (Aᵀ *ᵥ z) = dot ((A * M * Aᵀ) *ᵥ z) z
      rw [dot_conj_mulVec]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨A *ᵥ z, ?_, ?_⟩
    · show eucNormSq (A *ᵥ z) = 1
      rw [hA.eucNormSq_mulVec]; exact hz
    · show dot ((A * M * Aᵀ) *ᵥ (A *ᵥ z)) (A *ᵥ z) = dot (M *ᵥ z) z
      rw [dot_conj_mulVec, hA.transpose_mulVec_mulVec]

end Orth

section Accuracy

variable {k n : ℕ}

/-- **Rotated design frame accuracy.** If `A` is orthogonal and `A K` satisfies the frame
hypotheses in coordinate position, then the design frame of `K` itself is `Aᵀ (graph T)`. -/
theorem designFrame_accuracy_rot {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤
        (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f) ∧
      specSub (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) =
        (graphSub T).map (Matrix.toLin' Aᵀ) ∧
      specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) =
        Aᵀ * graphProj T * A ∧
      474 / 1000 * refMass (rotCC A hA K) t ≤ frameThreshold (designMatrix D k K t) ∧
      frameThreshold (designMatrix D k K t) ≤ 5685 / 10000 * refMass (rotCC A hA K) t := by
  have hB := B_nonneg hK
  have ht := hF.ht
  set N := designMatrix D k K t with hN
  have hD : ∀ a b, |dot ((A * N * Aᵀ) *ᵥ a) b - dot (coneMatrix k (rotCC A hA K) t *ᵥ a) b| ≤
      designErr (k + n) R h ε k B t * (eucNorm a * eucNorm b) := by
    intro a b
    rw [dot_conj_mulVec, dot_coneMatrix_rot]
    have := abs_design_sub_le hR D k hB ht hK (Aᵀ *ᵥ a) (Aᵀ *ᵥ b)
    rwa [hA.transpose.eucNorm_mulVec, hA.transpose.eucNorm_mulVec] at this
  obtain ⟨T, hT, -, hS, hP, h1, h2, -⟩ := matFrame_accuracy (A * N * Aᵀ)
    (conj_transpose (designMatrix_symm D k K t)) (designErr_nonneg _ _ hh hε _ hB ht) hD hF hσ
    (rotCC_bound hA hK) hE
  have hθ : frameThreshold N = frameThreshold (A * N * Aᵀ) := (frameThreshold_conj hA N).symm
  refine ⟨T, hT, ?_, ?_, by rw [hθ]; exact h1, by rw [hθ]; exact h2⟩
  · rw [hθ]
    have e := specSub_conj hA.transpose (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ))
    rw [conj_conj hA] at e
    rw [e, hS]
  · rw [hθ]
    have e := specProj_conj hA.transpose (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ))
    rw [conj_conj hA] at e
    rw [e, hP, transpose_transpose]

end Accuracy

section Change

variable {k n : ℕ}

lemma specSub_of_conj {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    (N : Matrix (Fin m) (Fin m) ℝ) :
    specSub N (frameThreshold N) =
      (specSub (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ))).map (Matrix.toLin' Aᵀ) := by
  have e := specSub_conj hA.transpose (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ))
  rw [conj_conj hA, frameThreshold_conj hA] at e
  rw [frameThreshold_conj hA]; exact e

lemma specProj_of_conj {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    (N : Matrix (Fin m) (Fin m) ℝ) :
    specProj N (frameThreshold N) =
      Aᵀ * specProj (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ)) * A := by
  have e := specProj_conj hA.transpose (A * N * Aᵀ) (frameThreshold (A * N * Aᵀ))
  rw [conj_conj hA, frameThreshold_conj hA, transpose_transpose] at e
  rw [frameThreshold_conj hA]; exact e

lemma lamX_nonneg {t B τ h : ℝ} (hk : 1 ≤ k) (ht : 0 < t) (hB : 0 ≤ B) (hτ : 0 ≤ τ)
    (hh : 0 ≤ h) (R : ℕ) :
    0 ≤ lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) τ B) * h := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : (0 : ℝ) < 1 / (200 * k) := by positivity
  have h01 : t * (1 + 1 / (200 * k)) < t * (1 + 1 / (200 * k)) ^ 2 := by
    have : 0 < t * (1 + 1 / (200 * k)) * (1 / (200 * k)) := by positivity
    nlinarith
  have hs₁0 : 0 ≤ t * (1 + 1 / (200 * k)) ^ 2 := by positivity
  have hLφ : 0 ≤ lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) τ B :=
    div_nonneg (by have := mul_nonneg hs₁0 hτ; linarith) (by linarith)
  have hc0 : 0 ≤ Real.sqrt ((k + n : ℕ) : ℝ) * R := by positivity
  exact mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by linarith) hLφ) (by norm_num)))) hh

/-- **Rotated design pair bound.** -/
theorem design_pair_le_rot {R : ℕ} {h ε : ℝ} (D : GaussDesignData (k + n) R h ε)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {K L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' B s₁ c : ℝ}
    (hP : PairTilt (rotCC A hA K) (rotCC A hA L) aF ρ RF δ t t')
    (hK : ∀ p ∈ (rotCC A hA K).carrier, eucNorm p ≤ B)
    (h01 : t * (1 + 1 / (200 * k)) < s₁) (hs₁ : 0 ≤ s₁)
    (hc : c = Real.sqrt ((k + n : ℕ) : ℝ) * R) (a b : Fin (k + n) → ℝ) :
    |dot ((A * designMatrix D k L t' * Aᵀ - A * designMatrix D k K t * Aᵀ) *ᵥ a) b| ≤
      ∫ z, |majEps (rotCC A hA K) (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c z| *
          (|dot z a| * |dot z b|) ∂stdGauss (k + n) +
        (k : ℝ) * (δ / t) * lam0 c (lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B) *
          (eucNorm a * eucNorm b) * h := by
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hη := hP.hη
  set φ := majEps (rotCC A hA K) (δ / t) (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) c
    with hφ
  set G : (Fin (k + n) → ℝ) → ℝ := fun w => φ w * (|dot w a| * |dot w b|) with hG
  have hG0 : ∀ w, 0 ≤ G w := fun w =>
    mul_nonneg (majEps_nonneg hη hc0 w) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hGi : Integrable G (stdGauss (k + n)) := by
    refine (majEps_hint (K := rotCC A hA K) (s₀ := t * (1 + 1 / (200 * k))) (s₁ := s₁)
      (τ := 5 * (δ + RF) / t) hη hc0 a b).congr (Filter.Eventually.of_forall fun z => ?_)
    show |φ z| * _ = φ z * _
    rw [abs_of_nonneg (majEps_nonneg hη hc0 z)]
  have hmp := measurePreserving_orthMat hA
  have hgi : Integrable (fun z => G (A *ᵥ z)) (stdGauss (k + n)) :=
    (hmp.integrable_comp hGi.aestronglyMeasurable).mpr hGi
  have hLipS := lip_majorant (K := rotCC A hA K) (s₀ := t * (1 + 1 / (200 * k)))
    (s₁ := s₁) (τ := 5 * (δ + RF) / t) (S := {x | eucNorm x ≤ c}) (fun x hx => hx) hc0 hK h01
    hP.hτ' hs₁ hη a b
  have hLip : LipOnCube R ((k : ℝ) * (δ / t) *
      lam0 c (lipPhi (t * (1 + 1 / (200 * k))) s₁ (5 * (δ + RF) / t) B) *
        (eucNorm a * eucNorm b)) (fun z => G (A *ᵥ z)) := by
    intro x hx y hy
    have hx' : A *ᵥ x ∈ {x : Fin (k + n) → ℝ | eucNorm x ≤ c} := by
      show eucNorm (A *ᵥ x) ≤ c
      rw [hA.eucNorm_mulVec, hc]; exact eucNorm_le_of_mem_cube hR0 hx
    have hy' : A *ᵥ y ∈ {x : Fin (k + n) → ℝ | eucNorm x ≤ c} := by
      show eucNorm (A *ᵥ y) ≤ c
      rw [hA.eucNorm_mulVec, hc]; exact eucNorm_le_of_mem_cube hR0 hy
    have := hLipS _ hx' _ hy'
    rw [← mulVec_sub, hA.eucNorm_mulVec] at this
    exact this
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
  have hup := D.hup (fun z => G (A *ᵥ z)) hgi (fun z => hG0 _) _ hL0 hLip
  -- the rotated design difference as a weighted sum
  have hsum : dot ((A * designMatrix D k L t' * Aᵀ - A * designMatrix D k K t * Aᵀ) *ᵥ a) b =
      ∑ l, (D.w l : ℝ) * (pairEps (rotCC A hA K) (rotCC A hA L) t t' (A *ᵥ zR D l) *
        (dot (A *ᵥ zR D l) a * dot (A *ᵥ zR D l) b)) := by
    rw [sub_mulVec, dot_sub_left, dot_conj_mulVec, dot_conj_mulVec, dot_designMatrix_mulVec,
      dot_designMatrix_mulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold pairEps
    rw [cw_rotCC_mulVec, cw_rotCC_mulVec, dot_mulVec_left A (zR D l) a,
      dot_mulVec_left A (zR D l) b]
    ring
  rw [hsum]
  have hint_eq : ∫ z, |φ z| * (|dot z a| * |dot z b|) ∂stdGauss (k + n) =
      ∫ z, G (A *ᵥ z) ∂stdGauss (k + n) := by
    rw [integral_orth hA G hGi.aestronglyMeasurable]
    congr 1; funext z; rw [hG]; dsimp only; rw [abs_of_nonneg (majEps_nonneg hη hc0 z)]
  rw [hint_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hup)
  refine Finset.sum_le_sum fun l _ => ?_
  have hw := D.hw l
  have hzl : eucNorm (fP (A *ᵥ zR D l)) ≤ c := by
    refine (FrameHyp.eucNorm_fP_le _).trans ?_
    rw [hA.eucNorm_mulVec, hc]; exact eucNorm_le_of_mem_cube hR0 (D.hz l)
  have hpe := abs_pairEps_le_majEps hP h01 hc0 (A *ᵥ zR D l) hzl
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by exact_mod_cast hw : (0 : ℝ) ≤ (D.w l : ℝ))]
  show (D.w l : ℝ) * (|pairEps (rotCC A hA K) (rotCC A hA L) t t' (A *ᵥ zR D l)| *
      (|dot (A *ᵥ zR D l) a| * |dot (A *ᵥ zR D l) b|)) ≤
    (D.w l : ℝ) * G (A *ᵥ zR D l)
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hw)
  exact mul_le_mul_of_nonneg_right hpe (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Rotated design frame change.** For one orthogonal `A` taking the common splitting of `K`
and `L` to the coordinate one, the design frames of `K` and `L` are `Aᵀ (graph T)` and
`Aᵀ (graph T')`, with `w_{AK}((T' - T) f) ≤ 16 k δ √(26 (n+4)^3) √2 |f|`. -/
theorem designFrame_change_rot {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' B B' : ℝ}
    (hK : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hL : FrameHyp (rotCC A hA L) aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : designErr (k + n) R h ε k B' t' * (1 + B' / t') ≤ refMass (rotCC A hA L) t' / 1000)
    (hP : PairTilt (rotCC A hA K) (rotCC A hA L) aF ρ RF δ t t')
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000) :
    ∃ T T' : Matrix (Fin k) (Fin n) ℝ,
      specSub (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) =
        (graphSub T).map (Matrix.toLin' Aᵀ) ∧
      specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) =
        Aᵀ * graphProj T * A ∧
      specSub (designMatrix D k L t') (frameThreshold (designMatrix D k L t')) =
        (graphSub T').map (Matrix.toLin' Aᵀ) ∧
      specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')) =
        Aᵀ * graphProj T' * A ∧
      ∀ f, ewid (rotCC A hA K) ((T' - T) *ᵥ f) ≤
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by
  have hBK := B_nonneg hKB
  have hBL := B_nonneg hLB
  have hDK : ∀ a b, |dot ((A * designMatrix D k K t * Aᵀ) *ᵥ a) b -
      dot (coneMatrix k (rotCC A hA K) t *ᵥ a) b| ≤
        designErr (k + n) R h ε k B t * (eucNorm a * eucNorm b) := by
    intro a b
    rw [dot_conj_mulVec, dot_coneMatrix_rot]
    have := abs_design_sub_le hR D k hBK hK.ht hKB (Aᵀ *ᵥ a) (Aᵀ *ᵥ b)
    rwa [hA.transpose.eucNorm_mulVec, hA.transpose.eucNorm_mulVec] at this
  have hDL : ∀ a b, |dot ((A * designMatrix D k L t' * Aᵀ) *ᵥ a) b -
      dot (coneMatrix k (rotCC A hA L) t' *ᵥ a) b| ≤
        designErr (k + n) R h ε k B' t' * (eucNorm a * eucNorm b) := by
    intro a b
    rw [dot_conj_mulVec, dot_coneMatrix_rot]
    have := abs_design_sub_le hR D k hBL hL.ht hLB (Aᵀ *ᵥ a) (Aᵀ *ᵥ b)
    rwa [hA.transpose.eucNorm_mulVec, hA.transpose.eucNorm_mulVec] at this
  have h01 : t * (1 + 1 / (200 * k)) < t * (1 + 1 / (200 * k)) ^ 2 := by
    have ht := hK.ht
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK.hk
    have hc : (0 : ℝ) < 1 / (200 * k) := by positivity
    have : 0 < t * (1 + 1 / (200 * k)) * (1 / (200 * k)) := by positivity
    nlinarith
  obtain ⟨T, T', hS, hPr, hS', hPr', hch⟩ := matFrame_change
    (c := Real.sqrt ((k + n : ℕ) : ℝ) * R)
    (A * designMatrix D k K t * Aᵀ) (A * designMatrix D k L t' * Aᵀ)
    (conj_transpose (designMatrix_symm D k K t)) (conj_transpose (designMatrix_symm D k L t'))
    (designErr_nonneg _ _ hh hε _ hBK hK.ht) (designErr_nonneg _ _ hh hε _ hBL hL.ht)
    hDK hDL hK hσK (rotCC_bound hA hKB) hEK hL hσL (rotCC_bound hA hLB) hEL hP
    (by positivity) (lamX_nonneg hK.hk hK.ht hBK hP.hτ' hh R)
    (fun a b => by
      have := design_pair_le_rot D hA hP (rotCC_bound hA hKB) h01
        (by have := hK.ht; positivity) rfl a b
      calc _ ≤ _ := this
        _ = _ := by ring) hΛ
  refine ⟨T, T', ?_, ?_, ?_, ?_, hch⟩
  · rw [specSub_of_conj hA, hS]
  · rw [specProj_of_conj hA, hPr]
  · rw [specSub_of_conj hA, hS']
  · rw [specProj_of_conj hA, hPr']

end Change

section Choice

lemma frac_part_le {X Y M c : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) (hY : 0 < Y) (hM : 0 < M)
    (hc : 0 < c) : X * (c / (3 * M * Y)) * M ≤ c / 3 := by
  have e : X * (c / (3 * M * Y)) * M = X / Y * (c / 3) := by field_simp; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hY).mpr hXY)

/-- **Design parameters exist.** For any target `c₀ > 0` there are a cube radius `R`, a mesh
`h > 0` and a rounding tolerance `ε > 0` making both design conditions hold. Combined with
`exists_gaussDesign`, this supplies the design of `designFrame_accuracy_rot` and
`designFrame_change_rot`. -/
theorem exists_design_choice (m s : ℕ) {B t Lφ c₀ : ℝ} (hB : 0 ≤ B) (ht : 0 < t)
    (hLφ : 0 ≤ Lφ) (hc₀ : 0 < c₀) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ h ε : ℝ, 0 < h ∧ 0 < ε ∧
      designErr m R h ε s B t * (1 + B / t) ≤ c₀ ∧
      lam0 (Real.sqrt m * R) Lφ * h * (1 + B / t) ≤ c₀ := by
  obtain ⟨M, hMd⟩ : ∃ M, M = 1 + B / t := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMd]; have := div_nonneg hB ht.le; linarith
  have hM : 0 < M := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set R : ℕ := ⌈3 * M * ((m : ℝ) * (m + 2)) / c₀⌉₊ + 1 with hRd
  have hR1 : 1 ≤ R := by rw [hRd]; omega
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRge : 3 * M * ((m : ℝ) * (m + 2)) / c₀ ≤ R := by
    rw [hRd]; push_cast
    have := Nat.le_ceil (3 * M * ((m : ℝ) * (m + 2)) / c₀); linarith
  have hR2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := by nlinarith
  -- the tail term
  have htail : (m : ℝ) * (m + 2) / (R : ℝ) ^ 2 * M ≤ c₀ / 3 := by
    have h1 : 3 * M * ((m : ℝ) * (m + 2)) ≤ c₀ * R := by
      rw [div_le_iff₀ hc₀] at hRge; linarith
    have h2 : c₀ * R ≤ c₀ * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hR2 hc₀.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the rounding term
  set ε := c₀ / (3 * M * ((m : ℝ) * (R : ℝ) ^ 2 + 1)) with hεd
  have hε : 0 < ε := by positivity
  have hεt : ε * ((m : ℝ) * (R : ℝ) ^ 2) * M ≤ c₀ / 3 := by
    have := frac_part_le (X := (m : ℝ) * (R : ℝ) ^ 2) (Y := (m : ℝ) * (R : ℝ) ^ 2 + 1)
      (by positivity) (by linarith) (by positivity) hM hc₀
    calc ε * ((m : ℝ) * (R : ℝ) ^ 2) * M = (m : ℝ) * (R : ℝ) ^ 2 *
          (c₀ / (3 * M * ((m : ℝ) * (R : ℝ) ^ 2 + 1))) * M := by rw [hεd]; ring
      _ ≤ c₀ / 3 := this
  -- the mesh term
  obtain ⟨P, hPd⟩ : ∃ P, P = 2 * s * B / t * ((m : ℝ) * (R : ℝ) ^ 2) + 2 * Real.sqrt m * R :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = lam0 (Real.sqrt m * R) Lφ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hPd]; positivity
  have hQ0 : 0 ≤ Q := by
    rw [hQd]; unfold lam0
    have : 0 ≤ Real.sqrt m * R := by positivity
    positivity
  set h := c₀ / (3 * M * (P + Q + 1)) with hhd
  have hh : 0 < h := by positivity
  have hPt : P * h * M ≤ c₀ / 3 := by
    rw [hhd]; exact frac_part_le hP0 (by linarith) (by linarith) hM hc₀
  have hQt : Q * h * M ≤ c₀ / 3 := by
    rw [hhd]; exact frac_part_le hQ0 (by linarith) (by linarith) hM hc₀
  refine ⟨R, hR1, h, ε, hh, hε, ?_, ?_⟩
  · rw [← hMd]
    unfold designErr
    rw [← hPd]
    have e : (P * h + ε * ((m : ℝ) * (R : ℝ) ^ 2) + (m : ℝ) * (m + 2) / (R : ℝ) ^ 2) * M =
        P * h * M + ε * ((m : ℝ) * (R : ℝ) ^ 2) * M + (m : ℝ) * (m + 2) / (R : ℝ) ^ 2 * M := by
      ring
    rw [e]; linarith
  · rw [← hMd, ← hQd]; linarith

end Choice

end RotatedFrame
end DefinableSelector
