import DefinableSelector.GapFrameBounds

/-!
# DefinableSelector.GapFrameLipschitz

Theorem 10.4(ii), Case B, at frame level.

* `designFrame_accuracy_rot_kappa`: the rotated design frame `Aᵀ graph(T) A` with accuracy
  `w(T f) ≤ (24 k √(n+2) R_F + κ t / 200) |f|`, when the design error also satisfies
  `B E ≤ κ t Z / 1000`. Small `κ` makes the accuracy term a small multiple of `t`.
* `caseB_scale`: the Case B bound of `caseB_general`, with `θ = θ₁ δ`, is at most `δ · lipB`
  once `θ₁ δ ≤ 1`.
* `caseB_frame`: for frames `P = Aᵀ graph(T₁) A` of `K` and `P' = Aᵀ graph(T₂) A` of `L` with
  `w_{AK}((T₂ - T₁) f) ≤ c₁ δ |f|`, `|s(K) - s(L)| ≤ δ · lipB(…)`, the constants coming from
  `proj_diff_aniso`, `proj_diff_op`, `extent_bound` and `slice_thin`.
* `caseB_frame_global`: the same without `θ₁ δ ≤ 1`, with constant `lipB + D θ₁ + 1`, using
  `s(K) ∈ K` and `s(L) ∈ L` when `θ₁ δ > 1`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapFrameLipschitz

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange RotatedFrame RationalDesigns SubspaceSteiner
  SingleGapSelector GapSelectorFrame
  GapSelectorLipschitz GapFrameBounds

variable {k n : ℕ}

section Accuracy

/-- **Rotated design frame accuracy, parametric form.** -/
theorem designFrame_accuracy_rot_kappa {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hBEκ : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA K) t) / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤
        (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) * eucNorm f) ∧
      specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) =
        Aᵀ * graphProj T * A := by
  have hB := B_nonneg hK
  have ht := hF.ht
  set N := designMatrix D k K t with hN
  have hD : ∀ a b, |dot ((A * N * Aᵀ) *ᵥ a) b - dot (coneMatrix k (rotCC A hA K) t *ᵥ a) b| ≤
      designErr (k + n) R h ε k B t * (eucNorm a * eucNorm b) := by
    intro a b
    rw [dot_conj_mulVec, dot_coneMatrix_rot]
    have := abs_design_sub_le hR D k hB ht hK (Aᵀ *ᵥ a) (Aᵀ *ᵥ b)
    rwa [hA.transpose.eucNorm_mulVec, hA.transpose.eucNorm_mulVec] at this
  obtain ⟨T, hT, -, -, hP, -⟩ := matFrame_accuracy_kappa (A * N * Aᵀ)
    (conj_transpose (designMatrix_symm D k K t)) (designErr_nonneg _ _ hh hε _ hB ht) hD hF hσ
    (rotCC_bound hA hK) hE hκ0 hBEκ
  refine ⟨T, hT, ?_⟩
  rw [specProj_of_conj hA, hP]

end Accuracy

section Scale

/-- The second slice distance after scaling (`θ₁ δ ≤ 1`). -/
noncomputable def d2L (θ DS W β Cb d1 : ℝ) : ℝ :=
  1 + θ * DS + d1 + Cb + (1 + θ * DS + d1 + Cb) * W / β

/-- The Case B Lipschitz constant. -/
noncomputable def lipB (cq α θ W W' D e DS β : ℝ) : ℝ :=
  cbB cq α θ 1 W D e + θ * ((1 + e) * DS) +
    cq * (d1B θ 1 DS W' β (cbB cq α θ 1 W D e) +
      d2L θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)))

lemma lipB_nonneg {cq α θ W W' D e DS β : ℝ} (hcq : 0 ≤ cq) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e) (hDS : 0 ≤ DS) (hβ : 0 < β) :
    0 ≤ lipB cq α θ W W' D e DS β := by
  unfold lipB d2L d1B cbB; positivity

/-- **Scaling the Case B bound.** -/
theorem caseB_scale {cq α θ₁ δ W W' D e DS β : ℝ} (hcq : 0 ≤ cq) (hα : 0 ≤ α) (hθ₁ : 0 ≤ θ₁)
    (hδ : 0 ≤ δ) (hθδ : θ₁ * δ ≤ 1) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e)
    (hDS : 0 ≤ DS) (hβ : 0 < β) :
    cbB cq α (θ₁ * δ) δ W D e + θ₁ * δ * ((1 + e) * DS) +
        cq * (d1B (θ₁ * δ) δ DS W' β (cbB cq α (θ₁ * δ) δ W D e) +
          d2B (θ₁ * δ) δ DS W β (cbB cq α (θ₁ * δ) δ W D e)
            (d1B (θ₁ * δ) δ DS W' β (cbB cq α (θ₁ * δ) δ W D e))) ≤
      δ * lipB cq α θ₁ W W' D e DS β := by
  set Cb := cbB cq α θ₁ 1 W D e with hCb
  set d1 := d1B θ₁ 1 DS W' β Cb with hd1
  have hCb0 : 0 ≤ Cb := by rw [hCb]; unfold cbB; positivity
  have hd10 : 0 ≤ d1 := by rw [hd1]; unfold d1B; positivity
  have e1 : cbB cq α (θ₁ * δ) δ W D e = δ * Cb := by rw [hCb]; unfold cbB; ring
  have e2 : d1B (θ₁ * δ) δ DS W' β (δ * Cb) = δ * d1 := by rw [hd1]; unfold d1B; ring
  rw [e1, e2]
  have hu1 : θ₁ * δ * (δ * d1) ≤ δ * d1 := mul_le_of_le_one_left (by positivity) hθδ
  have hu2 : θ₁ * δ * (δ * Cb) ≤ δ * Cb := mul_le_of_le_one_left (by positivity) hθδ
  have hX : δ + θ₁ * δ * (DS + δ * d1) + δ * Cb ≤ δ * (1 + θ₁ * DS + d1 + Cb) := by
    have : θ₁ * δ * (DS + δ * d1) = δ * (θ₁ * DS) + θ₁ * δ * (δ * d1) := by ring
    rw [this]; nlinarith
  have hX0 : 0 ≤ δ + θ₁ * δ * (DS + δ * d1) + δ * Cb := by positivity
  have hXW : (δ + θ₁ * δ * (DS + δ * d1) + δ * Cb) * W / β ≤
      δ * (1 + θ₁ * DS + d1 + Cb) * W / β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX hW) hβ.le
  have h2 : d2B (θ₁ * δ) δ DS W β (δ * Cb) (δ * d1) ≤ δ * d2L θ₁ DS W β Cb d1 := by
    unfold d2B d2L
    have e3 : δ * (1 + θ₁ * DS + d1 + Cb + (1 + θ₁ * DS + d1 + Cb) * W / β) =
        δ * (1 + θ₁ * DS + d1 + Cb) + δ * (1 + θ₁ * DS + d1 + Cb) * W / β := by ring
    have e4 : θ₁ * δ * (DS + δ * d1) = δ * (θ₁ * DS) + θ₁ * δ * (δ * d1) := by ring
    rw [e3]; rw [e4] at hXW ⊢
    nlinarith
  have h3 : cq * (δ * d1 + d2B (θ₁ * δ) δ DS W β (δ * Cb) (δ * d1)) ≤
      cq * (δ * d1 + δ * d2L θ₁ DS W β Cb d1) :=
    mul_le_mul_of_nonneg_left (by linarith) hcq
  have e5 : δ * lipB cq α θ₁ W W' D e DS β =
      δ * Cb + θ₁ * δ * ((1 + e) * DS) + cq * (δ * d1 + δ * d2L θ₁ DS W β Cb d1) := by
    rw [hd1, hCb]; unfold lipB; ring
  rw [e5]; linarith

/-- The second slice distance after scaling, when `θ₁ δ ≤ ε`. -/
noncomputable def d2E (θ DS W β Cb d1 ε : ℝ) : ℝ :=
  1 + θ * DS + ε * (d1 + Cb) + (1 + θ * DS + ε * d1 + Cb) * W / β

/-- The Case B Lipschitz constant with a general tail (`C_σ`, `c_n`), for `θ₁ δ ≤ ε`. The tail
constant `C_σ` is multiplied by the larger of the two slice distances, each `1 + O(ε + θ D_S +
W/β)`, so that it does not compound across levels when these are small. -/
noncomputable def lipBT (cq Cσ cn α θ W W' D e DS β ε : ℝ) : ℝ :=
  cbB cq α θ 1 W D e + θ * (cn * DS) +
    Cσ * max (d1B θ 1 DS W' β (cbB cq α θ 1 W D e))
      (d2E θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)) ε)

lemma lipBT_nonneg {cq Cσ cn α θ W W' D e DS β ε : ℝ} (hcq : 0 ≤ cq) (hCσ : 0 ≤ Cσ)
    (hcn : 0 ≤ cn) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D)
    (he : 0 ≤ e) (hDS : 0 ≤ DS) (hβ : 0 < β) (hε : 0 ≤ ε) :
    0 ≤ lipBT cq Cσ cn α θ W W' D e DS β ε := by
  have h1 : 0 ≤ d1B θ 1 DS W' β (cbB cq α θ 1 W D e) := by unfold d1B cbB; positivity
  have h2 : 0 ≤ cbB cq α θ 1 W D e := by unfold cbB; positivity
  have h3 : 0 ≤ Cσ * max (d1B θ 1 DS W' β (cbB cq α θ 1 W D e))
      (d2E θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)) ε) :=
    mul_nonneg hCσ (le_max_of_le_left h1)
  unfold lipBT; positivity

/-- **Scaling the Case B bound, general tail** (`θ₁ δ ≤ ε`). -/
theorem caseB_scaleT {cq Cσ cn α θ₁ δ W W' D e DS β ε : ℝ} (hcq : 0 ≤ cq) (hCσ : 0 ≤ Cσ)
    (hα : 0 ≤ α) (hθ₁ : 0 ≤ θ₁)
    (hδ : 0 ≤ δ) (hθδ : θ₁ * δ ≤ ε) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e)
    (hDS : 0 ≤ DS) (hβ : 0 < β) :
    cbB cq α (θ₁ * δ) δ W D e + θ₁ * δ * (cn * DS) +
        Cσ * max (d1B (θ₁ * δ) δ DS W' β (cbB cq α (θ₁ * δ) δ W D e))
          (d2B (θ₁ * δ) δ DS W β (cbB cq α (θ₁ * δ) δ W D e)
            (d1B (θ₁ * δ) δ DS W' β (cbB cq α (θ₁ * δ) δ W D e))) ≤
      δ * lipBT cq Cσ cn α θ₁ W W' D e DS β ε := by
  set Cb := cbB cq α θ₁ 1 W D e with hCb
  set d1 := d1B θ₁ 1 DS W' β Cb with hd1
  have hCb0 : 0 ≤ Cb := by rw [hCb]; unfold cbB; positivity
  have hd10 : 0 ≤ d1 := by rw [hd1]; unfold d1B; positivity
  have e1 : cbB cq α (θ₁ * δ) δ W D e = δ * Cb := by rw [hCb]; unfold cbB; ring
  have e2 : d1B (θ₁ * δ) δ DS W' β (δ * Cb) = δ * d1 := by rw [hd1]; unfold d1B; ring
  rw [e1, e2]
  have hu1 : θ₁ * δ * (δ * d1) ≤ ε * (δ * d1) :=
    mul_le_mul_of_nonneg_right hθδ (by positivity)
  have hu2 : θ₁ * δ * (δ * Cb) ≤ ε * (δ * Cb) :=
    mul_le_mul_of_nonneg_right hθδ (by positivity)
  have hX : δ + θ₁ * δ * (DS + δ * d1) + δ * Cb ≤ δ * (1 + θ₁ * DS + ε * d1 + Cb) := by
    have : θ₁ * δ * (DS + δ * d1) = δ * (θ₁ * DS) + θ₁ * δ * (δ * d1) := by ring
    rw [this]; nlinarith
  have hX0 : 0 ≤ δ + θ₁ * δ * (DS + δ * d1) + δ * Cb := by positivity
  have hXW : (δ + θ₁ * δ * (DS + δ * d1) + δ * Cb) * W / β ≤
      δ * (1 + θ₁ * DS + ε * d1 + Cb) * W / β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hX hW) hβ.le
  have h2 : d2B (θ₁ * δ) δ DS W β (δ * Cb) (δ * d1) ≤ δ * d2E θ₁ DS W β Cb d1 ε := by
    unfold d2B d2E
    have e3 : δ * (1 + θ₁ * DS + ε * (d1 + Cb) + (1 + θ₁ * DS + ε * d1 + Cb) * W / β) =
        δ + δ * (θ₁ * DS) + ε * (δ * d1) + ε * (δ * Cb) +
          δ * (1 + θ₁ * DS + ε * d1 + Cb) * W / β := by ring
    have e4 : δ + θ₁ * δ * (DS + δ * d1) + θ₁ * δ * (δ * Cb) +
        (δ + θ₁ * δ * (DS + δ * d1) + δ * Cb) * W / β =
        δ + δ * (θ₁ * DS) + θ₁ * δ * (δ * d1) + θ₁ * δ * (δ * Cb) +
          (δ + θ₁ * δ * (DS + δ * d1) + δ * Cb) * W / β := by ring
    rw [e3, e4]; linarith
  have h3 : max (δ * d1) (d2B (θ₁ * δ) δ DS W β (δ * Cb) (δ * d1)) ≤
      δ * max d1 (d2E θ₁ DS W β Cb d1 ε) := by
    rw [mul_max_of_nonneg _ _ hδ]; exact max_le_max le_rfl h2
  have h4 := mul_le_mul_of_nonneg_left h3 hCσ
  have e5 : δ * lipBT cq Cσ cn α θ₁ W W' D e DS β ε =
      δ * Cb + θ₁ * δ * (cn * DS) + Cσ * (δ * max d1 (d2E θ₁ DS W β Cb d1 ε)) := by
    rw [hd1, hCb]; unfold lipBT; ring
  rw [e5]; linarith

end Scale

section Frame

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {η : ℝ}

/-- The anisotropic projector-difference constant (per unit `δ`). -/
noncomputable def alphaF (s r ρ RF c₁ : ℝ) : ℝ :=
  (1 + s) * c₁ + (1 + 2 * s * (1 + s)) * (c₁ / (2 * ρ)) * (2 * RF + r)

/-- The operator projector-difference constant (per unit `δ`). -/
noncomputable def thetaF (s r ρ c₁ : ℝ) : ℝ :=
  (1 + s) * (c₁ / (2 * ρ)) + (1 + 2 * s * (1 + s)) * (c₁ / (2 * ρ)) * (1 + r / (2 * ρ))

/-- The frame-level Case B constant. -/
noncomputable def lipFrame (m : ℕ) (η s r r' ρ ρ' RF RF' c₁ D DS β : ℝ) : ℝ :=
  lipB (steinerConst m + m * η) (alphaF s r ρ RF c₁) (thetaF s r ρ c₁)
    (2 * RF + accA s r ρ RF) (2 * RF' + accA s r' ρ' RF') D (2 * m * η) DS β

lemma accA_nonneg {s r ρ RF : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hρ : 0 < ρ) (hRF : 0 ≤ RF) :
    0 ≤ accA s r ρ RF := by unfold accA; positivity

/-- **Theorem 10.4(ii), Case B, frame level** (`θ₁ δ ≤ 1`). -/
theorem caseB_frame (Q : RationalDesign (k + n) η) (hη : 0 ≤ η) (hA : IsOrthMat A)
    {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ} {RF RF' ρ ρ' s r r' c₁ δ D DS β : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hRF : 0 ≤ RF) (hRF' : 0 ≤ RF') (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (hc₁ : 0 ≤ c₁)
    (hbaseK : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hbaseL : ∀ v, 2 * ρ' * eucNorm v ≤ ewid (rotCC A hA L) v)
    (hthinK : ThinF (rotCC A hA K) aF RF) (hthinL : ThinF (rotCC A hA L) aF' RF')
    {T₁ T₂ : Matrix (Fin k) (Fin n) ℝ}
    (hT1s : ∀ f, eucNorm (T₁ *ᵥ f) ≤ s * eucNorm f) (hT2s : ∀ f, eucNorm (T₂ *ᵥ f) ≤ s * eucNorm f)
    (hT1r : ∀ f, ewid (rotCC A hA K) (T₁ *ᵥ f) ≤ r * eucNorm f)
    (hT2r : ∀ f, ewid (rotCC A hA L) (T₂ *ᵥ f) ≤ r' * eucNorm f)
    (hX : ∀ f, ewid (rotCC A hA K) ((T₂ - T₁) *ᵥ f) ≤ c₁ * δ * eucNorm f)
    (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) (hθδ : thetaF s r ρ c₁ * δ ≤ 1)
    (hD : EucDiamLe K D) (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS)
    (hβ : 0 < β)
    (hneK : (sliceSet (Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) K).Nonempty)
    (hneL : (sliceSet (Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) L).Nonempty)
    (hdK : ∀ y, InPlane (1 - Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₁ * A) K) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₁ * A) K).carrier)
    (hdL : ∀ y, InPlane (1 - Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₂ * A) L) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₂ * A) L).carrier) :
    eucNorm (gapSel Q (Aᵀ * graphProj T₁ * A) K - gapSel Q (Aᵀ * graphProj T₂ * A) L) ≤
      δ * lipFrame (k + n) η s r r' ρ ρ' RF RF' c₁ D DS β := by
  obtain ⟨hPs, hPP⟩ := conj_symm_idem hA (graphProj_transpose T₁) (graphProj_mul_self T₁)
  obtain ⟨hP's, hP'P'⟩ := conj_symm_idem hA (graphProj_transpose T₂) (graphProj_mul_self T₂)
  have hxw : 0 ≤ c₁ * δ := mul_nonneg hc₁ hδ
  have hα : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ (x - y)) ≤
        alphaF s r ρ RF c₁ * δ := by
    intro x hx y hy
    have := proj_diff_aniso hA hρ hbaseK hthinK hs hr hxw hT1s hT2s hT1r hX hx hy
    have e : (1 + s) * (c₁ * δ) + (1 + 2 * s * (1 + s)) * (c₁ * δ / (2 * ρ)) * (2 * RF + r) =
        alphaF s r ρ RF c₁ * δ := by unfold alphaF; ring
    rwa [e] at this
  have hθ0 : 0 ≤ thetaF s r ρ c₁ := by unfold thetaF; positivity
  have hθ : ∀ v, eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ v) ≤
      thetaF s r ρ c₁ * δ * eucNorm v := by
    intro v
    have := proj_diff_op hA hρ hbaseK hs hr hxw hT1s hT2s hT1r hX v
    have e : (1 + s) * (c₁ * δ / (2 * ρ)) +
        (1 + 2 * s * (1 + s)) * (c₁ * δ / (2 * ρ)) * (1 + r / (2 * ρ)) =
        thetaF s r ρ c₁ * δ := by unfold thetaF; ring
    rwa [e] at this
  have hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      eucNorm ((Aᵀ * graphProj T₁ * A) *ᵥ (x - y)) ≤ 2 * RF + accA s r ρ RF :=
    fun x hx y hy => extent_bound hA hρ hbaseK hthinK hs hr hT1s hT1r hx hy
  have hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier,
      eucNorm ((Aᵀ * graphProj T₂ * A) *ᵥ (x - y)) ≤ 2 * RF' + accA s r' ρ' RF' :=
    fun x hx y hy => extent_bound hA hρ' hbaseL hthinL hs hr' hT2s hT2r hx hy
  have hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      (1 - Aᵀ * graphProj T₁ * A) *ᵥ x = (1 - Aᵀ * graphProj T₁ * A) *ᵥ y →
      eucNorm (x - y) ≤ DS :=
    fun x hx y hy hxy => (slice_thin hA hs hT1s hthinK hx hy hxy).trans hDSK
  have hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier,
      (1 - Aᵀ * graphProj T₂ * A) *ᵥ x = (1 - Aᵀ * graphProj T₂ * A) *ᵥ y →
      eucNorm (x - y) ≤ DS :=
    fun x hx y hy hxy => (slice_thin hA hs hT2s hthinL hx hy hxy).trans hDSL
  have hmain := caseB_general Q hη hPs hPP hP's hP'P' hδ hH hneK hneL hα
    (mul_nonneg hθ0 hδ) hθ hW hW' hD hDS hDS' hβ hdK hdL
  refine hmain.trans ?_
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hD0 : 0 ≤ D := by have := hD x₀ hx₀ x₀ hx₀; rw [sub_self, eucNorm_zero] at this; exact this
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hη)
  have hα0 : 0 ≤ alphaF s r ρ RF c₁ := by unfold alphaF; positivity
  have hWn : 0 ≤ 2 * RF + accA s r ρ RF := by have := accA_nonneg hs hr hρ hRF; linarith
  have hWn' : 0 ≤ 2 * RF' + accA s r' ρ' RF' := by have := accA_nonneg hs hr' hρ' hRF'; linarith
  have hDS0 : 0 ≤ DS := le_trans (by positivity) hDSK
  unfold lipFrame
  exact caseB_scale hcq hα0 hθ0 hδ hθδ hWn hWn' hD0 (by positivity) hDS0 hβ

/-- The frame-level Case B constant with a general tail. -/
noncomputable def lipFrameT (m : ℕ) (η Cσ cn s r r' ρ ρ' RF RF' c₁ D DS β ε : ℝ) : ℝ :=
  lipBT (steinerConst m + m * η) Cσ cn (alphaF s r ρ RF c₁) (thetaF s r ρ c₁)
    (2 * RF + accA s r ρ RF) (2 * RF' + accA s r' ρ' RF') D (2 * m * η) DS β ε

/-- **Theorem 10.4(ii), Case B, frame level, general tail** (`θ₁ δ ≤ ε`). -/
theorem caseB_frameT (Q : RationalDesign (k + n) η) (hη : 0 ≤ η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (Reg : CompactConvex (k + n) → Prop)
    {Cσ cn : ℝ} (hCσ : 0 ≤ Cσ)
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), σ (translateCC S a) = σ S + a)
    (hσL : ∀ (S S' : CompactConvex (k + n)) (d : ℝ), Reg S → Reg S' → 0 ≤ d →
      EucHausdorffLe S S' d → eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' →
      (∀ z ∈ S.carrier, eucNorm z ≤ D') → EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    (hA : IsOrthMat A)
    {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ} {RF RF' ρ ρ' s r r' c₁ δ D DS β ε : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hRF : 0 ≤ RF) (hRF' : 0 ≤ RF') (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (hc₁ : 0 ≤ c₁)
    (hbaseK : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hbaseL : ∀ v, 2 * ρ' * eucNorm v ≤ ewid (rotCC A hA L) v)
    (hthinK : ThinF (rotCC A hA K) aF RF) (hthinL : ThinF (rotCC A hA L) aF' RF')
    {T₁ T₂ : Matrix (Fin k) (Fin n) ℝ}
    (hT1s : ∀ f, eucNorm (T₁ *ᵥ f) ≤ s * eucNorm f) (hT2s : ∀ f, eucNorm (T₂ *ᵥ f) ≤ s * eucNorm f)
    (hT1r : ∀ f, ewid (rotCC A hA K) (T₁ *ᵥ f) ≤ r * eucNorm f)
    (hT2r : ∀ f, ewid (rotCC A hA L) (T₂ *ᵥ f) ≤ r' * eucNorm f)
    (hX : ∀ f, ewid (rotCC A hA K) ((T₂ - T₁) *ᵥ f) ≤ c₁ * δ * eucNorm f)
    (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) (hθδ : thetaF s r ρ c₁ * δ ≤ ε)
    (hD : EucDiamLe K D) (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS)
    (hβ : 0 < β)
    (hneK : (sliceSet (Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) K).Nonempty)
    (hneL : (sliceSet (Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) L).Nonempty)
    (hdK : ∀ y, InPlane (1 - Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₁ * A) K) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₁ * A) K).carrier)
    (hdL : ∀ y, InPlane (1 - Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₂ * A) L) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₂ * A) L).carrier)
    (hRegK : ∀ h, Reg (sliceCCP (Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) K h))
    (hRegL : ∀ h, Reg (sliceCCP (Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) L h)) :
    eucNorm (gapSelT Q σ (Aᵀ * graphProj T₁ * A) K - gapSelT Q σ (Aᵀ * graphProj T₂ * A) L) ≤
      δ * lipFrameT (k + n) η Cσ cn s r r' ρ ρ' RF RF' c₁ D DS β ε := by
  obtain ⟨hPs, hPP⟩ := conj_symm_idem hA (graphProj_transpose T₁) (graphProj_mul_self T₁)
  obtain ⟨hP's, hP'P'⟩ := conj_symm_idem hA (graphProj_transpose T₂) (graphProj_mul_self T₂)
  have hxw : 0 ≤ c₁ * δ := mul_nonneg hc₁ hδ
  have hα : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ (x - y)) ≤
        alphaF s r ρ RF c₁ * δ := by
    intro x hx y hy
    have := proj_diff_aniso hA hρ hbaseK hthinK hs hr hxw hT1s hT2s hT1r hX hx hy
    have e : (1 + s) * (c₁ * δ) + (1 + 2 * s * (1 + s)) * (c₁ * δ / (2 * ρ)) * (2 * RF + r) =
        alphaF s r ρ RF c₁ * δ := by unfold alphaF; ring
    rwa [e] at this
  have hθ0 : 0 ≤ thetaF s r ρ c₁ := by unfold thetaF; positivity
  have hθ : ∀ v, eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ v) ≤
      thetaF s r ρ c₁ * δ * eucNorm v := by
    intro v
    have := proj_diff_op hA hρ hbaseK hs hr hxw hT1s hT2s hT1r hX v
    have e : (1 + s) * (c₁ * δ / (2 * ρ)) +
        (1 + 2 * s * (1 + s)) * (c₁ * δ / (2 * ρ)) * (1 + r / (2 * ρ)) =
        thetaF s r ρ c₁ * δ := by unfold thetaF; ring
    rwa [e] at this
  have hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      eucNorm ((Aᵀ * graphProj T₁ * A) *ᵥ (x - y)) ≤ 2 * RF + accA s r ρ RF :=
    fun x hx y hy => extent_bound hA hρ hbaseK hthinK hs hr hT1s hT1r hx hy
  have hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier,
      eucNorm ((Aᵀ * graphProj T₂ * A) *ᵥ (x - y)) ≤ 2 * RF' + accA s r' ρ' RF' :=
    fun x hx y hy => extent_bound hA hρ' hbaseL hthinL hs hr' hT2s hT2r hx hy
  have hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier,
      (1 - Aᵀ * graphProj T₁ * A) *ᵥ x = (1 - Aᵀ * graphProj T₁ * A) *ᵥ y →
      eucNorm (x - y) ≤ DS :=
    fun x hx y hy hxy => (slice_thin hA hs hT1s hthinK hx hy hxy).trans hDSK
  have hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier,
      (1 - Aᵀ * graphProj T₂ * A) *ᵥ x = (1 - Aᵀ * graphProj T₂ * A) *ᵥ y →
      eucNorm (x - y) ≤ DS :=
    fun x hx y hy hxy => (slice_thin hA hs hT2s hthinL hx hy hxy).trans hDSL
  have hmain := caseB_generalT Q hη σ Reg hReg hσt hσL hσn hPs hPP hP's hP'P' hδ hH hneK hneL hα
    (mul_nonneg hθ0 hδ) hθ hW hW' hD hDS hDS' hβ hdK hdL hRegK hRegL
  refine hmain.trans ?_
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hD0 : 0 ≤ D := by have := hD x₀ hx₀ x₀ hx₀; rw [sub_self, eucNorm_zero] at this; exact this
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hη)
  have hα0 : 0 ≤ alphaF s r ρ RF c₁ := by unfold alphaF; positivity
  have hWn : 0 ≤ 2 * RF + accA s r ρ RF := by have := accA_nonneg hs hr hρ hRF; linarith
  have hWn' : 0 ≤ 2 * RF' + accA s r' ρ' RF' := by have := accA_nonneg hs hr' hρ' hRF'; linarith
  have hDS0 : 0 ≤ DS := le_trans (by positivity) hDSK
  unfold lipFrameT
  exact caseB_scaleT hcq hCσ hα0 hθ0 hδ hθδ hWn hWn' hD0 (by positivity) hDS0 hβ

/-- **Theorem 10.4(ii), Case B, frame level, any `δ`.** When `θ₁ δ > 1`, `s(K) ∈ K` and
`s(L) ∈ L` give `|s(K) - s(L)| ≤ D + δ ≤ (D θ₁ + 1) δ`. -/
theorem caseB_frame_global (Q : RationalDesign (k + n) η) (hη : 0 ≤ η) (hA : IsOrthMat A)
    {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ} {RF RF' ρ ρ' s r r' c₁ δ D DS β : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hRF : 0 ≤ RF) (hRF' : 0 ≤ RF') (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (hc₁ : 0 ≤ c₁)
    (hbaseK : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hbaseL : ∀ v, 2 * ρ' * eucNorm v ≤ ewid (rotCC A hA L) v)
    (hthinK : ThinF (rotCC A hA K) aF RF) (hthinL : ThinF (rotCC A hA L) aF' RF')
    {T₁ T₂ : Matrix (Fin k) (Fin n) ℝ}
    (hT1s : ∀ f, eucNorm (T₁ *ᵥ f) ≤ s * eucNorm f) (hT2s : ∀ f, eucNorm (T₂ *ᵥ f) ≤ s * eucNorm f)
    (hT1r : ∀ f, ewid (rotCC A hA K) (T₁ *ᵥ f) ≤ r * eucNorm f)
    (hT2r : ∀ f, ewid (rotCC A hA L) (T₂ *ᵥ f) ≤ r' * eucNorm f)
    (hX : ∀ f, ewid (rotCC A hA K) ((T₂ - T₁) *ᵥ f) ≤ c₁ * δ * eucNorm f)
    (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hD : EucDiamLe K D) (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS)
    (hβ : 0 < β)
    (hneK : (sliceSet (Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) K).Nonempty)
    (hneL : (sliceSet (Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) L).Nonempty)
    (hdK : ∀ y, InPlane (1 - Aᵀ * graphProj T₁ * A) (basePoint Q (Aᵀ * graphProj T₁ * A) K) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₁ * A) K) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₁ * A) K).carrier)
    (hdL : ∀ y, InPlane (1 - Aᵀ * graphProj T₂ * A) (basePoint Q (Aᵀ * graphProj T₂ * A) L) y →
      eucNorm (y - basePoint Q (Aᵀ * graphProj T₂ * A) L) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T₂ * A) L).carrier)
    (hmK : gapSel Q (Aᵀ * graphProj T₁ * A) K ∈ K.carrier)
    (hmL : gapSel Q (Aᵀ * graphProj T₂ * A) L ∈ L.carrier) :
    eucNorm (gapSel Q (Aᵀ * graphProj T₁ * A) K - gapSel Q (Aᵀ * graphProj T₂ * A) L) ≤
      δ * (lipFrame (k + n) η s r r' ρ ρ' RF RF' c₁ D DS β + D * thetaF s r ρ c₁ + 1) := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hD0 : 0 ≤ D := by have := hD x₀ hx₀ x₀ hx₀; rw [sub_self, eucNorm_zero] at this; exact this
  have hθ0 : 0 ≤ thetaF s r ρ c₁ := by unfold thetaF; positivity
  have hL0 : 0 ≤ lipFrame (k + n) η s r r' ρ ρ' RF RF' c₁ D DS β := by
    unfold lipFrame
    exact lipB_nonneg (add_nonneg (steinerConst_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hη))
      (by unfold alphaF; positivity) hθ0
      (by have := accA_nonneg hs hr hρ hRF; linarith)
      (by have := accA_nonneg hs hr' hρ' hRF'; linarith) hD0 (by positivity)
      (le_trans (by positivity) hDSK) hβ
  rcases le_or_lt (thetaF s r ρ c₁ * δ) 1 with hθδ | hθδ
  · have := caseB_frame Q hη hA hρ hρ' hRF hRF' hs hr hr' hc₁ hbaseK hbaseL hthinK hthinL
      hT1s hT2s hT1r hT2r hX hδ hH hθδ hD hDSK hDSL hβ hneK hneL hdK hdL
    have h2 : 0 ≤ δ * (D * thetaF s r ρ c₁ + 1) := by positivity
    nlinarith
  · obtain ⟨x, hx, hxd⟩ := hH.2 _ hmL
    have h1 := hD _ hmK x hx
    have htri : eucNorm (gapSel Q (Aᵀ * graphProj T₁ * A) K -
        gapSel Q (Aᵀ * graphProj T₂ * A) L) ≤ D + δ := by
      have e : gapSel Q (Aᵀ * graphProj T₁ * A) K - gapSel Q (Aᵀ * graphProj T₂ * A) L =
          (gapSel Q (Aᵀ * graphProj T₁ * A) K - x) +
            (x - gapSel Q (Aᵀ * graphProj T₂ * A) L) := by abel
      rw [e]; exact (eucNorm_add_le _ _).trans (by linarith)
    have hDθ : D ≤ D * (thetaF s r ρ c₁ * δ) := le_mul_of_one_le_right hD0 hθδ.le
    have h3 : 0 ≤ δ * lipFrame (k + n) η s r r' ρ ρ' RF RF' c₁ D DS β := mul_nonneg hδ hL0
    nlinarith

end Frame

section Transfer

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

lemma rotCC_hausdorff (hA : IsOrthMat A) {K L : CompactConvex (k + n)} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) : EucHausdorffLe (rotCC A hA K) (rotCC A hA L) δ := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hH.1 x hx
    refine ⟨A *ᵥ y, ⟨y, hy, rfl⟩, ?_⟩
    rw [orthEquiv_apply, ← mulVec_sub, hA.eucNorm_mulVec]; exact hxy
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hH.2 y hy
    refine ⟨A *ᵥ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [orthEquiv_apply, ← mulVec_sub, hA.eucNorm_mulVec]; exact hxy

lemma base_transfer {K L : CompactConvex (k + n)} {δ ρ : ℝ} (hH : EucHausdorffLe K L δ)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) (v : Fin k → ℝ) :
    2 * (ρ - δ) * eucNorm v ≤ ewid L v := by
  have h := abs_cw_sub_le hH (Fin.append v (0 : Fin n → ℝ))
  rw [eucNorm_append_zero] at h
  have h1 := hbase v
  unfold ewid at h1 ⊢
  have h2 := (abs_le.mp h).2
  have e : 2 * (ρ - δ) * eucNorm v = 2 * ρ * eucNorm v - 2 * δ * eucNorm v := by ring
  rw [e]; linarith

lemma thin_transfer {K L : CompactConvex (k + n)} {δ RF : ℝ} {aF : Fin n → ℝ}
    (hH : EucHausdorffLe K L δ) (hthin : ThinF K aF RF) : ThinF L aF (RF + δ) := by
  intro p hp
  obtain ⟨x, hx, hxp⟩ := hH.2 p hp
  have e : fP p - aF = fP (p - x) + (fP x - aF) := by
    rw [show fP (p - x) = fP p - fP x from rfl]; abel
  rw [e]
  refine (eucNorm_add_le _ _).trans ?_
  have h1 := FrameHyp.eucNorm_fP_le (k := k) (n := n) (p - x)
  rw [eucNorm_sub_rev] at h1
  have h2 := hthin x hx
  linarith

/-- **Frame transfer.** A body `δ`-close to one satisfying the frame hypotheses satisfies them
with `ρ - δ`, `R_F + δ` and any admissible scale `t'`. -/
theorem frameHyp_transfer {K L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t t' δ : ℝ}
    (hF : FrameHyp K aF ρ RF t) (hH : EucHausdorffLe K L δ) (hδ : 0 ≤ δ)
    (ht' : 0 < t') (htρ' : t' ≤ 51 / 100 * (ρ - δ))
    (hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * (RF + δ) / t')) ^ 2 ≤ 1 / 4) :
    FrameHyp L aF (ρ - δ) (RF + δ) t' where
  hk := hF.hk
  hn := hF.hn
  hρ := by linarith
  hbase := base_transfer hH hF.hbase
  hthin := thin_transfer hH hF.hthin
  hRF := by have := hF.hRF; linarith
  ht := ht'
  htρ := htρ'
  hsmall := hsm

/-- A frame projector determines its graph map. -/
lemma mulVec_eq_of_conj (hA : IsOrthMat A) {T T' : Matrix (Fin k) (Fin n) ℝ}
    (h : Aᵀ * graphProj T * A = Aᵀ * graphProj T' * A) (f : Fin n → ℝ) :
    T *ᵥ f = T' *ᵥ f := by
  have e : ∀ M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ, A * (Aᵀ * M * A) * Aᵀ = M := fun M => by
    calc A * (Aᵀ * M * A) * Aᵀ = (A * Aᵀ) * M * (A * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hA.2, Matrix.one_mul, Matrix.mul_one]
  have hM : graphProj T = graphProj T' := by
    have := congrArg (fun X => A * X * Aᵀ) h
    simp only at this
    rwa [e, e] at this
  have h1 : graphProj T' *ᵥ graphVec T f = graphVec T f := by
    rw [← hM]; exact graphProj_mulVec_of_mem (mem_graphSub.mpr ⟨f, rfl⟩)
  rw [graphProj_mulVec] at h1
  have hf := congrArg fP h1
  rw [fP_graphVec, fP_graphVec] at hf
  have he := congrArg eP h1
  rw [eP_graphVec, eP_graphVec, hf] at he
  exact he.symm

end Transfer

section Design

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {η : ℝ}

/-- **Theorem 10.4(ii), Case B, design level.** The selector frames `P_K`, `P_L` are the actual
spectral projectors of the design matrices; the change bound of `designFrame_change_rot`, the
parametric accuracy and the depth/membership facts of `gapSel_mem_frame` give
`|s(K) - s(L)| ≤ δ (lipFrame + D θ₁ + 1)` with `c₁ = 16 k √(26 (n+4)³) √2` and
`r = 24 k √(n+2) R_F + κ t / 200`. -/
theorem caseB_design {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η) (hη : 0 ≤ η)
    (hA : IsOrthMat A) {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' B B' κ s Dm DS β : ℝ}
    (hFK : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hFL : FrameHyp (rotCC A hA L) aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : designErr (k + n) R h ε k B' t' * (1 + B' / t') ≤ refMass (rotCC A hA L) t' / 1000)
    (hP : PairTilt (rotCC A hA K) (rotCC A hA L) aF ρ RF δ t t')
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hκ0 : 0 ≤ κ)
    (hBEK : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA K) t) / 1000)
    (hBEL : B' * designErr (k + n) R h ε k B' t' ≤ κ * (t' * refMass (rotCC A hA L) t') / 1000)
    (hsK : (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) / (2 * ρ) ≤ s)
    (hsL : (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) / (2 * ρ') ≤ s)
    (hH : EucHausdorffLe K L δ) (hD : EucDiamLe K Dm)
    (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS) (hβ : 0 < β)
    (hneK : (sliceSet (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K)
      K).Nonempty)
    (hneL : (sliceSet (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
      L).Nonempty)
    (hdK : ∀ y, InPlane (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K).carrier)
    (hdL : ∀ y, InPlane
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
        y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L).carrier)
    (hmK : gapSel Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K ∈
      K.carrier)
    (hmL : gapSel Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L ∈
      L.carrier) :
    eucNorm (gapSel Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K -
        gapSel Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤
      δ * (lipFrame (k + n) η s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200)
          (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) ρ ρ' RF RF'
          (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) Dm DS β +
        Dm * thetaF s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) ρ
          (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) + 1) := by
  obtain ⟨T, T', -, hPK, -, hPL, hch⟩ :=
    designFrame_change_rot hR hh hε D hA hFK hσK hKB hEK hFL hσL hLB hEL hP hΛ
  obtain ⟨T₁, hT₁w, hPK₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFK hσK hKB hEK hκ0 hBEK
  obtain ⟨T₂, hT₂w, hPL₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFL hσL hLB hEL hκ0 hBEL
  have e1 := mulVec_eq_of_conj hA (hPK₁.symm.trans hPK)
  have e2 := mulVec_eq_of_conj hA (hPL₁.symm.trans hPL)
  rw [hPK] at hneK hdK hmK ⊢
  rw [hPL] at hneL hdL hmL ⊢
  have hρ := hFK.hρ
  have hρ' := hFL.hρ
  have hr : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have := hFK.hRF; have := hFK.ht; positivity
  have hr' : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200 := by
    have := hFL.hRF; have := hFL.ht; positivity
  have hs : 0 ≤ s := le_trans (div_nonneg hr (by linarith)) hsK
  have hT1r : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) * eucNorm f := fun f => by
    rw [← e1]; exact hT₁w f
  have hT2r : ∀ f, ewid (rotCC A hA L) (T' *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) * eucNorm f := fun f => by
    rw [← e2]; exact hT₂w f
  have hT1s : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ hFK.hbase hT1r f).trans
      (mul_le_mul_of_nonneg_right hsK (eucNorm_nonneg f))
  have hT2s : ∀ f, eucNorm (T' *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ' hFL.hbase hT2r f).trans
      (mul_le_mul_of_nonneg_right hsL (eucNorm_nonneg f))
  have hX : ∀ f, ewid (rotCC A hA K) ((T' - T) *ᵥ f) ≤
      16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f := fun f => by
    have := hch f
    have e : 16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f =
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by ring
    rw [e]; exact this
  exact caseB_frame_global Q hη hA hρ hρ' hFK.hRF hFL.hRF hs hr hr' (by positivity)
    hFK.hbase hFL.hbase hFK.hthin hFL.hthin hT1s hT2s hT1r hT2r hX hP.hδ hH hD hDSK hDSL hβ
    hneK hneL hdK hdL hmK hmL

/-- **Theorem 10.4(ii), Case B, design level, small perturbation** (`θ₁ δ ≤ 1`): no `D θ₁` term.
The statement is that of `caseB_design` with `hθδ` added and `s(K) ∈ K`, `s(L) ∈ L` dropped. -/
theorem caseB_design_small {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η) (hη : 0 ≤ η)
    (hA : IsOrthMat A) {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' B B' κ s Dm DS β : ℝ}
    (hFK : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hFL : FrameHyp (rotCC A hA L) aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : designErr (k + n) R h ε k B' t' * (1 + B' / t') ≤ refMass (rotCC A hA L) t' / 1000)
    (hP : PairTilt (rotCC A hA K) (rotCC A hA L) aF ρ RF δ t t')
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hκ0 : 0 ≤ κ)
    (hBEK : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA K) t) / 1000)
    (hBEL : B' * designErr (k + n) R h ε k B' t' ≤ κ * (t' * refMass (rotCC A hA L) t') / 1000)
    (hsK : (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) / (2 * ρ) ≤ s)
    (hsL : (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) / (2 * ρ') ≤ s)
    (hH : EucHausdorffLe K L δ) (hD : EucDiamLe K Dm)
    (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS) (hβ : 0 < β)
    (hneK : (sliceSet (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K)
      K).Nonempty)
    (hneL : (sliceSet (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
      L).Nonempty)
    (hdK : ∀ y, InPlane (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K).carrier)
    (hdL : ∀ y, InPlane
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
        y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L).carrier)
    (hθδ : thetaF s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) ρ
      (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) * δ ≤ 1) :
    eucNorm (gapSel Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K -
        gapSel Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤
      δ * lipFrame (k + n) η s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200)
          (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) ρ ρ' RF RF'
          (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) Dm DS β := by
  obtain ⟨T, T', -, hPK, -, hPL, hch⟩ :=
    designFrame_change_rot hR hh hε D hA hFK hσK hKB hEK hFL hσL hLB hEL hP hΛ
  obtain ⟨T₁, hT₁w, hPK₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFK hσK hKB hEK hκ0 hBEK
  obtain ⟨T₂, hT₂w, hPL₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFL hσL hLB hEL hκ0 hBEL
  have e1 := mulVec_eq_of_conj hA (hPK₁.symm.trans hPK)
  have e2 := mulVec_eq_of_conj hA (hPL₁.symm.trans hPL)
  rw [hPK] at hneK hdK ⊢
  rw [hPL] at hneL hdL ⊢
  have hρ := hFK.hρ
  have hρ' := hFL.hρ
  have hr : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have := hFK.hRF; have := hFK.ht; positivity
  have hr' : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200 := by
    have := hFL.hRF; have := hFL.ht; positivity
  have hs : 0 ≤ s := le_trans (div_nonneg hr (by linarith)) hsK
  have hT1r : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) * eucNorm f := fun f => by
    rw [← e1]; exact hT₁w f
  have hT2r : ∀ f, ewid (rotCC A hA L) (T' *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) * eucNorm f := fun f => by
    rw [← e2]; exact hT₂w f
  have hT1s : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ hFK.hbase hT1r f).trans
      (mul_le_mul_of_nonneg_right hsK (eucNorm_nonneg f))
  have hT2s : ∀ f, eucNorm (T' *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ' hFL.hbase hT2r f).trans
      (mul_le_mul_of_nonneg_right hsL (eucNorm_nonneg f))
  have hX : ∀ f, ewid (rotCC A hA K) ((T' - T) *ᵥ f) ≤
      16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f := fun f => by
    have := hch f
    have e : 16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f =
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by ring
    rw [e]; exact this
  exact caseB_frame Q hη hA hρ hρ' hFK.hRF hFL.hRF hs hr hr' (by positivity)
    hFK.hbase hFL.hbase hFK.hthin hFL.hthin hT1s hT2s hT1r hT2r hX hP.hδ hH hθδ hD hDSK hDSL hβ
    hneK hneL hdK hdL

/-- **Theorem 10.4(ii), Case B, design level, general tail** (`θ₁ δ ≤ ε`): `caseB_design_small`
for the step `gapSelT Q σ` with the tail hypotheses and both slices in `Reg`. -/
theorem caseB_design_smallT {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η) (hη : 0 ≤ η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (Reg : CompactConvex (k + n) → Prop)
    {Cσ cn : ℝ} (hCσ : 0 ≤ Cσ)
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), σ (translateCC S a) = σ S + a)
    (hσLip : ∀ (S S' : CompactConvex (k + n)) (d : ℝ), Reg S → Reg S' → 0 ≤ d →
      EucHausdorffLe S S' d → eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' →
      (∀ z ∈ S.carrier, eucNorm z ≤ D') → EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    (hA : IsOrthMat A) {K L : CompactConvex (k + n)} {aF aF' : Fin n → ℝ}
    {ρ ρ' RF RF' δ t t' B B' κ s Dm DS β εθ : ℝ}
    (hFK : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσK : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hKB : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hEK : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hFL : FrameHyp (rotCC A hA L) aF' ρ' RF' t')
    (hσL : (k : ℝ) * (2 * RF' / t') *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hLB : ∀ p ∈ L.carrier, eucNorm p ≤ B')
    (hEL : designErr (k + n) R h ε k B' t' * (1 + B' / t') ≤ refMass (rotCC A hA L) t' / 1000)
    (hP : PairTilt (rotCC A hA K) (rotCC A hA L) aF ρ RF δ t t')
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) (5 * (δ + RF) / t) B) *
        h * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    (hκ0 : 0 ≤ κ)
    (hBEK : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA K) t) / 1000)
    (hBEL : B' * designErr (k + n) R h ε k B' t' ≤ κ * (t' * refMass (rotCC A hA L) t') / 1000)
    (hsK : (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) / (2 * ρ) ≤ s)
    (hsL : (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) / (2 * ρ') ≤ s)
    (hH : EucHausdorffLe K L δ) (hD : EucDiamLe K Dm)
    (hDSK : (1 + s) * (2 * RF) ≤ DS) (hDSL : (1 + s) * (2 * RF') ≤ DS) (hβ : 0 < β)
    (hneK : (sliceSet (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K)
      K).Nonempty)
    (hneL : (sliceSet (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
      L).Nonempty)
    (hdK : ∀ y, InPlane (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K).carrier)
    (hdL : ∀ y, InPlane
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
        y →
      eucNorm (y - basePoint Q
        (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤ β →
      y ∈ (matImageCC
        (1 - specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L).carrier)
    (hθδ : thetaF s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) ρ
      (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) * δ ≤ εθ)
    (hRegK : ∀ h, Reg (sliceCCP (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)))
      (basePoint Q (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K) K h))
    (hRegL : ∀ h, Reg (sliceCCP
      (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t')))
      (basePoint Q (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L)
      L h)) :
    eucNorm (gapSelT Q σ (specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))) K -
        gapSelT Q σ (specProj (designMatrix D k L t') (frameThreshold (designMatrix D k L t'))) L) ≤
      δ * lipFrameT (k + n) η Cσ cn s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200)
          (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) ρ ρ' RF RF'
          (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) Dm DS β εθ := by
  obtain ⟨T, T', -, hPK, -, hPL, hch⟩ :=
    designFrame_change_rot hR hh hε D hA hFK hσK hKB hEK hFL hσL hLB hEL hP hΛ
  obtain ⟨T₁, hT₁w, hPK₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFK hσK hKB hEK hκ0 hBEK
  obtain ⟨T₂, hT₂w, hPL₁⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hFL hσL hLB hEL hκ0 hBEL
  have e1 := mulVec_eq_of_conj hA (hPK₁.symm.trans hPK)
  have e2 := mulVec_eq_of_conj hA (hPL₁.symm.trans hPL)
  rw [hPK] at hneK hdK hRegK ⊢
  rw [hPL] at hneL hdL hRegL ⊢
  have hρ := hFK.hρ
  have hρ' := hFL.hρ
  have hr : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have := hFK.hRF; have := hFK.ht; positivity
  have hr' : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200 := by
    have := hFL.hRF; have := hFL.ht; positivity
  have hs : 0 ≤ s := le_trans (div_nonneg hr (by linarith)) hsK
  have hT1r : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) * eucNorm f := fun f => by
    rw [← e1]; exact hT₁w f
  have hT2r : ∀ f, ewid (rotCC A hA L) (T' *ᵥ f) ≤
      (24 * k * Real.sqrt (n + 2) * RF' + κ * t' / 200) * eucNorm f := fun f => by
    rw [← e2]; exact hT₂w f
  have hT1s : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ hFK.hbase hT1r f).trans
      (mul_le_mul_of_nonneg_right hsK (eucNorm_nonneg f))
  have hT2s : ∀ f, eucNorm (T' *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hρ' hFL.hbase hT2r f).trans
      (mul_le_mul_of_nonneg_right hsL (eucNorm_nonneg f))
  have hX : ∀ f, ewid (rotCC A hA K) ((T' - T) *ᵥ f) ≤
      16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f := fun f => by
    have := hch f
    have e : 16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * δ * eucNorm f =
        16 * k * δ * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2) * eucNorm f := by ring
    rw [e]; exact this
  exact caseB_frameT Q hη σ Reg hCσ hReg hσt hσLip hσn hA hρ hρ' hFK.hRF hFL.hRF hs hr hr'
    (by positivity) hFK.hbase hFL.hbase hFK.hthin hFL.hthin hT1s hT2s hT1r hT2r hX hP.hδ hH hθδ hD
    hDSK hDSL hβ hneK hneL hdK hdL hRegK hRegL

end Design

end GapFrameLipschitz
end DefinableSelector
