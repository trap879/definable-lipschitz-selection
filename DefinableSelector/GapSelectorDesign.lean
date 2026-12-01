import DefinableSelector.GapFrameLipschitz
import DefinableSelector.SelectorScale

/-!
# DefinableSelector.GapSelectorDesign

The Theorem 10.4 selector itself, `designSel D Q c K = s_P(K)` with `P = specProj N_ν(K)` at the
scale `t(K) = c ρ_k(K)`, and the design-level Case A.

* `designMatrix_translate`, `designSel_translate`: the design matrix depends only on widths, so the
  selector is translation equivariant (given a nonempty slice).
* `prox_design`: Steiner proximity `|s(J) - st(J)|` for a body in its frame.
* `caseA_design`: `|s(K) - s(L)| ≤ ε_K + c_m δ + ε_L`.
* `proxBound_le`: in the Case A regime (`R_F ≤ κ ρ`, `t ≤ ρ`, `D ≤ 2Λρ`, `κ ρ < δ`) the proximity
  bound is at most `(C_A/κ) δ` with an explicit `C_A`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapSelectorDesign

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorFrame GapSelectorLipschitz GapFrameBounds
  GapFrameLipschitz SelectorScale

variable {k n : ℕ}

section Selector

variable {m : ℕ} {R : ℕ} {h ε η : ℝ}

/-- The selector's frame projector at scale `t`. -/
noncomputable def designProj (D : GaussDesignData m R h ε) (k : ℕ) (K : CompactConvex m) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))

/-- **The Theorem 10.4 selector** `s(K) = b(K) + P q(S(K))`, `P = specProj N_ν(K)` at `t(K)`. -/
noncomputable def designSel (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (K : CompactConvex m) : Fin m → ℝ :=
  gapSel Q (designProj D k K (tsel c k K)) K

lemma cw_translateCC (K : CompactConvex m) (a u : Fin m → ℝ) :
    cw (translateCC K a) u = cw K u := by
  unfold cw; rw [supp_translateCC, supp_translateCC, dot_neg_right]; ring

lemma designMatrix_translate (D : GaussDesignData m R h ε) (s : ℕ) (K : CompactConvex m)
    (t : ℝ) (a : Fin m → ℝ) : designMatrix D s (translateCC K a) t = designMatrix D s K t := by
  ext i j; simp only [designMatrix, cw_translateCC]

lemma designProj_translate (D : GaussDesignData m R h ε) (s : ℕ) (K : CompactConvex m)
    (t : ℝ) (a : Fin m → ℝ) : designProj D s (translateCC K a) t = designProj D s K t := by
  unfold designProj; rw [designMatrix_translate]

/-- **Translation equivariance** of the Theorem 10.4 selector. -/
theorem designSel_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (K : CompactConvex m) (a : Fin m → ℝ)
    (hne : (sliceSet (designProj D k K (tsel c k K))
      (basePoint Q (designProj D k K (tsel c k K)) K) K).Nonempty) :
    designSel D Q c k (translateCC K a) = designSel D Q c k K + a := by
  unfold designSel
  rw [tsel_translate, designProj_translate]
  exact gapSel_translate Q (specProj_mul_self _ _) K a hne

/-- **The Theorem 10.4 step with a general tail** `σ`. -/
noncomputable def designSelT (D : GaussDesignData m R h ε) (Q : RationalDesign m η)
    (σ : CompactConvex m → Fin m → ℝ) (c : ℝ) (k : ℕ) (K : CompactConvex m) : Fin m → ℝ :=
  gapSelT Q σ (designProj D k K (tsel c k K)) K

lemma designSel_eq_T (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ) (k : ℕ)
    (K : CompactConvex m) : designSel D Q c k K = designSelT D Q Q.eval c k K := rfl

theorem designSelT_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η)
    (σ : CompactConvex m → Fin m → ℝ)
    (hσt : ∀ (S : CompactConvex m) (a : Fin m → ℝ), σ (translateCC S a) = σ S + a) (c : ℝ)
    (k : ℕ) (K : CompactConvex m) (a : Fin m → ℝ)
    (hne : (sliceSet (designProj D k K (tsel c k K))
      (basePoint Q (designProj D k K (tsel c k K)) K) K).Nonempty) :
    designSelT D Q σ c k (translateCC K a) = designSelT D Q σ c k K + a := by
  unfold designSelT
  rw [tsel_translate, designProj_translate]
  exact gapSelT_translate Q σ hσt (specProj_mul_self _ _) K a hne

end Selector

section CaseA

variable {R : ℕ} {h ε η : ℝ} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- The proximity bound of `prox_frame`. -/
noncomputable def proxB (m : ℕ) (η s r ρ RF D : ℝ) : ℝ :=
  2 * (m : ℝ) * η * D + (steinerConst m * RF + (steinerConst m + 1) * accA s r ρ RF) +
    2 * (m : ℝ) * η * ((1 + s) * (2 * RF)) + (2 * RF + accA s r ρ RF)


/-- The proximity bound of `prox_frameT` (tail proximity constant `c_p`). -/
noncomputable def proxBT (m : ℕ) (η cp s r ρ RF D : ℝ) : ℝ :=
  2 * (m : ℝ) * η * D + (steinerConst m * RF + (steinerConst m + 1) * accA s r ρ RF) +
    cp * ((1 + s) * (2 * RF)) + (2 * RF + accA s r ρ RF)

lemma proxB_eq_T (m : ℕ) (η s r ρ RF D : ℝ) :
    proxB m η s r ρ RF D = proxBT m η (2 * (m : ℝ) * η) s r ρ RF D := rfl

/-- The Case A constant per unit `ρ`, general tail. -/
noncomputable def proxAT (m k n : ℕ) (η cp s κ κd Λ : ℝ) : ℝ :=
  proxBT m η cp s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ (2 * Λ)

/-- **Steiner proximity at design level.** -/
theorem prox_design (hR : 1 ≤ R) (hh : 0 ≤ h) (hε : 0 ≤ ε) (D : GaussDesignData (k + n) R h ε)
    (Q : RationalDesign (k + n) η) (hA : IsOrthMat A) {J : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {ρ RF t B κ s Dm : ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hJB : ∀ p ∈ J.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA J) t / 1000)
    (hκ0 : 0 ≤ κ)
    (hBE : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA J) t) / 1000)
    (hs : (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) / (2 * ρ) ≤ s)
    (hD : EucDiamLe J Dm)
    (hne : (sliceSet (designProj D k J t) (basePoint Q (designProj D k J t) J) J).Nonempty) :
    eucNorm (gapSel Q (designProj D k J t) J - steinerPoint J) ≤
      proxB (k + n) η s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) ρ RF Dm := by
  obtain ⟨T, hTw, hP⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hF hσ hJB hE hκ0 hBE
  have hP' : designProj D k J t = Aᵀ * graphProj T * A := hP
  rw [hP'] at hne ⊢
  have hr : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have := hF.hRF; have := hF.ht; positivity
  have hs0 : 0 ≤ s := le_trans (div_nonneg hr (by linarith [hF.hρ])) hs
  have hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hF.hρ hF.hbase hTw f).trans (mul_le_mul_of_nonneg_right hs (eucNorm_nonneg f))
  unfold proxB
  exact prox_frame Q hA hF.hρ hF.hRF hs0 hr hF.hbase hF.hthin hTs hTw hD hne

/-- **Steiner proximity at design level, general tail.** -/
theorem prox_designT (hR : 1 ≤ R) (hh : 0 ≤ h) (hε : 0 ≤ ε) (D : GaussDesignData (k + n) R h ε)
    (Q : RationalDesign (k + n) η) (σ : CompactConvex (k + n) → Fin (k + n) → ℝ)
    (Reg : CompactConvex (k + n) → Prop) {cp : ℝ}
    (hσp : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' → EucDiamLe S D' →
      eucNorm (σ S - steinerPoint S) ≤ cp * D')
    (hA : IsOrthMat A) {J : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {ρ RF t B κ s Dm : ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hJB : ∀ p ∈ J.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA J) t / 1000)
    (hκ0 : 0 ≤ κ)
    (hBE : B * designErr (k + n) R h ε k B t ≤ κ * (t * refMass (rotCC A hA J) t) / 1000)
    (hs : (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) / (2 * ρ) ≤ s)
    (hD : EucDiamLe J Dm)
    (hne : (sliceSet (designProj D k J t) (basePoint Q (designProj D k J t) J) J).Nonempty)
    (hRegJ : ∀ h, Reg (sliceCCP (designProj D k J t) (basePoint Q (designProj D k J t) J) J h)) :
    eucNorm (gapSelT Q σ (designProj D k J t) J - steinerPoint J) ≤
      proxBT (k + n) η cp s (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) ρ RF Dm := by
  obtain ⟨T, hTw, hP⟩ := designFrame_accuracy_rot_kappa hR hh hε D hA hF hσ hJB hE hκ0 hBE
  have hP' : designProj D k J t = Aᵀ * graphProj T * A := hP
  rw [hP'] at hne hRegJ ⊢
  have hr : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have := hF.hRF; have := hF.ht; positivity
  have hs0 : 0 ≤ s := le_trans (div_nonneg hr (by linarith [hF.hρ])) hs
  have hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := fun f =>
    (op_of_ewid hF.hρ hF.hbase hTw f).trans (mul_le_mul_of_nonneg_right hs (eucNorm_nonneg f))
  unfold proxBT
  exact prox_frameT Q σ Reg hσp hA hF.hρ hF.hRF hs0 hr hF.hbase hF.hthin hTs hTw hD hne (hRegJ hne)

/-- **Theorem 10.4(ii), Case A, design level, general tail.** -/
theorem caseA_designT {K L : CompactConvex (k + n)} (Q : RationalDesign (k + n) η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ)
    {P P' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {δ εK εL : ℝ} (hδ : 0 ≤ δ)
    (hH : EucHausdorffLe K L δ)
    (hK : eucNorm (gapSelT Q σ P K - steinerPoint K) ≤ εK)
    (hL : eucNorm (gapSelT Q σ P' L - steinerPoint L) ≤ εL) :
    eucNorm (gapSelT Q σ P K - gapSelT Q σ P' L) ≤ εK + steinerConst (k + n) * δ + εL :=
  caseAT Q σ hδ hH hK hL

/-- **Theorem 10.4(ii), Case A, design level.** -/
theorem caseA_design {K L : CompactConvex (k + n)} (Q : RationalDesign (k + n) η)
    {P P' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {δ εK εL : ℝ} (hδ : 0 ≤ δ)
    (hH : EucHausdorffLe K L δ)
    (hK : eucNorm (gapSel Q P K - steinerPoint K) ≤ εK)
    (hL : eucNorm (gapSel Q P' L - steinerPoint L) ≤ εL) :
    eucNorm (gapSel Q P K - gapSel Q P' L) ≤ εK + steinerConst (k + n) * δ + εL :=
  caseA Q hδ hH hK hL

/-- The Case A constant per unit `ρ`: `proxB` with `R_F = κ ρ`, `t = ρ`, `D = 2Λρ`, `ρ = 1`. -/
noncomputable def proxA (m k n : ℕ) (η s κ κd Λ : ℝ) : ℝ :=
  proxB m η s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ (2 * Λ)

lemma accA_mono {s r r' ρ RF RF' : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hr : 0 ≤ r) (hRF : 0 ≤ RF)
    (hrr : r ≤ r') (hRR : RF ≤ RF') : accA s r ρ RF ≤ accA s r' ρ RF' := by
  unfold accA
  have h1 : (1 + s) * r ≤ (1 + s) * r' := mul_le_mul_of_nonneg_left hrr (by linarith)
  have h2 : r / (2 * ρ) ≤ r' / (2 * ρ) := div_le_div_of_nonneg_right hrr (by linarith)
  have h3 : r / (2 * ρ) * (2 * RF) ≤ r' / (2 * ρ) * (2 * RF') :=
    mul_le_mul h2 (by linarith) (by linarith) (le_trans (by positivity) h2)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + 2 * s * (1 + s))
  nlinarith

lemma accA_homog (s r ρ RF : ℝ) (hρ : 0 < ρ) :
    accA s (r * ρ) ρ (RF * ρ) = accA s r 1 RF * ρ := by
  unfold accA; field_simp; ring

/-- **Case A bound in the Case A regime.** If `R_F ≤ κρ`, `t ≤ ρ`, `diam J ≤ 2Λρ` and
`κ ρ < δ`, then the proximity bound is at most `proxA/κ · δ`. -/
theorem proxB_le {m : ℕ} {η s κ κd Λ ρ RF t Dm δ : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s)
    (hκ : 0 < κ) (hκd : 0 ≤ κd) (hρ : 0 < ρ) (hRF : 0 ≤ RF) (hRFκ : RF ≤ κ * ρ) (ht : 0 ≤ t)
    (htρ : t ≤ ρ) (hΛ : 0 ≤ Λ) (hDm : Dm ≤ 2 * Λ * ρ) (hδ : κ * ρ < δ) :
    proxB m η s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF Dm ≤
      proxA m k n η s κ κd Λ / κ * δ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc := steinerConst_nonneg m
  have hr0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 := by positivity
  have hrle : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤
      (24 * k * Real.sqrt (n + 2) * κ + κd / 200) * ρ := by
    have h1 : 24 * (k : ℝ) * Real.sqrt (n + 2) * RF ≤ 24 * k * Real.sqrt (n + 2) * (κ * ρ) :=
      mul_le_mul_of_nonneg_left hRFκ (by positivity)
    have h2 : κd * t / 200 ≤ κd * ρ / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htρ hκd) (by norm_num)
    nlinarith
  have hacc : accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF ≤
      accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ * ρ := by
    rw [← accA_homog _ _ _ _ hρ]
    exact accA_mono hs hρ hr0 hRF hrle hRFκ
  have hP : proxB m η s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF Dm ≤
      proxA m k n η s κ κd Λ * ρ := by
    unfold proxA proxB
    set a := accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF
    set a₁ := accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ
    have hηD : 2 * (m : ℝ) * η * Dm ≤ 2 * m * η * (2 * Λ * ρ) :=
      mul_le_mul_of_nonneg_left hDm (by positivity)
    have hcR : steinerConst m * RF ≤ steinerConst m * (κ * ρ) :=
      mul_le_mul_of_nonneg_left hRFκ hc
    have hca : (steinerConst m + 1) * a ≤ (steinerConst m + 1) * (a₁ * ρ) :=
      mul_le_mul_of_nonneg_left hacc (by linarith)
    have hηR : 2 * (m : ℝ) * η * ((1 + s) * (2 * RF)) ≤
        2 * m * η * ((1 + s) * (2 * (κ * ρ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        (by positivity)
    have e : (2 * (m : ℝ) * η * (2 * Λ) + (steinerConst m * κ + (steinerConst m + 1) * a₁) +
        2 * m * η * ((1 + s) * (2 * κ)) + (2 * κ + a₁)) * ρ =
        2 * (m : ℝ) * η * (2 * Λ * ρ) + (steinerConst m * (κ * ρ) +
          (steinerConst m + 1) * (a₁ * ρ)) + 2 * m * η * ((1 + s) * (2 * (κ * ρ))) +
          (2 * (κ * ρ) + a₁ * ρ) := by ring
    rw [e]; linarith
  have hA0 : 0 ≤ proxA m k n η s κ κd Λ := by
    unfold proxA proxB
    have ha := accA_nonneg hs (show 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd / 200 by
      positivity) one_pos hκ.le
    have hmη : 0 ≤ 2 * (m : ℝ) * η := by positivity
    have t1 := mul_nonneg hmη (by linarith : (0 : ℝ) ≤ 2 * Λ)
    have t2 := mul_nonneg hc hκ.le
    have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ steinerConst m + 1) ha
    have t4 := mul_nonneg hmη (by positivity : (0 : ℝ) ≤ (1 + s) * (2 * κ))
    linarith
  have hρδ : ρ ≤ δ / κ := by rw [le_div_iff₀ hκ]; linarith
  calc _ ≤ proxA m k n η s κ κd Λ * ρ := hP
    _ ≤ proxA m k n η s κ κd Λ * (δ / κ) := mul_le_mul_of_nonneg_left hρδ hA0
    _ = proxA m k n η s κ κd Λ / κ * δ := by ring

/-- **Case A bound in the Case A regime, general tail.** If `R_F ≤ κρ`, `t ≤ ρ`, `diam J ≤ 2Λρ` and
`κ ρ < δ`, then the proximity bound is at most `proxA/κ · δ`. -/
theorem proxBT_le {m : ℕ} {η cp s κ κd Λ ρ RF t Dm δ : ℝ} (hη : 0 ≤ η) (hcp : 0 ≤ cp) (hs : 0 ≤ s)
    (hκ : 0 < κ) (hκd : 0 ≤ κd) (hρ : 0 < ρ) (hRF : 0 ≤ RF) (hRFκ : RF ≤ κ * ρ) (ht : 0 ≤ t)
    (htρ : t ≤ ρ) (hΛ : 0 ≤ Λ) (hDm : Dm ≤ 2 * Λ * ρ) (hδ : κ * ρ < δ) :
    proxBT m η cp s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF Dm ≤
      proxAT m k n η cp s κ κd Λ / κ * δ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc := steinerConst_nonneg m
  have hr0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 := by positivity
  have hrle : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤
      (24 * k * Real.sqrt (n + 2) * κ + κd / 200) * ρ := by
    have h1 : 24 * (k : ℝ) * Real.sqrt (n + 2) * RF ≤ 24 * k * Real.sqrt (n + 2) * (κ * ρ) :=
      mul_le_mul_of_nonneg_left hRFκ (by positivity)
    have h2 : κd * t / 200 ≤ κd * ρ / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htρ hκd) (by norm_num)
    nlinarith
  have hacc : accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF ≤
      accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ * ρ := by
    rw [← accA_homog _ _ _ _ hρ]
    exact accA_mono hs hρ hr0 hRF hrle hRFκ
  have hP : proxBT m η cp s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF Dm ≤
      proxAT m k n η cp s κ κd Λ * ρ := by
    unfold proxAT proxBT
    set a := accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF
    set a₁ := accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ
    have hηD : 2 * (m : ℝ) * η * Dm ≤ 2 * m * η * (2 * Λ * ρ) :=
      mul_le_mul_of_nonneg_left hDm (by positivity)
    have hcR : steinerConst m * RF ≤ steinerConst m * (κ * ρ) :=
      mul_le_mul_of_nonneg_left hRFκ hc
    have hca : (steinerConst m + 1) * a ≤ (steinerConst m + 1) * (a₁ * ρ) :=
      mul_le_mul_of_nonneg_left hacc (by linarith)
    have hηR : cp * ((1 + s) * (2 * RF)) ≤ cp * ((1 + s) * (2 * (κ * ρ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hcp
    have e : (2 * (m : ℝ) * η * (2 * Λ) + (steinerConst m * κ + (steinerConst m + 1) * a₁) +
        cp * ((1 + s) * (2 * κ)) + (2 * κ + a₁)) * ρ =
        2 * (m : ℝ) * η * (2 * Λ * ρ) + (steinerConst m * (κ * ρ) +
          (steinerConst m + 1) * (a₁ * ρ)) + cp * ((1 + s) * (2 * (κ * ρ))) +
          (2 * (κ * ρ) + a₁ * ρ) := by ring
    rw [e]; linarith
  have hA0 : 0 ≤ proxAT m k n η cp s κ κd Λ := by
    unfold proxAT proxBT
    have ha := accA_nonneg hs (show 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd / 200 by
      positivity) one_pos hκ.le
    have hmη : 0 ≤ 2 * (m : ℝ) * η := by positivity
    have t1 := mul_nonneg hmη (by linarith : (0 : ℝ) ≤ 2 * Λ)
    have t2 := mul_nonneg hc hκ.le
    have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ steinerConst m + 1) ha
    have t4 := mul_nonneg hcp (by positivity : (0 : ℝ) ≤ (1 + s) * (2 * κ))
    linarith
  have hρδ : ρ ≤ δ / κ := by rw [le_div_iff₀ hκ]; linarith
  calc _ ≤ proxAT m k n η cp s κ κd Λ * ρ := hP
    _ ≤ proxAT m k n η cp s κ κd Λ * (δ / κ) := mul_le_mul_of_nonneg_left hρδ hA0
    _ = proxAT m k n η cp s κ κd Λ / κ * δ := by ring

end CaseA

end GapSelectorDesign
end DefinableSelector
