import DefinableSelector.GapRecursion
import DefinableSelector.GapSelectorWidth

/-!
# The ball-free regime from three geometric facts (toward Lemma 12.2)

`frameRegime_of_widths` derives the ball-free regime `FrameRegime` of `GapRecursion` from
* a lower bound `2ρ_l |v| ≤ w(v)` on the base widths of the rotated body,
* a thin radius `R_F ≤ κ ρ_l` of its thin coordinates, and
* an outer radius `|p - x₀| ≤ B` with `B ≤ Θ c ρ_l` and `B ≤ Λ₀ (g - κ) ρ_l`,
  `g = 2/((k+1)(1+c_T))`.

The half-width `ρ` of the regime is the minimal base half-width (`exists_min_ewid`); the base
disc comes from `disc_of_base`. None of the three facts needs a full-dimensional ball, so they can
be checked on flat slices; Lemma 12.2 is the statement that the slices of the next level satisfy
them.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace SliceRegime

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  RotatedFrame RationalDesigns SubspaceSteiner SingleGapSelector GapSelectorLipschitz
  SelectorScale GapSelectorDesign GapSelectorTheorem GapSelectorRegime GapSelectorWidth
  IntrinsicWidths InballWidth GapRecursion GapFrameLipschitz GapFrameBounds

variable {k n : ℕ}

/-- **A minimal base direction.** For `k ≥ 1` some unit `e` has `w(e) |v| ≤ w(v)` for all `v`. -/
theorem exists_min_ewid (hk : 1 ≤ k) (J : CompactConvex (k + n)) :
    ∃ emin : Fin k → ℝ, eucNorm emin = 1 ∧ ∀ v, ewid J emin * eucNorm v ≤ ewid J v := by
  have hne : (sphereE k).Nonempty := by
    refine ⟨Pi.single ⟨0, hk⟩ 1, ?_⟩
    show eucNormSq _ = 1
    unfold eucNormSq
    rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by simp [Pi.single_apply, hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  obtain ⟨e, he, hmin⟩ := isCompact_sphereE.exists_isMinOn hne (continuous_ewid J).continuousOn
  refine ⟨e, eucNorm_of_sphere he, fun v => ?_⟩
  by_cases hv : eucNorm v = 0
  · rw [hv, mul_zero]; exact ewid_nonneg J v
  · have hvpos : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv)
    set u := (1 / eucNorm v) • v with hu
    have hu1 : eucNorm u = 1 := by
      rw [hu, eucNorm_smul, abs_of_pos (by positivity), one_div, inv_mul_cancel₀ hv]
    have husq : eucNormSq u = 1 := by
      have h := Real.sq_sqrt (eucNormSq_nonneg u)
      rw [← eucNorm, hu1, one_pow] at h
      exact h.symm
    have h1 : ewid J e ≤ ewid J u := hmin husq
    have h2 : ewid J u = 1 / eucNorm v * ewid J v := by
      rw [hu, ewid_smul, abs_of_pos (by positivity)]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hvpos.le
    rwa [show 1 / eucNorm v * ewid J v * eucNorm v = ewid J v by field_simp] at h3

set_option maxHeartbeats 1000000 in
/-- **The frame data from base widths, a thin radius and an outer radius.** The half-width is
the minimal base half-width `ρ ≥ ρ_l`. -/
theorem frameHyp_of_widths {c κ Θ : ℝ} {J : CompactConvex (k + n)}
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρl RF B : ℝ} {x₀ : Fin (k + n) → ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hρl : 0 < ρl)
    (hbase : ∀ v, 2 * ρl * eucNorm v ≤ ewid (rotCC A hA J) v)
    (hthin : ThinF (rotCC A hA J) aF RF) (hRF0 : 0 ≤ RF) (hRF : RF ≤ κ * ρl)
    (hB : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ B)
    (hc : 0 < c) (hκ : 0 < κ) (hct : c * (1 + κ) ≤ 51 / 100)
    (hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * κ / c)) ^ 2 ≤ 1 / 4)
    (hΘ : 0 ≤ Θ) (hBΘ : B ≤ Θ * c * ρl) :
    ∃ (ρ : ℝ) (emin : Fin k → ℝ), ρl ≤ ρ ∧ FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧
      RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧ ewid (rotCC A hA J) emin ≤ 2 * ρ ∧
      ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J := by
  obtain ⟨emin, hemin, hmin⟩ := exists_min_ewid hk (rotCC A hA J)
  set ρ := ewid (rotCC A hA J) emin / 2 with hρdef
  have hlo : ρl ≤ ρ := by
    have := hbase emin; rw [hemin, mul_one] at this; rw [hρdef]; linarith
  have hρ : 0 < ρ := hρl.trans_le hlo
  have hbase' : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA J) v := by
    intro v; rw [hρdef, show 2 * (ewid (rotCC A hA J) emin / 2) = ewid (rotCC A hA J) emin by
      ring]; exact hmin v
  have hw : ewid (rotCC A hA J) emin ≤ 2 * ρ := by rw [hρdef]; linarith
  have hRFρ : RF ≤ κ * ρ := hRF.trans (mul_le_mul_of_nonneg_left hlo hκ.le)
  have hrlo := rho_ge_of_base hA hk hbase'
  have hrhi := rho_le_of_thin hA hthin hRF0 hemin hw
  set t := tsel c k J with htd
  have hte : t = c * rho J k := rfl
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hrlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  have ht : 0 < t := (mul_pos hc hρ).trans_le ht_lo
  have hq : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) (mul_pos hc hρ)
      (by linarith only [hRFρ]) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hF : FrameHyp (rotCC A hA J) aF ρ RF t :=
    { hk := hk, hn := hn, hρ := hρ, hbase := hbase', hthin := hthin, hRF := hRF0, ht := ht,
      htρ := by linarith [mul_le_mul_of_nonneg_right hct hρ.le],
      hsmall := small_mono (by positivity) hq hsm }
  refine ⟨ρ, emin, hlo, hF, hRFρ, hemin, hw, fun p hp => ?_⟩
  have h1 : Θ * c * ρl ≤ Θ * t := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlo hc.le).trans ht_lo) hΘ
  linarith [hB p hp]

/-- **The ball-free regime from base widths, a thin radius and an outer radius.** -/
theorem frameRegime_of_widths {c κ Θ β₀ cT Λ₀ : ℝ} {J : CompactConvex (k + n)}
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρl RF B : ℝ} {x₀ : Fin (k + n) → ℝ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hρl : 0 < ρl)
    (hbase : ∀ v, 2 * ρl * eucNorm v ≤ ewid (rotCC A hA J) v)
    (hthin : ThinF (rotCC A hA J) aF RF) (hRF0 : 0 ≤ RF) (hRF : RF ≤ κ * ρl)
    (hB : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ B)
    (hc : 0 < c) (hκ : 0 < κ) (hct : c * (1 + κ) ≤ 51 / 100) (hcT : 0 ≤ cT)
    (hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * κ / c)) ^ 2 ≤ 1 / 4)
    (hκT : κ < 2 / (((k : ℝ) + 1) * (1 + cT))) (hΘ : 0 ≤ Θ) (hΛ₀ : 1 ≤ Λ₀)
    (hBΘ : B ≤ Θ * c * ρl) (hBΛ : B ≤ Λ₀ * (2 / (((k : ℝ) + 1) * (1 + cT)) - κ) * ρl)
    (hβ : β₀ * (1 + κ) ≤ fDepth (k + n) Λ₀ * (2 / (((k : ℝ) + 1) * (1 + cT)) - κ)) :
    FrameRegime c κ Θ β₀ cT Λ₀ J := by
  obtain ⟨ρ, emin, hlo, hF, hRFρ, hemin, hw, hx₀⟩ :=
    frameHyp_of_widths hA hk hn hρl hbase hthin hRF0 hRF hB hc hκ hct hsm hΘ hBΘ
  have hρ := hF.hρ
  obtain ⟨e₀, hdisc⟩ := disc_of_base hk (rotCC A hA J) hF.hbase
  set g : ℝ := 2 / (((k : ℝ) + 1) * (1 + cT)) with hg
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hρ₀ : 2 * ρ / ((k : ℝ) + 1) / (1 + cT) = g * ρ := by rw [hg]; field_simp
  have hgκ : 0 ≤ g - κ := by linarith
  have hgap : (g - κ) * ρ ≤ g * ρ - RF := by
    have : (g - κ) * ρ = g * ρ - κ * ρ := by ring
    linarith
  have hf := fDepth_pos (show 1 ≤ k + n by omega) hΛ₀
  refine ⟨⟨A, hA, aF, ρ, RF, x₀, emin, e₀, 2 * ρ / ((k : ℝ) + 1), hF, hRFρ, hemin, hw, hx₀, hdisc,
    ?_, ?_, ?_⟩⟩
  · rw [hρ₀]; linarith [mul_lt_mul_of_pos_right hκT hρ]
  · intro x hx y hy
    have h1 := eucNorm_sub_le_trans x x₀ y
    rw [eucNorm_sub_rev x₀ y] at h1
    have h2 : Λ₀ * (g - κ) * ρl ≤ Λ₀ * (g * ρ - RF) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hlo hgκ).trans hgap) (by linarith)
    rw [hρ₀]
    linarith [hB x hx, hB y hy]
  · rw [hρ₀]
    have h1 : β₀ * ((1 + κ) * ρ) = β₀ * (1 + κ) * ρ := by ring
    have h2 : β₀ * (1 + κ) * ρ ≤ fDepth (k + n) Λ₀ * (g - κ) * ρ :=
      mul_le_mul_of_nonneg_right hβ hρ.le
    have h3 : fDepth (k + n) Λ₀ * (g - κ) * ρ ≤ fDepth (k + n) Λ₀ * (g * ρ - RF) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hgap hf.le
    linarith

variable {R : ℕ} {h ε η : ℝ}

set_option maxHeartbeats 1000000 in
/-- **The design projector of a regime body** is `Aᵀ graph(T) A` for its frame `A`, with
`|T f| ≤ s |f|` (`s` from the parameter conditions; the parametric frame accuracy makes it
small). -/
theorem designProj_rep (D : GaussDesignData (k + n) R h ε)
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {J : CompactConvex (k + n)} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {aF : Fin n → ℝ} {ρ RF : ℝ} {x₀ : Fin (k + n) → ℝ} {emin : Fin k → ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J)) (hRFκ : RF ≤ κ * ρ)
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA J) emin ≤ 2 * ρ)
    (hx₀ : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ, designProj D k J (tsel c k J) = Aᵀ * graphProj T * A ∧
      ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f := by
  have hk := hF.hk
  have hρ := hF.hρ
  have hRF := hF.hRF
  have hc := hP.hc
  have hκ := hP.hκ
  obtain ⟨hρlo, hρhi⟩ := rho_window hA hF hRFκ hemin hw
  set t := tsel c k J with htd
  have hte : t = c * rho J k := rfl
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hρlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]; exact mul_le_mul_of_nonneg_left hρhi hc.le
  have ht : 0 < t := (mul_pos hc hρ).trans_le ht_lo
  set J₀ := translateCC J (-x₀) with hJ₀
  have hFJ₀ := frameHyp_translate hA hF (-x₀)
  have hJ₀B : ∀ p ∈ J₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  obtain ⟨hE, hBE⟩ := design_conds hA hk ht hP.hΘ hJ₀B hP.hE1 hP.hBE1 hP.hκd
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) (mul_pos hc hρ)
      (by linarith only [hRFκ]) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hσ := sigma_mono hq2 hP.hσ1
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  have hrK : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤ r1F k n c κ κd * ρ := by
    unfold r1F
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 : κd * t / 200 ≤ κd * (c * (1 + κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + κd * (c * (1 + κ) * ρ) / 200 := by ring
    rw [e]; linarith only [h1, h2]
  have hsK : (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) / (2 * ρ) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hP.hs1 (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 * (2 * ρ) =
        r1F k n c κ κd * ρ := by unfold r1F; field_simp; ring
    linarith only [h1, e, hrK]
  obtain ⟨T, hTw, hPT⟩ := designFrame_accuracy_rot_kappa hP.hR hP.hh hP.hε D hA hFJ₀ hσ hJ₀B hE
    hP.hκd hBE
  refine ⟨T, ?_, fun f => ?_⟩
  · have e1 : designProj D k J t = designProj D k J₀ t := (designProj_translate D k J t (-x₀)).symm
    rw [e1]; exact hPT
  · exact (op_of_ewid hFJ₀.hρ hFJ₀.hbase hTw f).trans
      (mul_le_mul_of_nonneg_right hsK (eucNorm_nonneg f))

/-- The parameter conditions of one level of the recursion. -/
structure FlagLevel (k n R : ℕ) (h ε η c κ κd Θ β₀ s cT Λ₀ : ℝ) : Prop where
  gap : GapParams k n R h ε η c κ κd Θ β₀ s
  hcT : (24 * k * Real.sqrt (n + 2) * κ + c * (1 + κ) / 200) / 2 ≤ cT
  hΛ₀ : 1 ≤ Λ₀
  hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀
  hκT : κ < 2 / (((k : ℝ) + 1) * (1 + cT))
  hβ : β₀ * (1 + κ) ≤ fDepth (k + n) Λ₀ * (2 / (((k : ℝ) + 1) * (1 + cT)) - κ)

namespace FlagLevel

variable {c κ κd Θ β₀ s cT Λ₀ : ℝ} (L : FlagLevel k n R h ε η c κ κd Θ β₀ s cT Λ₀)
include L

lemma hct : c * (1 + κ) ≤ 51 / 100 := by
  have := L.gap.hct; have := L.gap.hc; have := L.gap.hκ
  nlinarith

lemma hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * κ / c)) ^ 2 ≤ 1 / 4 := by
  have hc := L.gap.hc; have hκ := L.gap.hκ
  refine small_mono (by positivity) ?_ L.gap.hsm1
  exact div_le_div_of_nonneg_right (by linarith) hc.le

lemma hcT0 : 0 ≤ cT := le_trans (by have := L.gap.hκ; have := L.gap.hc; positivity) L.hcT

lemma hΘ0 : 0 ≤ Θ := by linarith [L.gap.hΘ]

/-- The frame data of a level from widths, a thin radius and an outer radius. -/
lemma frameData {J : CompactConvex (k + n)} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {aF : Fin n → ℝ} {ρl RF B : ℝ} {x₀ : Fin (k + n) → ℝ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hρl : 0 < ρl) (hbase : ∀ v, 2 * ρl * eucNorm v ≤ ewid (rotCC A hA J) v)
    (hthin : ThinF (rotCC A hA J) aF RF) (hRF0 : 0 ≤ RF) (hRF : RF ≤ κ * ρl)
    (hB : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ B) (hBΘ : B ≤ Θ * c * ρl) :
    ∃ (ρ : ℝ) (emin : Fin k → ℝ), ρl ≤ ρ ∧ FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧
      RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧ ewid (rotCC A hA J) emin ≤ 2 * ρ ∧
      ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J :=
  frameHyp_of_widths hA hk hn hρl hbase hthin hRF0 hRF hB L.gap.hc L.gap.hκ L.hct L.hsm L.hΘ0 hBΘ

/-- A level's step class from widths, a thin radius and an outer radius. -/
lemma stepReg (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {Reg : CompactConvex (k + n) → Prop}
    {J : CompactConvex (k + n)} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {aF : Fin n → ℝ} {ρl RF B : ℝ} {x₀ : Fin (k + n) → ℝ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hρl : 0 < ρl) (hbase : ∀ v, 2 * ρl * eucNorm v ≤ ewid (rotCC A hA J) v)
    (hthin : ThinF (rotCC A hA J) aF RF) (hRF0 : 0 ≤ RF) (hRF : RF ≤ κ * ρl)
    (hB : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ B) (hBΘ : B ≤ Θ * c * ρl)
    (hBΛ : B ≤ Λ₀ * (2 / (((k : ℝ) + 1) * (1 + cT)) - κ) * ρl)
    (hS : ∀ h, Reg (sliceCCP (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J h)) :
    StepReg D Q c κ Θ β₀ Reg J :=
  stepReg_of_frame D Q L.gap L.hcT L.hΛ₀ L.hη₀
    (frameRegime_of_widths hA hk hn hρl hbase hthin hRF0 hRF hB L.gap.hc L.gap.hκ L.hct L.hcT0
      L.hsm L.hκT L.hΘ0 L.hΛ₀ hBΘ hBΛ L.hβ) hS

end FlagLevel

end SliceRegime
end DefinableSelector
