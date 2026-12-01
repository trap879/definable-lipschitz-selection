import DefinableSelector.GapSelectorTheorem
import DefinableSelector.GapSelectorRegime

/-!
# The multi-level recursion (Theorem 12.3)

A *Lipschitz tail* on a translation-invariant class `Reg` is a translation-equivariant map
`σ` that selects a point of each body of `Reg` and is `C`-Lipschitz between bodies of `Reg`.

* `LipTail.steiner`: the Steiner point is a Lipschitz tail on all bodies (the last level).
* `LipTail.step`: if `σ` is a Lipschitz tail on `Reg`, then the design step `designSelT D Q σ c k`
  is a Lipschitz tail on the bodies in the Theorem 10.4 regime whose slices lie in `Reg`, with
  constant `C' = CBT(C) + 2 proxAT / κ + c_m`.
* `Recursive.lipTail`: every selector built by finitely many steps from the Steiner point is a
  Lipschitz tail on its class (Theorem 12.3(i)–(ii)); levels may split the ambient dimension
  differently (`Recursive.transport` relabels the coordinates).
* `gapCore_frame`, `gapRegime0_of_frame`: the step's regime needs no full-dimensional ball, so
  flat slices can satisfy it.

Outside the regime class the step selector is the Steiner point, so translation equivariance
holds for every body.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapRecursion

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorFrame GapSelectorLipschitz GapFrameBounds
  GapFrameLipschitz SelectorScale GapSelectorDesign GapSelectorTheorem GapSelectorParams
  IntrinsicWidths GapSelectorRegime

/-- A translation-equivariant, `C`-Lipschitz selector on a translation-invariant class. -/
structure LipTail (m : ℕ) (σ : CompactConvex m → Fin m → ℝ) (Reg : CompactConvex m → Prop)
    (C : ℝ) : Prop where
  hC : 0 ≤ C
  reg : ∀ (S : CompactConvex m) (a : Fin m → ℝ), Reg S → Reg (translateCC S a)
  trans : ∀ (S : CompactConvex m) (a : Fin m → ℝ), σ (translateCC S a) = σ S + a
  lip : ∀ (S S' : CompactConvex m) (d : ℝ), Reg S → Reg S' → 0 ≤ d →
    EucHausdorffLe S S' d → eucNorm (σ S - σ S') ≤ C * d
  mem : ∀ S : CompactConvex m, Reg S → σ S ∈ S.carrier

/-- **The last level.** The Steiner point is a Lipschitz tail on all bodies. -/
theorem LipTail.steiner (m : ℕ) : LipTail m steinerPoint (fun _ => True) (steinerConst m) where
  hC := steinerConst_nonneg m
  reg := fun _ _ _ => trivial
  trans := steinerPoint_translate
  lip := fun _ _ _ _ _ hd hH => steinerPoint_lipschitz hd hH
  mem := fun S _ => steinerPoint_mem S

variable {m : ℕ} {η : ℝ}

/-- **Membership of the step with a member tail.** If the slice is nonempty and `σ` selects a
point of it, then `s_σ(K) ∈ K`. -/
theorem gapSelT_mem (Q : RationalDesign m η) (σ : CompactConvex m → Fin m → ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hPP : P * P = P) (K : CompactConvex m)
    (hne : (sliceSet P (basePoint Q P K) K).Nonempty)
    (hm : σ (sliceCCP P (basePoint Q P K) K hne) ∈ (sliceCCP P (basePoint Q P K) K hne).carrier) :
    gapSelT Q σ P K ∈ K.carrier := by
  unfold gapSelT
  rw [dif_pos hne]
  set b := basePoint Q P K with hb
  set x := σ (sliceCCP P b K hne)
  obtain ⟨hxK, hxP⟩ := hm
  have hPb : P *ᵥ b = 0 := by
    rw [hb]; unfold basePoint
    rw [mulVec_mulVec, proj_mul_compl hPP, zero_mulVec]
  have hxP' : P *ᵥ (x - b) = x - b := hxP
  rw [mulVec_sub, hPb, sub_zero] at hxP'
  rw [hxP']
  convert hxK using 1
  rw [← hb]; abel

variable {k n R : ℕ} {h ε : ℝ}

/-- The regime is translation invariant. -/
theorem gapRegime0_translate {D : GaussDesignData (k + n) R h ε} {Q : RationalDesign (k + n) η}
    {c κ Θ β₀ : ℝ} {J : CompactConvex (k + n)} (hJ : GapRegime0 D Q c κ Θ β₀ J)
    (a : Fin (k + n) → ℝ) : GapRegime0 D Q c κ Θ β₀ (translateCC J a) := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, hF, hRF, he, hw, hx⟩ := hJ.frame
  refine ⟨⟨A, hA, aF + fP (A *ᵥ a), ρ, RF, x₀ + a, emin, ?_, hRF, he, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [tsel_translate]; exact frameHyp_translate hA hF a
  · rw [rotCC_translate, ewid_translateCC]; exact hw
  · rintro _ ⟨p, hp, rfl⟩
    rw [tsel_translate, show p + a - (x₀ + a) = p - x₀ by abel]
    exact hx p hp
  · exact designSel_slice_translate D Q c k J a hJ.core.ne
  · rw [rho_translate]
    exact designSel_depth_translate D Q c k J a hJ.core.depth


section BallFree

/-! The recursive step needs only the slice and depth fields of the regime: membership comes
from the tail (`gapSelT_mem`), not from a full-dimensional ball. Both fields follow from the frame,
a base disc and a diameter bound, which flat slices can satisfy. -/

/-- **The slice and depth fields from the frame, without a ball.** -/
theorem gapCore_frame {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) {η : ℝ} (Q : RationalDesign (k + n) η)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {K : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    {cT : ℝ} (hcT : (24 * k * Real.sqrt (n + 2) * RF + t / 200) / (2 * ρ) ≤ cT)
    {e₀ : Fin k → ℝ} {ρ₀ : ℝ}
    (hdisc : ∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA K).carrier, eP p = e)
    {Λ₀ : ℝ} (hr₀ : 0 < ρ₀ / (1 + cT) - RF) (hΛ₀ : 1 ≤ Λ₀)
    (hdiamK : EucDiamLe K (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)))
    (hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀) :
    let P := specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))
    (∀ y, InPlane (1 - P) (basePoint Q P K) y →
        eucNorm (y - basePoint Q P K) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) →
        y ∈ (matImageCC (1 - P) K).carrier) ∧
      (sliceSet P (basePoint Q P K) K).Nonempty := by
  intro P'
  show (∀ y, InPlane (1 - P') (basePoint Q P' K) y →
        eucNorm (y - basePoint Q P' K) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) →
        y ∈ (matImageCC (1 - P') K).carrier) ∧
      (sliceSet P' (basePoint Q P' K) K).Nonempty
  obtain ⟨T, hTw, -, hP, -, -⟩ := designFrame_accuracy_rot hR hh hε D hA hF hσ hK hE
  have hP'' : P' = Aᵀ * graphProj T * A := hP
  rw [hP'']
  have hρ := hF.hρ
  have hRF := hF.hRF
  have ht := hF.ht
  have hC0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + t / 200 := by positivity
  have hcT0 : 0 ≤ cT := le_trans (div_nonneg hC0 (by positivity)) hcT
  have hq : 0 ≤ ρ₀ / (1 + cT) := by linarith
  have hT : ∀ f, eucNorm (T *ᵥ f) ≤ cT * eucNorm f := by
    intro f
    have h1 := hF.hbase (T *ᵥ f)
    have h2 := hTw f
    have h3 : 2 * ρ * eucNorm (T *ᵥ f) ≤ (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f :=
      le_trans h1 h2
    have h4 : (24 * k * Real.sqrt (n + 2) * RF + t / 200) ≤ cT * (2 * ρ) := by
      rwa [div_le_iff₀ (by positivity)] at hcT
    have h5 := mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg f)
    nlinarith
  set G := graphProj T with hG
  set P := Aᵀ * G * A with hPdef
  have hPs : Pᵀ = P := by
    rw [hPdef, transpose_mul, transpose_mul, transpose_transpose, graphProj_transpose,
      Matrix.mul_assoc]
  have hPP : P * P = P := by
    rw [hPdef]
    calc Aᵀ * G * A * (Aᵀ * G * A) = Aᵀ * G * (A * Aᵀ) * G * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * G * A := by rw [hA.2, Matrix.mul_one, Matrix.mul_assoc Aᵀ G G, graphProj_mul_self]
  have hV0 : 1 - P ≠ 0 := by
    rw [hPdef, compl_conj hA]; exact conj_ne_zero hA (graphProj_compl_ne_zero hF.hk T)
  set r₀ := ρ₀ / (1 + cT) - RF with hr₀def
  set c₀ := Aᵀ *ᵥ ((1 - G) *ᵥ Fin.append e₀ aF) with hc₀
  have happ := base_approx hA hcT0 hT hF.hthin hdisc
  have hc₀V : InPlane (1 - P) 0 c₀ := by
    unfold InPlane
    rw [sub_zero, hPdef, compl_conj hA, hc₀]
    have hh' : (1 - G) *ᵥ ((1 - G) *ᵥ Fin.append e₀ aF) = (1 - G) *ᵥ Fin.append e₀ aF := by
      rw [mulVec_mulVec, hG, graphProj_compl_idem]
    simp only [← mulVec_mulVec]
    rw [hA.mulVec_transpose_mulVec, hh']
  have hJplane : ∀ x ∈ (matImageCC (1 - P) K).carrier, InPlane (1 - P) 0 x := by
    rintro _ ⟨x, -, rfl⟩
    unfold InPlane; rw [sub_zero, mulVec_mulVec, compl_proj_idem hPP]
  have hbase := rel_disc_of_approx (compl_proj_symm hPs) (compl_proj_idem hPP)
    hq hJplane hc₀V happ
  have hbdiam : EucDiamLe (matImageCC (1 - P) K) (2 * Λ₀ * r₀) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm ((1 - P) *ᵥ x - (1 - P) *ᵥ y) ≤ _
    rw [← mulVec_sub]
    exact le_trans (eucNorm_proj_le (compl_proj_symm hPs) (compl_proj_idem hPP) _)
      (hdiamK x hx y hy)
  have hdepth := design_proj_depth Q (compl_proj_symm hPs) (compl_proj_idem hPP) hV0 hr₀ hΛ₀
    hJplane hbase hbdiam hη₀
  have hb' : basePoint Q P K = 0 + (1 - P) *ᵥ (Q.eval (matImageCC (1 - P) K) - 0) := by
    rw [basePoint, zero_add, sub_zero]
  rw [← hb'] at hdepth
  refine ⟨hdepth, ?_⟩
  have hkn : 1 ≤ k + n := le_trans hF.hk (Nat.le_add_right k n)
  have hbJ := hdepth (basePoint Q P K) (by unfold InPlane; rw [sub_self, mulVec_zero]) (by
    rw [sub_self, eucNorm_zero]; exact (mul_pos (fDepth_pos hkn hΛ₀) hr₀).le)
  obtain ⟨x, hxK, hx⟩ := hbJ
  refine ⟨x, hxK, ?_⟩
  have hPb : (1 - P) *ᵥ basePoint Q P K = basePoint Q P K := by
    rw [basePoint, mulVec_mulVec, compl_proj_idem hPP]
  show P *ᵥ (x - basePoint Q P K) = x - basePoint Q P K
  have e : P *ᵥ (x - basePoint Q P K) = (x - basePoint Q P K) - (1 - P) *ᵥ (x - basePoint Q P K) := by
    rw [sub_mulVec, one_mulVec]; abel
  rw [e, mulVec_sub, show (1 - P) *ᵥ x = basePoint Q P K from hx, hPb, sub_self, sub_zero]

/-- **The ball-free regime.** The frame, the scale bound, a base disc and a diameter bound. -/
structure FrameRegime (c κ Θ β₀ cT Λ₀ : ℝ) (J : CompactConvex (k + n)) : Prop where
  ex : ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
      (ρ RF : ℝ) (x₀ : Fin (k + n) → ℝ) (emin : Fin k → ℝ) (e₀ : Fin k → ℝ) (ρ₀ : ℝ),
    FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
      ewid (rotCC A hA J) emin ≤ 2 * ρ ∧ (∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) ∧
      (∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA J).carrier, eP p = e) ∧
      0 < ρ₀ / (1 + cT) - RF ∧ EucDiamLe J (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)) ∧
      β₀ * ((1 + κ) * ρ) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF)

lemma GeoRegime.frameRegime {c κ Θ β₀ cT Λ₀ ΛS : ℝ} {J : CompactConvex (k + n)}
    (hJ : GeoRegime c κ Θ β₀ cT Λ₀ ΛS J) : FrameRegime c κ Θ β₀ cT Λ₀ J := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, e₀, ρ₀, -, -, hF, hRFκ, hemin, hw, hx₀, hdisc, -, -, hr₀,
    hdiam, -, hβ⟩ := hJ.ex
  exact ⟨⟨A, hA, aF, ρ, RF, x₀, emin, e₀, ρ₀, hF, hRFκ, hemin, hw, hx₀, hdisc, hr₀, hdiam, hβ⟩⟩

set_option maxHeartbeats 2000000 in
/-- **The tail-free regime from the ball-free one.** -/
theorem gapRegime0_of_frame (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s cT Λ₀ : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hcT : (24 * k * Real.sqrt (n + 2) * κ + c * (1 + κ) / 200) / 2 ≤ cT)
    (hΛ₀ : 1 ≤ Λ₀) (hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀)
    {J : CompactConvex (k + n)} (hJ : FrameRegime c κ Θ β₀ cT Λ₀ J) :
    GapRegime0 D Q c κ Θ β₀ J := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, e₀, ρ₀, hF, hRFκ, hemin, hw, hx₀, hdisc, hr₀, hdiam,
    hβ⟩ := hJ.ex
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
  have htJ₀ : tsel c k J₀ = t := tsel_translate c k J (-x₀)
  have hFJ₀ := frameHyp_translate hA hF (-x₀)
  have hJ₀B : ∀ p ∈ J₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  obtain ⟨hE, -⟩ := design_conds hA hk ht hP.hΘ hJ₀B hP.hE1 hP.hBE1 hP.hκd
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) (mul_pos hc hρ)
      (by linarith only [hRFκ]) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hσ := sigma_mono hq2 hP.hσ1
  have hcT' : (24 * k * Real.sqrt (n + 2) * RF + t / 200) / (2 * ρ) ≤ cT := by
    rw [div_le_iff₀ (by linarith)]
    have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 := mul_le_mul_of_nonneg_right hcT (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + c * (1 + κ) / 200) / 2 * (2 * ρ) =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + c * (1 + κ) * ρ / 200 := by field_simp; ring
    linarith only [h1, h2, e, ht_hi]
  have hdisc₀ := disc_translate hA hdisc (-x₀)
  have hdiam₀ : EucDiamLe J₀ (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm (x + -x₀ - (y + -x₀)) ≤ _
    rw [show x + -x₀ - (y + -x₀) = x - y by abel]; exact hdiam x hx y hy
  obtain ⟨hd₀, hne₀⟩ := gapCore_frame hP.hR hP.hh hP.hε D Q hA hFJ₀ hσ hJ₀B hE hcT'
    hdisc₀ hr₀ hΛ₀ hdiam₀ hη₀
  rw [← htJ₀] at hd₀ hne₀
  have hne := designSel_slice_translate D Q c k J₀ x₀ hne₀
  have hd := designSel_depth_translate D Q c k J₀ x₀ hd₀
  rw [hJ₀, translateCC_neg] at hne hd
  have hβ' : β₀ * rho J k ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) :=
    (mul_le_mul_of_nonneg_left hρhi hP.hβ₀.le).trans hβ
  exact { frame := ⟨A, hA, aF, ρ, RF, x₀, emin, hF, hRFκ, hemin, hw, hx₀⟩,
          core := ⟨hne, fun y hy hyb => hd y hy (hyb.trans hβ')⟩ }

end BallFree

/-- The class of the step: bodies in the regime whose slices lie in `Reg`. -/
def StepReg (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c κ Θ β₀ : ℝ) (Reg : CompactConvex (k + n) → Prop) (J : CompactConvex (k + n)) : Prop :=
  GapRegime0 D Q c κ Θ β₀ J ∧ ∀ h, Reg (sliceCCP (designProj D k J (tsel c k J))
    (basePoint Q (designProj D k J (tsel c k J)) J) J h)

open Classical in
/-- The step selector: `designSelT D Q σ c k` on the class, the design point `q(J)` elsewhere
(the fallback is never used by the selectors, but keeps the step free of the Steiner point). -/
noncomputable def stepSel (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (c κ Θ β₀ : ℝ)
    (Reg : CompactConvex (k + n) → Prop) (J : CompactConvex (k + n)) : Fin (k + n) → ℝ :=
  if StepReg D Q c κ Θ β₀ Reg J then designSelT D Q σ c k J else Q.eval J

/-- The step constant `C' = CBT(C) + 2 proxAT / κ + c_m`. -/
noncomputable def stepConst (k n : ℕ) (η C c κ κd Θ β₀ s : ℝ) : ℝ :=
  CBT k n η C 1 c κ κd Θ β₀ s + 2 * (proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) / κ) +
    steinerConst (k + n)

lemma stepReg_translate {D : GaussDesignData (k + n) R h ε} {Q : RationalDesign (k + n) η}
    {c κ Θ β₀ : ℝ} {Reg : CompactConvex (k + n) → Prop}
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    {J : CompactConvex (k + n)} (hJ : StepReg D Q c κ Θ β₀ Reg J) (a : Fin (k + n) → ℝ) :
    StepReg D Q c κ Θ β₀ Reg (translateCC J a) :=
  ⟨gapRegime0_translate hJ.1 a, designSel_reg_translate D Q c k J a Reg hReg hJ.2⟩

/-- Bodies in the ball-free regime whose slices lie in `Reg` are in the step class. -/
theorem stepReg_of_frame (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s cT Λ₀ : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hcT : (24 * k * Real.sqrt (n + 2) * κ + c * (1 + κ) / 200) / 2 ≤ cT)
    (hΛ₀ : 1 ≤ Λ₀) (hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀)
    {Reg : CompactConvex (k + n) → Prop} {J : CompactConvex (k + n)}
    (hJ : FrameRegime c κ Θ β₀ cT Λ₀ J)
    (hS : ∀ h, Reg (sliceCCP (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J h)) :
    StepReg D Q c κ Θ β₀ Reg J :=
  ⟨gapRegime0_of_frame D Q hP hcT hΛ₀ hη₀ hJ, hS⟩

/-- **Theorem 12.3, one level.** The step preserves Lipschitz tails. -/
theorem LipTail.step {D : GaussDesignData (k + n) R h ε} {Q : RationalDesign (k + n) η}
    {σ : CompactConvex (k + n) → Fin (k + n) → ℝ} {Reg : CompactConvex (k + n) → Prop} {C : ℝ}
    (hσ : LipTail (k + n) σ Reg C) {c κ κd Θ β₀ s : ℝ}
    (hP : GapParams k n R h ε η c κ κd Θ β₀ s) :
    LipTail (k + n) (stepSel D Q σ c κ Θ β₀ Reg) (StepReg D Q c κ Θ β₀ Reg)
      (stepConst k n η C c κ κd Θ β₀ s) where
  hC := by
    have hκ := hP.hκ
    have h1 := CBT_nonneg hP hσ.hC zero_le_one
    have h2 := proxAT_nonneg (m := k + n) (k := k) (n := n) (Λ := Θ * (c * (1 + κ))) hP.hη
      zero_le_one (s_nonneg hP) hκ hP.hκd (by have := hP.hΘ; have := hP.hc; positivity)
    have h3 := steinerConst_nonneg (k + n)
    unfold stepConst; positivity
  reg := fun S a hS => stepReg_translate hσ.reg hS a
  trans := by
    intro S a
    by_cases hS : StepReg D Q c κ Θ β₀ Reg S
    · have hSa := stepReg_translate hσ.reg hS a
      unfold stepSel
      rw [if_pos hS, if_pos hSa]
      exact designSelT_translate D Q σ hσ.trans c k S a hS.1.core.ne
    · have hSa : ¬ StepReg D Q c κ Θ β₀ Reg (translateCC S a) := by
        intro h'
        apply hS
        have := stepReg_translate hσ.reg h' (-a)
        rwa [show translateCC (translateCC S a) (-a) = S by
          simpa using translateCC_neg S (-a)] at this
      unfold stepSel
      rw [if_neg hS, if_neg hSa]
      exact Q.eval_translate S a
  lip := by
    intro S S' d hS hS' hd hH
    unfold stepSel
    rw [if_pos hS, if_pos hS']
    exact designSelT_lipschitz D Q σ Reg hσ.hC zero_le_one zero_le_one hσ.reg hσ.trans
      (fun S S' d hR hR' hd hH => hσ.lip S S' d hR hR' hd hH)
      (fun S hR _ _ hz _ => member_tail_norm (hσ.mem S hR) hz)
      (fun S hR _ _ hdiam => member_tail_prox (hσ.mem S hR) hdiam)
      hP hS.1 hS'.1 hd hH hS.2 hS'.2
  mem := by
    intro S hS
    unfold stepSel
    rw [if_pos hS]
    exact gapSelT_mem Q σ (designProj_mul_self D k S _) S hS.1.core.ne
      (hσ.mem _ (hS.2 hS.1.core.ne))

section Transport

variable {m m' : ℕ}

/-- Coordinates relabelled by `τ : Fin m' ≃ Fin m`. -/
def tvec (τ : Fin m' ≃ Fin m) (z : Fin m → ℝ) : Fin m' → ℝ := fun i => z (τ i)

lemma tvec_add (τ : Fin m' ≃ Fin m) (z w : Fin m → ℝ) : tvec τ (z + w) = tvec τ z + tvec τ w := rfl
lemma tvec_sub (τ : Fin m' ≃ Fin m) (z w : Fin m → ℝ) : tvec τ (z - w) = tvec τ z - tvec τ w := rfl

lemma tvec_symm_tvec (τ : Fin m' ≃ Fin m) (z : Fin m → ℝ) : tvec τ.symm (tvec τ z) = z := by
  funext i; simp [tvec]

lemma eucNorm_tvec (τ : Fin m' ≃ Fin m) (z : Fin m → ℝ) : eucNorm (tvec τ z) = eucNorm z := by
  unfold eucNorm eucNormSq tvec
  congr 1
  exact Equiv.sum_comp τ (fun j => z j ^ 2)

/-- A body with relabelled coordinates. -/
noncomputable def transportCC (τ : Fin m' ≃ Fin m) (S : CompactConvex m) : CompactConvex m' where
  carrier := tvec τ '' S.carrier
  nonempty := S.nonempty.image _
  isCompact := S.isCompact.image (continuous_pi fun i => continuous_apply _)
  convex := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    exact ⟨a • p + b • q, S.convex hp hq ha hb hab, by funext i; simp [tvec]⟩

lemma transportCC_translate (τ : Fin m' ≃ Fin m) (S : CompactConvex m) (a : Fin m → ℝ) :
    transportCC τ (translateCC S a) = translateCC (transportCC τ S) (tvec τ a) := by
  apply CompactConvex.ext'
  ext p; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨tvec τ x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + a, ⟨x, hx, rfl⟩, rfl⟩

lemma hausdorff_transport (τ : Fin m' ≃ Fin m) {S L : CompactConvex m} {d : ℝ}
    (h : EucHausdorffLe S L d) : EucHausdorffLe (transportCC τ S) (transportCC τ L) d := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact ⟨tvec τ y, ⟨y, hy, rfl⟩, by rw [← tvec_sub, eucNorm_tvec]; exact hxy⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h.2 y hy
    exact ⟨tvec τ x, ⟨x, hx, rfl⟩, by rw [← tvec_sub, eucNorm_tvec]; exact hxy⟩

/-- **Relabelling a level.** A Lipschitz tail in the coordinates `Fin m'` gives one in `Fin m`. -/
theorem LipTail.transport (τ : Fin m' ≃ Fin m) {σ : CompactConvex m' → Fin m' → ℝ}
    {Reg : CompactConvex m' → Prop} {C : ℝ} (hσ : LipTail m' σ Reg C) :
    LipTail m (fun S => tvec τ.symm (σ (transportCC τ S))) (fun S => Reg (transportCC τ S)) C where
  hC := hσ.hC
  reg := fun S a hS => by
    show Reg (transportCC τ (translateCC S a))
    rw [transportCC_translate]; exact hσ.reg _ _ hS
  trans := fun S a => by
    show tvec τ.symm (σ (transportCC τ (translateCC S a))) = _
    rw [transportCC_translate, hσ.trans, tvec_add, tvec_symm_tvec]
  lip := fun S L d hS hL hd hH => by
    show eucNorm (tvec τ.symm _ - tvec τ.symm _) ≤ _
    rw [← tvec_sub, eucNorm_tvec]
    exact hσ.lip _ _ d hS hL hd (hausdorff_transport τ hH)
  mem := fun S hS => by
    obtain ⟨x, hx, hxe⟩ := hσ.mem _ hS
    show tvec τ.symm (σ (transportCC τ S)) ∈ S.carrier
    rw [← hxe, tvec_symm_tvec]; exact hx

end Transport

/-- **The recursion of Theorem 12.3.** Selectors built from the Steiner point by finitely many
design steps, each with its own gap index `k`, design and parameters, in a fixed ambient
dimension `k + n`. -/
inductive Recursive : (m : ℕ) → (CompactConvex m → Fin m → ℝ) → (CompactConvex m → Prop) → ℝ →
    Prop
  | base (m : ℕ) : Recursive m steinerPoint (fun _ => True) (steinerConst m)
  | step {k n R : ℕ} {h ε η : ℝ} (D : GaussDesignData (k + n) R h ε)
      (Q : RationalDesign (k + n) η) {σ : CompactConvex (k + n) → Fin (k + n) → ℝ}
      {Reg : CompactConvex (k + n) → Prop} {C : ℝ} (c κ κd Θ β₀ s : ℝ)
      (hP : GapParams k n R h ε η c κ κd Θ β₀ s) :
      Recursive (k + n) σ Reg C →
      Recursive (k + n) (stepSel D Q σ c κ Θ β₀ Reg) (StepReg D Q c κ Θ β₀ Reg)
        (stepConst k n η C c κ κd Θ β₀ s)
  /-- Relabelling the coordinates between levels (a change of the splitting `k + n`). -/
  | transport {m m' : ℕ} (τ : Fin m' ≃ Fin m) {σ : CompactConvex m' → Fin m' → ℝ}
      {Reg : CompactConvex m' → Prop} {C : ℝ} :
      Recursive m' σ Reg C →
      Recursive m (fun S => tvec τ.symm (σ (transportCC τ S))) (fun S => Reg (transportCC τ S)) C

/-- **Theorem 12.3(i)–(ii).** Every recursive selector is translation equivariant, selects a
point of each body of its class, and is Lipschitz on its class with its recursive constant. -/
theorem Recursive.lipTail {m : ℕ} {σ : CompactConvex m → Fin m → ℝ}
    {Reg : CompactConvex m → Prop} {C : ℝ} (hr : Recursive m σ Reg C) : LipTail m σ Reg C := by
  induction hr with
  | base m => exact LipTail.steiner m
  | step D Q c κ κd Θ β₀ s hP _ ih => exact ih.step hP
  | transport τ _ ih => exact ih.transport τ

end GapRecursion
end DefinableSelector
