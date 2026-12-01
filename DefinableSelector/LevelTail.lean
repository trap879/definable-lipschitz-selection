import DefinableSelector.FlagTree

/-!
# One level with any tail class

`level_reg`: a body sandwiched in a frame between the boxes `(r, W₁)` and `(R_e, W₂)` (half-widths
`r`/`R_e` on a base of size `k`, nonincreasing `W₁ ≤ W₂` on the other `p` coordinates) that meets
the numerical conditions of one level `V` lies in the step class of `V` **for any tail class**
`Tail`, as long as `Tail` holds for every body sandwiched like a re-framed slice. That is, it must
hold between the boxes `(0, μ/4 · W₁)` and `(0, (5/2 + 2s) · W₂)` with
`μ ≥ βr/(2B + βr)`, `B = 2(kR_e + p·t)` and `t ≥ W₂`.

This is the intrinsic Lemma 12.2 for one level (`FlagSW.inv_of_sw`) with the rest of the chain
replaced by an arbitrary class. It lets each level of the adaptive tree use, as its tail, a
selector that is Lipschitz on a whole class of flat bodies rather than a fixed chain.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace LevelTail

open EuclideanGeometry RotatedFrame SpectralGraph GSFrame BackSub FlagSlices ConeFrame
  SingleGapSelector SubspaceSteiner SliceSandwich FlagChain FlagChain.Chain GapRecursion FlagSW
  GaussianSteiner RationalDesigns GaussDesign ConeFrameAccuracy GapSelectorLipschitz GapSelectorDesign

set_option maxHeartbeats 4000000 in
/-- **One level in the sandwich state, with any tail class.** -/
theorem level_reg {k p : ℕ} (V : LevelData k (0 + p)) {S : CompactConvex (k + (0 + p))}
    {A : Matrix (Fin (k + (0 + p))) (Fin (k + (0 + p))) ℝ} {hA : IsOrthMat A}
    {z : Fin (k + (0 + p)) → ℝ} {r Re t : ℝ} {W₁ W₂ : Fin (0 + p) → ℝ}
    (hSW : SW A hA S z (Fin.append (fun _ : Fin k => r) W₁) (Fin.append (fun _ : Fin k => Re) W₂))
    (hr : 0 < r) (hRe : 0 ≤ Re) (hW₁0 : ∀ i, 0 ≤ W₁ i) (hW₁a : ∀ i l, i ≤ l → W₁ l ≤ W₁ i)
    (hW₂a : ∀ i l, i ≤ l → W₂ l ≤ W₂ i) (hW₂t : ∀ i, W₂ i ≤ t) (ht : 0 ≤ t)
    (hns : ((0 + p : ℕ) : ℝ) * V.s ^ 2 ≤ 1 / 4) (hbase : V.s * ∑ i, W₁ i ≤ r)
    (hRF : 2 * ((p : ℝ) * t) ≤ V.κ * r)
    (hBΘ : 2 * (k * Re + (p : ℝ) * t) ≤ V.Θ * V.c * r)
    (hBΛ : 2 * (k * Re + (p : ℝ) * t) ≤ V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r)
    {Tail : CompactConvex (k + (0 + p)) → Prop}
    (hTail : ∀ μ : ℝ, V.β * r / (2 * (2 * (k * Re + (p : ℝ) * t)) + V.β * r) ≤ μ → 0 < μ → μ ≤ 1 →
      ∀ (S' : CompactConvex (k + (0 + p))) (A' : Matrix (Fin (k + (0 + p))) (Fin (k + (0 + p))) ℝ)
        (hA' : IsOrthMat A') (c' : Fin (k + (0 + p)) → ℝ),
        SW A' hA' S' c' (Fin.append (0 : Fin k → ℝ) fun i => μ / 4 * W₁ i)
          (Fin.append (0 : Fin k → ℝ) fun i => (5 / 2 + 2 * V.s) * W₂ i) → Tail S') :
    StepReg V.D V.Q V.c V.κ V.Θ V.β Tail S := by
  set c := Chain.last V with hc
  -- the chain-shaped sandwich, for the level facts
  have hSWc : SW A hA S z (c.winC r (fun _ => 0)) (c.woutC Re (fun _ => 0) t) := by
    refine sw_mono hSW (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun j => ?_) (fun y => ?_) i
      · rw [winC, Fin.append_left, Fin.append_left]
      · rw [winC, Fin.append_right, Fin.append_right]
        refine Fin.addCases (fun j => j.elim0) (fun e => ?_) y
        rw [Fin.append_right]; exact hW₁0 _
    · refine Fin.addCases (fun j => ?_) (fun y => ?_) i
      · rw [woutC, Fin.append_left, Fin.append_left]
      · rw [woutC, Fin.append_right, Fin.append_right]
        refine Fin.addCases (fun j => j.elim0) (fun e => ?_) y
        rw [Fin.append_right]; exact hW₂t _
  have hps : c.psum (fun _ => 0) t = (p : ℝ) * t := by
    rw [hc]; unfold psum; simp
  obtain ⟨x, hx⟩ := S.nonempty
  have hz₀ : A *ᵥ x ∈ (rotCC A hA S).carrier := ⟨x, hx, rfl⟩
  obtain ⟨hthin, hB⟩ := c.thin_outer_of_sw hSWc hz₀
  rw [hps] at hthin hB
  have hs : 0 ≤ V.s := GapSelectorTheorem.s_nonneg V.L.gap
  have hG : LevelGeo V S Tail := by
    refine levelGeo_of c V (c.tdisc_of_sw hSWc) (mem_univ _) hthin (hB · · x hx) hr
      (by positivity) hRF hBΘ hBΛ (Tail := Tail) ?_
    intro T b hne hT hb hd hDv
    have hzK : Aᵀ *ᵥ z ∈ S.carrier := by
      obtain ⟨y, hyS, hye⟩ := hSW.1 0 fun i => by
        rw [Pi.zero_apply, abs_zero]
        refine Fin.addCases (fun j => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact hr.le
        · rw [Fin.append_right]; exact hW₁0 i
      rw [orthEquiv_apply, add_zero] at hye
      rw [← hye, hA.transpose_mulVec_mulVec]; exact hyS
    have ha0 : ∀ i, 0 ≤ (Fin.append (fun _ : Fin k => r) W₁) (Fin.natAdd k i) := by
      intro i; rw [Fin.append_right]; exact hW₁0 i
    have hanti : ∀ i l, i ≤ l → (Fin.append (fun _ : Fin k => r) W₁) (Fin.natAdd k l) ≤
        (Fin.append (fun _ : Fin k => r) W₁) (Fin.natAdd k i) := by
      intro i l hil; rw [Fin.append_right, Fin.append_right]; exact hW₁a i l hil
    have houta : ∀ i l, i ≤ l → (Fin.append (fun _ : Fin k => Re) W₂) (Fin.natAdd k l) ≤
        (Fin.append (fun _ : Fin k => Re) W₂) (Fin.natAdd k i) := by
      intro i l hil; rw [Fin.append_right, Fin.append_right]; exact hW₂a i l hil
    have hbase' : ∀ j, V.s * ∑ i, (Fin.append (fun _ : Fin k => r) W₁) (Fin.natAdd k i) ≤
        (Fin.append (fun _ : Fin k => r) W₁) (Fin.castAdd (0 + p) j) := by
      intro j
      simp only [Fin.append_right, Fin.append_left]
      exact hbase
    have hβr : 0 < V.β * r := mul_pos V.L.gap.hβ₀ hr
    obtain ⟨μ, c', hμlo, hμ0, hμ1, hSW'⟩ := sw_slice hA hSW hs hT hns ha0 hanti hbase' houta hb
      hβr hd (hDv _ hzK) hne
    refine hTail μ hμlo hμ0 hμ1 _ (sliceFrame T * A) (isOrthMat_mul (isOrthMat_sliceFrame T) hA) c' ?_
    simpa only [Fin.append_right] using hSW'
  obtain ⟨A₁, hA₁, aF, x₀, r₁, RF, B, hr₁, hbase₁, hthin₁, hRF0, hRF₁, hB₁, hBΘ₁, hBΛ₁, hS₁⟩ := hG
  exact level_stepReg V.D V.Q V.L hA₁ V.hk V.hn hr₁ hbase₁ hthin₁ hRF0 hRF₁ hB₁ hBΘ₁ hBΛ₁ hS₁

/-- The intrinsic width of the selector scale is at most the min–max width. -/
lemma rho_le_rhoW {m : ℕ} (K : CompactConvex m) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    IntrinsicWidths.rho K j ≤ MinMaxWidth.rhoW K j := by
  unfold IntrinsicWidths.rho
  refine csSup_le (IntrinsicWidths.rho_image_nonempty hjm K) ?_
  rintro _ ⟨V, hV, rfl⟩
  refine le_csSup (MinMaxWidth.bddAbove_widthSet K hj) ⟨V, hV, fun u hu hu1 => ?_⟩
  have hsq : eucNormSq u = 1 := by
    have h := Real.sq_sqrt (eucNormSq_nonneg u)
    unfold eucNorm at hu1
    rw [hu1] at h; linarith
  have := csInf_le (IntrinsicWidths.bddBelow_halfWidth_image K _)
    (⟨u, ⟨hu, hsq⟩, rfl⟩ : (fun u => IntrinsicWidths.width K u / 2) u ∈
      (fun u => IntrinsicWidths.width K u / 2) '' IntrinsicWidths.unitSphereIn V)
  unfold IntrinsicWidths.minHalfWidth
  unfold MinMaxWidth.halfW
  unfold IntrinsicWidths.width at this
  exact this

open GapSelectorTheorem in
/-- **A step lies near the Steiner point:** within `2 proxAT · ρ_k`, for any tail that selects
points of its slices. -/
theorem step_prox {k n R : ℕ} {h ε η : ℝ} {D : GaussDesignData (k + n) R h ε}
    {Q : RationalDesign (k + n) η} {σ : CompactConvex (k + n) → Fin (k + n) → ℝ}
    {Reg : CompactConvex (k + n) → Prop} {C : ℝ} (hσ : LipTail (k + n) σ Reg C)
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {J : CompactConvex (k + n)} (hJ : StepReg D Q c κ Θ β₀ Reg J) :
    eucNorm (stepSel D Q σ c κ Θ β₀ Reg J - steinerPoint J) ≤
      2 * proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) * IntrinsicWidths.rho J k := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, hF, hRFκ, hemin, hw, hx₀⟩ := hJ.1.frame
  have hρ := hF.hρ
  have hκ := hP.hκ
  have hprox := prox_regimeT D Q σ Reg zero_le_one hσ.reg hσ.trans
    (fun S hR _ _ hdiam => member_tail_prox (hσ.mem S hR) hdiam) hP hJ.1.core hA hF hRFκ hemin hw
    hx₀ (δ := 2 * κ * ρ) (by nlinarith) hJ.2
  have hpa : 0 ≤ proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) :=
    proxAT_nonneg (m := k + n) (k := k) (n := n) (Λ := Θ * (c * (1 + κ))) hP.hη zero_le_one
      (s_nonneg hP) hκ hP.hκd (by have := hP.hΘ; have := hP.hc; positivity)
  have hrw := (rho_window hA hF hRFκ hemin hw).1
  unfold stepSel
  rw [if_pos hJ]
  calc eucNorm (designSelT D Q σ c k J - steinerPoint J)
      ≤ proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) / κ * (2 * κ * ρ) := hprox
    _ = 2 * proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) * ρ := by field_simp; ring
    _ ≤ 2 * proxAT (k + n) k n η 1 s κ κd (Θ * (c * (1 + κ))) * IntrinsicWidths.rho J k :=
        mul_le_mul_of_nonneg_left hrw (by positivity)

end LevelTail
end DefinableSelector
