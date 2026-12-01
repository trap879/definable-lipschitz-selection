import DefinableSelector.FlagSlices

/-!
# The three-block flag class is nonempty

* `sF`: the tilt bound `s(κ) = (48k√(n+2) κ + κ(1+2κ)/800)/(2(1-κ))`, which tends to `0`.
* `flagLevel_exists`: for `Θ ≥ 1`, `Λ₀ ≥ 1` and `β₀ ≤ f_m(Λ₀)/(4(k+1))` there are designs and a
  `κ > 0`, satisfying any eventually-true condition on `κ`, for which the level conditions
  `FlagLevel` hold with `c = 1/4`, `κ_d = κ`, `s = s(κ)`, `c_T = 1`.
* `cube3`: the box `[-1,1]^{k₁} × [-r,r]^{k₂} × [-r',r']^{n₃}`; `flag3_cube` puts it in `Flag3`.
* `flag3_theorem`: designs and parameters for both levels for which the three-level selector is
  translation equivariant, selects a point of each body of the flag class, is Lipschitz on it,
  and the class contains a three-scale box.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector
namespace FlagNonvacuity

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector GapSelectorFrame GapRecursion SliceRegime GapSelectorDesign GapSelectorTheorem
  GapSelectorLipschitz SelectorScale IntrinsicWidths GaussDesign RationalDesigns
  GapSelectorRegime GapSelectorParams GapFrameLipschitz GapSelectorBox FlagSlices

variable (k n : ℕ)

/-- The tilt bound `s(κ)`. -/
noncomputable def sF (κ : ℝ) : ℝ :=
  (24 * k * Real.sqrt (n + 2) * (2 * κ) + κ * (1 / 4 * (1 + 2 * κ)) / 200) / (2 * (1 - κ))

lemma sF_continuousAt : ContinuousAt (sF k n) 0 := by
  unfold sF; fun_prop (disch := norm_num)

lemma sF_zero : sF k n 0 = 0 := by simp [sF]

set_option maxHeartbeats 2000000 in
/-- **The level conditions can be met with a small tilt.** -/
theorem flagLevel_exists (hk : 1 ≤ k) {Θ β₀ Λ₀ : ℝ} (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀) (hΛ₀ : 1 ≤ Λ₀)
    (hβ : β₀ ≤ fDepth (k + n) Λ₀ / (4 * ((k : ℝ) + 1)))
    (P : ℝ → Prop) (hPev : ∃ᶠ κ in 𝓝[>] (0 : ℝ), P κ) :
    ∃ (R : ℕ) (h ε κ : ℝ), 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ 1 / (2 * ((k : ℝ) + 1)) ∧ P κ ∧
      sF k n κ ≤ 1 ∧
      Nonempty (GaussDesignData (k + n) R h ε) ∧
      Nonempty (RationalDesign (k + n) (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ)))) ∧
      FlagLevel k n R h ε (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) (1 / 4) κ κ Θ β₀
        (sF k n κ) 1 Λ₀ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set η₁ : ℝ := 1 / (16 * ((k + n : ℕ) : ℝ) * Θ) with hη₁
  have ev1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀ ≤ fDepth (k + n) Λ₀ :=
    ev_small (f := fun κ => 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀) (by fun_prop)
      (by simpa using fDepth_pos (show 1 ≤ k + n by omega) hΛ₀)
  have ev2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2 ≤ 1 :=
    ev_small (f := fun κ => (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2)
      (by fun_prop) (by norm_num)
  have ev3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 / (2 * ((k : ℝ) + 1)) :=
    ev_small (f := fun κ => κ) continuousAt_id (by simp; positivity)
  have ev4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), sF k n κ ≤ 1 :=
    ev_small (sF_continuousAt k n) (by rw [sF_zero]; norm_num)
  have ev5 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      κ * thetaF (sF k n κ) (r1F k n (1 / 4) κ κ) 1 (c1F k n) ≤ 1 :=
    ev_small (f := fun κ => κ * thetaF (sF k n κ) (r1F k n (1 / 4) κ κ) 1 (c1F k n))
      (by unfold thetaF r1F sF; fun_prop (disch := norm_num)) (by simp)
  obtain ⟨R, h, ε, κ, hh, hε, hκ, ⟨⟨hη₀, hcT, hκg, hs1', hθ⟩, hPκ⟩, hD, hQ, hP, -⟩ :=
    gap_conditions_exist_ev k n hk hΘ hβ₀ _
      ((ev1.and (ev2.and (ev3.and (ev4.and ev5)))).and_frequently hPev)
  have hκ1 := hP.hκ1
  have h1κ : 0 < 1 - κ := by linarith
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  -- the new tilt conditions
  have hs1 : (24 * k * Real.sqrt (n + 2) * κ + κ * (1 / 4 * (1 + κ)) / 200) / 2 ≤ sF k n κ := by
    unfold sF
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have h1 : 24 * k * Real.sqrt (n + 2) * κ ≤ 24 * k * Real.sqrt (n + 2) * (2 * κ) := by nlinarith
    have h2 : κ * (1 / 4 * (1 + κ)) / 200 ≤ κ * (1 / 4 * (1 + 2 * κ)) / 200 := by nlinarith
    have h3 : 0 ≤ 24 * k * Real.sqrt (n + 2) * κ + κ * (1 / 4 * (1 + κ)) / 200 := by positivity
    nlinarith
  have hs2 : (24 * k * Real.sqrt (n + 2) * (2 * κ) + κ * (1 / 4 * (1 + 2 * κ)) / 200) /
      (2 * (1 - κ)) ≤ sF k n κ := le_rfl
  have hG : GapParams k n R h ε (κ * η₁) (1 / 4) κ κ Θ β₀ (sF k n κ) :=
    { hR := hP.hR, hh := hP.hh, hε := hP.hε, hη := hP.hη, hc := hP.hc, hc1 := hP.hc1,
      hκ := hP.hκ, hκ1 := hP.hκ1, hκd := hP.hκd, hβ₀ := hP.hβ₀, hΘ := hP.hΘ, hΘ2 := hP.hΘ2,
      h400 := hP.h400, hct := hP.hct, hsm1 := hP.hsm1, hsm2 := hP.hsm2, hσ1 := hP.hσ1,
      hσ2 := hP.hσ2, hE1 := hP.hE1, hE2 := hP.hE2, hΛ := hP.hΛ, hBE1 := hP.hBE1,
      hBE2 := hP.hBE2, hs1 := hs1, hs2 := hs2, hθκ := hθ }
  have hg : 2 / (((k : ℝ) + 1) * (1 + 1)) = 1 / ((k : ℝ) + 1) := by field_simp; ring
  have hf := fDepth_pos (show 1 ≤ k + n by omega) hΛ₀
  refine ⟨R, h, ε, κ, hκ, hκ1, hκg, hPκ, hs1', hD, hQ,
    { gap := hG, hcT := by simpa using hcT, hΛ₀ := hΛ₀, hη₀ := hη₀, hκT := ?_, hβ := ?_ }⟩
  · rw [hg]
    have : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt hk1; linarith
    linarith
  · rw [hg]
    have hhalf : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) - κ := by
      have : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp
      linarith
    have h1 : β₀ * (1 + κ) ≤ β₀ * 2 := mul_le_mul_of_nonneg_left (by linarith) hβ₀.le
    have h2 : β₀ * 2 ≤ fDepth (k + n) Λ₀ * (1 / (2 * ((k : ℝ) + 1))) := by
      have e : fDepth (k + n) Λ₀ * (1 / (2 * ((k : ℝ) + 1))) =
          2 * (fDepth (k + n) Λ₀ / (4 * ((k : ℝ) + 1))) := by field_simp; ring
      rw [e]; linarith
    have h3 := mul_le_mul_of_nonneg_left hhalf hf.le
    linarith

section Cube

variable {k₁ k₂ n₃ : ℕ}

/-- The half side lengths `(1, r, r')` of the three-scale box. -/
def cubeW (r r' : ℝ) : Fin (k₁ + (k₂ + n₃)) → ℝ :=
  Fin.append (fun _ => 1) (Fin.append (fun _ => r) (fun _ => r'))

lemma cubeW_nonneg {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (i : Fin (k₁ + (k₂ + n₃))) :
    0 ≤ cubeW (k₁ := k₁) (k₂ := k₂) (n₃ := n₃) r r' i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [cubeW]
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) j <;> simp [cubeW, hr, hr']

/-- **The three-scale box** `[-1,1]^{k₁} × [-r,r]^{k₂} × [-r',r']^{n₃}`. -/
noncomputable def cube3 (k₁ k₂ n₃ : ℕ) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    CompactConvex (k₁ + (k₂ + n₃)) where
  carrier := Set.pi univ fun i => Icc (-cubeW (k₁ := k₁) (k₂ := k₂) (n₃ := n₃) r r' i) (cubeW r r' i)
  nonempty := ⟨0, fun i _ => by
    have := cubeW_nonneg (k₁ := k₁) (k₂ := k₂) (n₃ := n₃) hr hr' i
    exact ⟨by simp; linarith, by simpa using this⟩⟩
  isCompact := isCompact_univ_pi fun i => isCompact_Icc
  convex := convex_pi fun i _ => convex_Icc _ _

lemma mem_cube3 {r r' : ℝ} {hr : 0 ≤ r} {hr' : 0 ≤ r'} {p : Fin (k₁ + (k₂ + n₃)) → ℝ} :
    p ∈ (cube3 k₁ k₂ n₃ r r' hr hr').carrier ↔ ∀ i, |p i| ≤ cubeW r r' i := by
  show p ∈ Set.pi univ _ ↔ _
  simp only [Set.mem_pi, mem_univ, true_implies, Set.mem_Icc, abs_le]

/-- **The three-scale box is a three-block flag body.** -/
theorem flag3_cube {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hrr : r' ≤ r) (hr1 : r ≤ 1) :
    Flag3 1 r (Real.sqrt ((k₂ + n₃ : ℕ) : ℝ) * r) (Real.sqrt (n₃ : ℝ) * r')
      (Real.sqrt ((k₁ + (k₂ + n₃) : ℕ) : ℝ) * 1) (cube3 k₁ k₂ n₃ r r' hr hr') := by
  refine ⟨1, isOrthMat_one, 0, 0, 0, 0, ?_, ?_, ?_, ?_⟩
  · intro e f₂ he hf₂
    rw [rotCC_one, zero_add, mem_cube3]
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [cubeW] using (abs_apply_le_eucNorm e i).trans he
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) j
      · simpa [cubeW] using (abs_apply_le_eucNorm f₂ j).trans hf₂
      · simpa [cubeW] using hr'
  · intro p hp
    rw [rotCC_one, mem_cube3] at hp
    rw [sub_zero]
    refine eucNorm_le_sqrt_card_mul hr fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun l => ?_) j
    · simpa [cubeW, fP] using hp (Fin.natAdd k₁ (Fin.castAdd n₃ j))
    · have := hp (Fin.natAdd k₁ (Fin.natAdd k₂ l))
      simp [cubeW] at this
      simp only [fP]
      linarith
  · intro z hz
    rw [rotCC_one, mem_cube3] at hz
    rw [sub_zero]
    refine eucNorm_le_sqrt_card_mul hr' fun l => ?_
    simpa [cubeW, fP] using hz (Fin.natAdd k₁ (Fin.natAdd k₂ l))
  · intro p hp
    rw [mem_cube3] at hp
    rw [sub_zero]
    refine eucNorm_le_sqrt_card_mul zero_le_one fun i => ?_
    refine le_trans (hp i) ?_
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [cubeW]
    · refine Fin.addCases (fun j => ?_) (fun l => ?_) j
      · simpa [cubeW] using hr1
      · simp [cubeW]; linarith

end Cube

section Main

set_option maxHeartbeats 4000000 in
/-- **Theorem 12.3 for three-block flags, with a nonempty class.** For `k₁, k₂ ≥ 1` and `n₃` there are
designs and parameters for both levels such that the three-level selector `σ` (design steps at
both cuts, the Steiner point on the last slice) is translation equivariant, lies in `K` and is
Lipschitz on the three-block flag class, and the class contains a three-scale box. -/
theorem flag3_theorem (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n₃ : ℕ) :
    ∃ (R₁ : ℕ) (h₁ ε₁ η₁ : ℝ) (D₁ : GaussDesignData (k₁ + (k₂ + n₃)) R₁ h₁ ε₁)
      (Q₁ : RationalDesign (k₁ + (k₂ + n₃)) η₁) (R₂ : ℕ) (h₂ ε₂ η₂ : ℝ)
      (D₂ : GaussDesignData (k₂ + (k₁ + n₃)) R₂ h₂ ε₂) (Q₂ : RationalDesign (k₂ + (k₁ + n₃)) η₂)
      (c₁ κ₁ κd₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ κd₂ Θ₂ β₂ s₂ cT₂ Λ₂ : ℝ),
      FlagLevel k₁ (k₂ + n₃) R₁ h₁ ε₁ η₁ c₁ κ₁ κd₁ Θ₁ β₁ s₁ cT₁ Λ₁ ∧
      FlagLevel k₂ (k₁ + n₃) R₂ h₂ ε₂ η₂ c₂ κ₂ κd₂ Θ₂ β₂ s₂ cT₂ Λ₂ ∧
      (∃ K, Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K) ∧
      let σ₂ := stepSel D₂ Q₂ steinerPoint c₂ κ₂ Θ₂ β₂ (fun _ => True)
      let σ := stepSel D₁ Q₁ (fun S => tvec blockSwap.symm (σ₂ (transportCC blockSwap S)))
        c₁ κ₁ Θ₁ β₁
        (fun S => StepReg D₂ Q₂ c₂ κ₂ Θ₂ β₂ (fun _ => True) (transportCC blockSwap S))
      let C := stepConst k₁ (k₂ + n₃) η₁
        (stepConst k₂ (k₁ + n₃) η₂ (steinerConst (k₂ + (k₁ + n₃))) c₂ κ₂ κd₂ Θ₂ β₂ s₂)
        c₁ κ₁ κd₁ Θ₁ β₁ s₁
      (∀ (K : CompactConvex (k₁ + (k₂ + n₃))) (a : Fin (k₁ + (k₂ + n₃)) → ℝ),
        σ (translateCC K a) = σ K + a) ∧
      (∀ K, Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K → σ K ∈ K.carrier) ∧
      ∀ (K L : CompactConvex (k₁ + (k₂ + n₃))) (δ : ℝ),
        Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K →
        Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ L → 0 ≤ δ →
        EucHausdorffLe K L δ → eucNorm (σ K - σ L) ≤ C * δ := by
  have hk1 : (0 : ℝ) < (k₁ : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
  have hkn : 1 ≤ k₁ + (k₂ + n₃) := by omega
  have hkn₂ : 1 ≤ k₂ + (k₁ + n₃) := by omega
  set sN := Real.sqrt ((k₂ + n₃ : ℕ) : ℝ) with hsN
  set sm := Real.sqrt ((k₁ + (k₂ + n₃) : ℕ) : ℝ) with hsm
  set s3 := Real.sqrt (n₃ : ℝ) with hs3
  have hsN1 : 1 ≤ sN := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ k₂ + n₃ by omega))
  have hsm1 : 1 ≤ sm := Real.one_le_sqrt.mpr (by exact_mod_cast hkn)
  have hs30 : 0 ≤ s3 := Real.sqrt_nonneg _
  -- level 1 constants
  set Θ₁ : ℝ := 4 * sm with hΘ₁
  set Λ₁ : ℝ := 2 * ((k₁ : ℝ) + 1) * sm with hΛ₁
  have hΘ₁1 : 1 ≤ Θ₁ := by rw [hΘ₁]; linarith
  have hΛ₁1 : 1 ≤ Λ₁ := by rw [hΛ₁]; nlinarith
  set β₁ : ℝ := fDepth (k₁ + (k₂ + n₃)) Λ₁ / (4 * ((k₁ : ℝ) + 1)) with hβ₁
  have hβ₁0 : 0 < β₁ := by have := fDepth_pos hkn hΛ₁1; positivity
  set μ : ℝ := β₁ * 1 / (2 * (sm * 1) + β₁ * 1) with hμ
  have hden : 0 < 2 * (sm * 1) + β₁ * 1 := by linarith
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hden]; linarith
  -- level 2 constants
  set Θ₂ : ℝ := 16 * sN / μ with hΘ₂
  set Λ₂ : ℝ := 8 * ((k₂ : ℝ) + 1) * sN / μ with hΛ₂
  have hΘ₂1 : 1 ≤ Θ₂ := by rw [hΘ₂, le_div_iff₀ hμ0]; linarith
  have hΛ₂1 : 1 ≤ Λ₂ := by rw [hΛ₂, le_div_iff₀ hμ0]; nlinarith
  set β₂ : ℝ := fDepth (k₂ + (k₁ + n₃)) Λ₂ / (4 * ((k₂ : ℝ) + 1)) with hβ₂
  have hβ₂0 : 0 < β₂ := by have := fDepth_pos hkn₂ hΛ₂1; positivity
  obtain ⟨R₂, h₂, ε₂, κ₂, hκ₂, hκ₂h, hκ₂g, -, hs₂1, ⟨D₂⟩, ⟨Q₂⟩, L₂⟩ :=
    flagLevel_exists k₂ (k₁ + n₃) hk₂ hΘ₂1 hβ₂0 hΛ₂1 le_rfl (fun _ => True)
      (Frequently.of_forall fun _ => trivial)
  -- level 1, with a tilt small against level 2
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), sF k₁ (k₂ + n₃) κ ≤ κ₂ * μ / (4 * sN) :=
    ev_small (sF_continuousAt k₁ (k₂ + n₃)) (by rw [sF_zero]; positivity)
  obtain ⟨R₁, h₁, ε₁, κ₁, hκ₁, hκ₁h, hκ₁g, hsκ, hs₁1, ⟨D₁⟩, ⟨Q₁⟩, L₁⟩ :=
    flagLevel_exists k₁ (k₂ + n₃) hk₁ hΘ₁1 hβ₁0 hΛ₁1 le_rfl _ hev.frequently
  set s₁ := sF k₁ (k₂ + n₃) κ₁ with hs₁
  have hs₁0 : 0 ≤ s₁ := s_nonneg L₁.gap
  refine ⟨R₁, h₁, ε₁, _, D₁, Q₁, R₂, h₂, ε₂, _, D₂, Q₂, 1 / 4, κ₁, κ₁, Θ₁, β₁, s₁, 1, Λ₁,
    1 / 4, κ₂, κ₂, Θ₂, β₂, _, 1, Λ₂, L₁, L₂, ?_, flag3_selector hk₁ hk₂ D₁ Q₁ D₂ Q₂ L₁ L₂⟩
  -- the box
  set r : ℝ := κ₁ / sN with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  set r' : ℝ := κ₂ * μ * r / (2 * (s3 + 1)) with hr'
  have hr'0 : 0 ≤ r' := by positivity
  have hκμ : κ₂ * μ ≤ 1 := by nlinarith
  have hrr : r' ≤ r := by
    rw [hr', div_le_iff₀ (by positivity)]
    have : κ₂ * μ * r ≤ 1 * r := mul_le_mul_of_nonneg_right hκμ hr0.le
    nlinarith
  have hg : ∀ (j : ℕ) (κ : ℝ), κ ≤ 1 / (2 * ((j : ℝ) + 1)) →
      1 / (2 * ((j : ℝ) + 1)) ≤ 2 / (((j : ℝ) + 1) * (1 + 1)) - κ := by
    intro j κ hκ
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have : 2 / (((j : ℝ) + 1) * (1 + 1)) = 2 * (1 / (2 * ((j : ℝ) + 1))) := by
      field_simp; ring
    rw [this]; linarith
  have hRF : sN * r = κ₁ := by rw [hr]; field_simp
  refine ⟨cube3 k₁ k₂ n₃ r r' hr0.le hr'0, 1, r, sN * r, s3 * r', sm * 1, one_pos, hr0,
    by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, flag3_cube hr0.le hr'0 hrr hr1⟩
  · rw [hRF, mul_one]
  · rw [hΘ₁]; linarith
  · have h1 := hg k₁ κ₁ hκ₁g
    have h2 : Λ₁ * (1 / (2 * ((k₁ : ℝ) + 1))) = sm := by rw [hΛ₁]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Λ₁)
    linarith
  · have := mul_le_mul hs₁1 hr1 hr0.le zero_le_one
    linarith
  · -- `2 s₁ R_F + R₃ ≤ κ₂ μ r`
    have h1 : 2 * s₁ * (sN * r) ≤ κ₂ * (μ * r) / 2 := by
      have := mul_le_mul_of_nonneg_right hsκ (by positivity : (0 : ℝ) ≤ 2 * (sN * r))
      have e : κ₂ * μ / (4 * sN) * (2 * (sN * r)) = κ₂ * (μ * r) / 2 := by field_simp; ring
      linarith
    have h2 : s3 * r' ≤ κ₂ * (μ * r) / 2 := by
      rw [hr', show s3 * (κ₂ * μ * r / (2 * (s3 + 1))) = κ₂ * (μ * r) / 2 * (s3 / (s3 + 1)) by
        field_simp; ring]
      have : s3 / (s3 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h0 : 0 ≤ κ₂ * (μ * r) / 2 := by positivity
      nlinarith
    show 2 * s₁ * (sN * r) + s3 * r' ≤ κ₂ * (μ * r)
    linarith
  · -- `(1 + s₁) 2R_F ≤ Θ₂ c₂ μ r`
    show (1 + s₁) * (2 * (sN * r)) ≤ Θ₂ * (1 / 4) * (μ * r)
    have e : Θ₂ * (1 / 4) * (μ * r) = 4 * (sN * r) := by rw [hΘ₂]; field_simp; ring
    rw [e]
    have : (1 + s₁) * (2 * (sN * r)) ≤ 2 * (2 * (sN * r)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · -- `(1 + s₁) 2R_F ≤ Λ₂ (g₂ - κ₂) μ r`
    show (1 + s₁) * (2 * (sN * r)) ≤
      Λ₂ * (2 / (((k₂ : ℝ) + 1) * (1 + 1)) - κ₂) * (μ * r)
    have h1 := hg k₂ κ₂ hκ₂g
    have e : Λ₂ * (1 / (2 * ((k₂ : ℝ) + 1))) * (μ * r) = 4 * (sN * r) := by
      rw [hΛ₂]; field_simp; ring
    have h2 : Λ₂ * (1 / (2 * ((k₂ : ℝ) + 1))) * (μ * r) ≤
        Λ₂ * (2 / (((k₂ : ℝ) + 1) * (1 + 1)) - κ₂) * (μ * r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith)) (by positivity)
    have : (1 + s₁) * (2 * (sN * r)) ≤ 2 * (2 * (sN * r)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end Main

end FlagNonvacuity
end DefinableSelector
