import DefinableSelector.GapSelectorParams

/-!
# DefinableSelector.GapSelectorRegime

The regime of Theorem 10.4 from geometric hypotheses.

`GeoRegime` asks, for some orthogonal `A`, for: the frame hypotheses at the selector's scale with
`R_F ≤ κρ` and an `E`-direction of width `≤ 2ρ`; a ball of radius `Θ t(J)` about a point of `J`;
a disc of radius `ρ₀` in `π_E(AJ)` (the inradius form of (G2)); a ball `B(a, r_F) ⊆ J`; the
diameter bound and the slice condition of Theorem 10.4(i); and `β₀ (1+κ) ρ ≤ f_Λ₀ (ρ₀/(1+c_T) - R_F)`.

`gapRegime_of_geo` proves `GapRegime` from it: translate `J` to the origin, apply
`gapSel_mem_frame` (Theorem 10.4(i)), and translate its conclusions back.
`theorem_10_4_ii_geo` is Theorem 10.4(ii) on `GeoRegime`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapSelectorRegime

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorFrame GapSelectorLipschitz GapFrameBounds
  GapFrameLipschitz SelectorScale GapSelectorDesign GapSelectorTheorem GapSelectorParams
  IntrinsicWidths

variable {k n : ℕ}

section Translate

variable {m : ℕ}

lemma translateCC_neg (J : CompactConvex m) (a : Fin m → ℝ) :
    translateCC (translateCC J (-a)) a = J := by
  apply CompactConvex.ext'
  ext p; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show x + -a + a ∈ J.carrier
    rwa [neg_add_cancel_right]
  · intro hp
    exact ⟨p + -a, ⟨p, hp, rfl⟩, by simp⟩

lemma ball_translate {J : CompactConvex m} {a b : Fin m → ℝ} {r : ℝ}
    (h : closedEucBall a r ⊆ J.carrier) : closedEucBall (a + b) r ⊆ (translateCC J b).carrier := by
  intro x hx
  refine ⟨x - b, h ?_, sub_add_cancel x b⟩
  show eucNorm (x - b - a) ≤ r
  have e : x - b - a = x - (a + b) := by abel
  rw [e]; exact hx

lemma disc_translate {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {J : CompactConvex (k + n)} {e₀ : Fin k → ℝ} {ρ₀ : ℝ}
    (h : ∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA J).carrier, eP p = e)
    (b : Fin (k + n) → ℝ) :
    ∀ e, eucNorm (e - (e₀ + eP (A *ᵥ b))) ≤ ρ₀ →
      ∃ p ∈ (rotCC A hA (translateCC J b)).carrier, eP p = e := by
  intro e he
  have he' : eucNorm (e - eP (A *ᵥ b) - e₀) ≤ ρ₀ := by
    have : e - eP (A *ᵥ b) - e₀ = e - (e₀ + eP (A *ᵥ b)) := by abel
    rwa [this]
  obtain ⟨p, hp, hpe⟩ := h _ he'
  rw [rotCC_translate]
  refine ⟨p + A *ᵥ b, ⟨p, hp, rfl⟩, ?_⟩
  show eP p + eP (A *ᵥ b) = e
  rw [hpe]; abel

end Translate

section Regime

variable {R : ℕ} {h ε η : ℝ}

/-- **The geometric regime** of Theorem 10.4. -/
structure GeoRegime (c κ Θ β₀ cT Λ₀ ΛS : ℝ) (J : CompactConvex (k + n)) : Prop where
  ex : ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
      (ρ RF : ℝ) (x₀ : Fin (k + n) → ℝ) (emin : Fin k → ℝ) (e₀ : Fin k → ℝ) (ρ₀ : ℝ)
      (a : Fin (k + n) → ℝ) (rF : ℝ),
    FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
      ewid (rotCC A hA J) emin ≤ 2 * ρ ∧ (∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) ∧
      (∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA J).carrier, eP p = e) ∧
      0 < rF ∧ closedEucBall a rF ⊆ J.carrier ∧ 0 < ρ₀ / (1 + cT) - RF ∧
      EucDiamLe J (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)) ∧
      (1 + cT) * (2 * RF) ≤ 2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * rF) ∧
      β₀ * ((1 + κ) * ρ) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF)

set_option maxHeartbeats 2000000 in
/-- **The regime from geometric hypotheses** (Theorem 10.4(i) supplies the slice, depth and
membership fields). -/
theorem gapRegime_of_geo (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s cT Λ₀ ΛS : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hcT : (24 * k * Real.sqrt (n + 2) * κ + c * (1 + κ) / 200) / 2 ≤ cT)
    (hΛ₀ : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS)
    (hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀)
    (hηS : 2 * ((k + n : ℕ) : ℝ) * η * ΛS ≤ fDepth (k + n) ΛS)
    {J : CompactConvex (k + n)} (hJ : GeoRegime c κ Θ β₀ cT Λ₀ ΛS J) :
    GapRegime D Q c κ Θ β₀ J := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, e₀, ρ₀, a, rF, hF, hRFκ, hemin, hw, hx₀, hdisc, hrF,
    hball, hr₀, hdiam, hsl, hβ⟩ := hJ.ex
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
  -- the body at the origin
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
  have hball₀ := ball_translate (b := -x₀) hball
  have hdiam₀ : EucDiamLe J₀ (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm (x + -x₀ - (y + -x₀)) ≤ _
    rw [show x + -x₀ - (y + -x₀) = x - y by abel]; exact hdiam x hx y hy
  obtain ⟨hd₀, hne₀, hm₀⟩ := gapSel_mem_frame hP.hR hP.hh hP.hε D Q hA hFJ₀ hσ hJ₀B hE hcT'
    hdisc₀ hrF hball₀ hr₀ hΛ₀ hΛS hdiam₀ hsl hη₀ hηS
  -- back to J
  rw [← htJ₀] at hd₀ hne₀ hm₀
  have hne := designSel_slice_translate D Q c k J₀ x₀ hne₀
  have hd := designSel_depth_translate D Q c k J₀ x₀ hd₀
  have hm := designSel_mem_translate D Q c k J₀ x₀ hne₀ hm₀
  rw [hJ₀, translateCC_neg] at hne hd hm
  have hβ' : β₀ * rho J k ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) :=
    (mul_le_mul_of_nonneg_left hρhi hP.hβ₀.le).trans hβ
  exact { frame := ⟨A, hA, aF, ρ, RF, x₀, emin, hF, hRFκ, hemin, hw, hx₀⟩,
          ne := hne, depth := fun y hy hyb => hd y hy (hyb.trans hβ'), mem := hm }

end Regime

section Main

open Filter Topology

variable (k n)

/-- **Theorem 10.4 on the geometric regime.** For every `k ≥ 1`, `n`, `Θ ≥ 1`, `β₀ > 0`,
`c_T > 1/1600`, `Λ₀, Λ_S ≥ 1` there are designs and a `κ > 0` such that the selector
`designSel` (with `c = 1/4`) satisfies (i) `s(K) ∈ K` and (ii) `|s(K) - s(L)| ≤ Kdim(k, n) d_H(K, L)`
on `GeoRegime (1/4) κ Θ β₀ c_T Λ₀ Λ_S`. -/
theorem theorem_10_4_geo (hk : 1 ≤ k) {Θ β₀ cT Λ₀ ΛS : ℝ} (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀)
    (hcT : 1 / 1600 < cT) (hΛ₀ : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS) :
    ∃ (R : ℕ) (h ε η κ : ℝ) (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η),
      0 < κ ∧
      (∀ K : CompactConvex (k + n), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        designSel D Q (1 / 4) k K ∈ K.carrier) ∧
      ∀ (K L : CompactConvex (k + n)) (δ : ℝ), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS L → 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (designSel D Q (1 / 4) k K - designSel D Q (1 / 4) k L) ≤ Kdim k n * δ := by
  have hkn : 1 ≤ k + n := by omega
  have hf₀ := fDepth_pos hkn hΛ₀
  have hfS := fDepth_pos hkn hΛS
  set η₁ : ℝ := 1 / (16 * ((k + n : ℕ) : ℝ) * Θ) with hη₁
  have ev1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀ ≤ fDepth (k + n) Λ₀ :=
    ev_small (f := fun κ => 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀) (by fun_prop) (by simpa)
  have ev2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * ((k + n : ℕ) : ℝ) * (κ * η₁) * ΛS ≤ fDepth (k + n) ΛS :=
    ev_small (f := fun κ => 2 * ((k + n : ℕ) : ℝ) * (κ * η₁) * ΛS) (by fun_prop) (by simpa)
  have ev3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2 ≤ cT :=
    ev_small (f := fun κ => (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2)
      (by fun_prop) (by norm_num; linarith)
  obtain ⟨R, h, ε, κ, hh, hε, hκ, ⟨hη₀, hηS, hcT'⟩, ⟨D⟩, ⟨Q⟩, hP, hS⟩ :=
    gap_conditions_exist_ev k n hk hΘ hβ₀ _ (ev1.and (ev2.and ev3)).frequently
  have hreg : ∀ J : CompactConvex (k + n), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS J →
      GapRegime D Q (1 / 4) κ Θ β₀ J := fun J hJ =>
    gapRegime_of_geo D Q hP hcT' hΛ₀ hΛS hη₀ hηS hJ
  exact ⟨R, h, ε, _, κ, D, Q, hκ, fun K hK => (hreg K hK).mem,
    fun K L δ hK hL hδ hH => designSel_lipschitz_dim D Q hP hS (hreg K hK) (hreg L hL) hδ hH⟩

end Main

end GapSelectorRegime
end DefinableSelector
