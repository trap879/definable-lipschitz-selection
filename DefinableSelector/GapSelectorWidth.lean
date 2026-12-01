import DefinableSelector.GapSelectorBox
import DefinableSelector.InballWidth

/-!
# DefinableSelector.GapSelectorWidth

**Theorem 10.4 with the width form of (G2).** `GeoRegime` asked for a disc of radius `ρ₀` in the
base projection `π_E(AJ)` (the inradius form of (G2)). Here the disc is derived from the minimal
half-width `ρ` of the base, which `FrameHyp` already contains (`hbase : 2ρ|v| ≤ w_P(v)`):

* `supp_eImageCC`, `ewid_eq_cw_eImage`: the base width `w_P(v)` is the width of the projection
  `π_E(AJ) ⊆ ℝ^k` in direction `v`;
* `disc_of_base`: by `InballWidth.exists_ball_of_width`, `π_E(AJ)` contains a disc of radius
  `2ρ/(k+1)`;
* `WidthRegime`: `GeoRegime` without the disc field, with `ρ₀ = 2ρ/(k+1)`;
  `geoRegime_of_width` proves `GeoRegime` from it;
* `box_widthRegime`: the box `[-1, 1]^k × [-κ/n, κ/n]^n` lies in `WidthRegime`;
* `theorem_10_4_width`: Theorem 10.4 (i)+(ii) on `WidthRegime`, with the regime nonempty.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector
namespace GapSelectorWidth

open EuclideanGeometry GaussianSteiner ConeFrame RotatedFrame RationalDesigns SingleGapSelector
  GapSelectorLipschitz GapFrameBounds GapFrameLipschitz SelectorScale GapSelectorDesign
  GapSelectorTheorem GapSelectorParams GapSelectorRegime GapSelectorBox IntrinsicWidths
  SubspaceSteiner InballWidth

variable {k n : ℕ}

section Projection

/-- The base projection `π_E(K) ⊆ ℝ^k`. -/
noncomputable def eImageCC (K : CompactConvex (k + n)) : CompactConvex k where
  carrier := eP '' K.carrier
  nonempty := K.nonempty.image _
  isCompact := K.isCompact.image (continuous_pi fun i => continuous_apply _)
  convex := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    exact ⟨a • p + b • q, K.convex hp hq ha hb hab, by funext i; simp [eP]⟩

lemma dot_eP (p : Fin (k + n) → ℝ) (v : Fin k → ℝ) :
    dot (eP p) v = dot p (Fin.append v 0) := by
  rw [dot_comm p, dot_append, dot_zero_left, add_zero, dot_comm]

lemma supp_eImageCC (K : CompactConvex (k + n)) (v : Fin k → ℝ) :
    supp (eImageCC K) v = supp K (Fin.append v 0) := by
  unfold supp
  congr 1
  show (fun x => dot x v) '' (eP '' K.carrier) = _
  rw [Set.image_image]
  exact Set.image_congr fun p _ => dot_eP p v

lemma ewid_eq_cw_eImage (K : CompactConvex (k + n)) (v : Fin k → ℝ) :
    ewid K v = supp (eImageCC K) v + supp (eImageCC K) (-v) := by
  rw [supp_eImageCC, supp_eImageCC]
  unfold ewid cw
  congr 2
  rw [← append_neg, neg_zero]

/-- **The disc from the base width.** If `2ρ|v| ≤ w_P(v)` for all `v`, the base projection
contains a disc of radius `2ρ/(k+1)`. -/
theorem disc_of_base (hk : 1 ≤ k) (K : CompactConvex (k + n)) {ρ : ℝ}
    (hb : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) :
    ∃ e₀ : Fin k → ℝ, ∀ e, eucNorm (e - e₀) ≤ 2 * ρ / ((k : ℝ) + 1) →
      ∃ p ∈ K.carrier, eP p = e := by
  obtain ⟨e₀, he₀⟩ := exists_ball_of_width (by omega) (eImageCC K) (w := 2 * ρ) fun u hu => by
    have := hb u
    rw [eucNorm_of_sphere hu, mul_one, ewid_eq_cw_eImage] at this
    exact this
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨p, hp, hpe⟩ := he₀ he
  exact ⟨p, hp, hpe⟩

end Projection

section Regime

/-- **The width-form regime** of Theorem 10.4: `GeoRegime` with the disc field dropped and
`ρ₀ = 2ρ/(k+1)` (the minimal half-width `ρ` of the base is part of `FrameHyp`). -/
structure WidthRegime (c κ Θ β₀ cT Λ₀ ΛS : ℝ) (J : CompactConvex (k + n)) : Prop where
  ex : ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
      (ρ RF : ℝ) (x₀ : Fin (k + n) → ℝ) (emin : Fin k → ℝ) (a : Fin (k + n) → ℝ) (rF : ℝ),
    FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
      ewid (rotCC A hA J) emin ≤ 2 * ρ ∧ (∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) ∧
      0 < rF ∧ closedEucBall a rF ⊆ J.carrier ∧
      0 < 2 * ρ / ((k : ℝ) + 1) / (1 + cT) - RF ∧
      EucDiamLe J (2 * Λ₀ * (2 * ρ / ((k : ℝ) + 1) / (1 + cT) - RF)) ∧
      (1 + cT) * (2 * RF) ≤ 2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * rF) ∧
      β₀ * ((1 + κ) * ρ) ≤ fDepth (k + n) Λ₀ * (2 * ρ / ((k : ℝ) + 1) / (1 + cT) - RF)

theorem geoRegime_of_width {c κ Θ β₀ cT Λ₀ ΛS : ℝ} {J : CompactConvex (k + n)}
    (hJ : WidthRegime c κ Θ β₀ cT Λ₀ ΛS J) : GeoRegime c κ Θ β₀ cT Λ₀ ΛS J := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, a, rF, hF, hRFκ, hemin, hw, hx₀, hrF, hball, hr₀, hdiam,
    hsl, hβ⟩ := hJ.ex
  obtain ⟨e₀, hdisc⟩ := disc_of_base hF.hk (rotCC A hA J) hF.hbase
  exact ⟨⟨A, hA, aF, ρ, RF, x₀, emin, e₀, 2 * ρ / ((k : ℝ) + 1), a, rF, hF, hRFκ, hemin, hw, hx₀,
    hdisc, hrF, hball, hr₀, hdiam, hsl, hβ⟩⟩

/-- **The box lies in the width-form regime.** -/
theorem box_widthRegime (hk : 1 ≤ k) (hn : 1 ≤ n) {κ cT Θ β₀ Λ₀ ΛS : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hcT : 0 ≤ cT) (hκT : κ ≤ 1 / (((k : ℝ) + 1) * (1 + cT)))
    (hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2 ≤ 1 / 4)
    (hΘ : 4 * ((k + n : ℕ) : ℝ) ≤ Θ) (hΛ₀1 : 1 ≤ Λ₀)
    (hΛ₀ : ((k + n : ℕ) : ℝ) * ((k : ℝ) + 1) * (1 + cT) ≤ Λ₀)
    (hsl : (1 + cT) * n * (2 * Λ₀ + fDepth (k + n) Λ₀) ≤ ΛS * fDepth (k + n) Λ₀)
    (hβ : β₀ ≤ fDepth (k + n) Λ₀ / (2 * ((k : ℝ) + 1) * (1 + cT))) (hβ0 : 0 ≤ β₀) :
    WidthRegime (k := k) (n := n) (1 / 4) κ Θ β₀ cT Λ₀ ΛS
      (boxCC k n (κ / n) (by positivity)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ κ / n := by positivity
  have hr1 : κ / n ≤ 1 := by
    rw [div_le_one hn0]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set J := boxCC k n (κ / n) hr with hJ
  have hb : ∀ v, 2 * 1 * eucNorm v ≤ ewid (rotCC 1 isOrthMat_one J) v := by
    rw [rotCC_one]; exact box_base hr hr1
  have hthin : ThinF (rotCC 1 isOrthMat_one J) 0 κ := by
    rw [rotCC_one]; exact box_thin hr hn hκ.le rfl
  have hw : ewid (rotCC 1 isOrthMat_one J) (emin hk) ≤ 2 * 1 := by
    rw [rotCC_one]; exact box_emin hr hk
  have hlo := rho_ge_of_base isOrthMat_one hk hb
  have hhi := rho_le_of_thin isOrthMat_one hthin hκ.le (eucNorm_emin hk) hw
  set t := tsel (1 / 4) k J with htd
  have hte : t = 1 / 4 * rho J k := rfl
  have ht_lo : 1 / 4 ≤ t := by rw [hte]; linarith
  have ht_hi : t ≤ (1 + κ) / 4 := by rw [hte]; linarith
  have ht : 0 < t := by linarith
  have hq : 2 * κ / t ≤ 8 * κ := by
    rw [div_le_iff₀ ht]; nlinarith
  have hF : FrameHyp (rotCC 1 isOrthMat_one J) 0 1 κ t :=
    { hk := hk, hn := hn, hρ := one_pos, hbase := hb, hthin := hthin, hRF := hκ.le, ht := ht,
      htρ := by linarith, hsmall := small_mono (by positivity) hq hsm }
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc1 : 0 < 1 + cT := by linarith
  set g₀ : ℝ := 1 / (((k : ℝ) + 1) * (1 + cT)) with hg₀
  have hg0 : 0 < g₀ := by positivity
  have hρ₀ : 2 * 1 / ((k : ℝ) + 1) / (1 + cT) = 2 * g₀ := by
    rw [hg₀]; field_simp
  have hgap : g₀ ≤ 2 * 1 / ((k : ℝ) + 1) / (1 + cT) - κ := by rw [hρ₀]; linarith
  have hf := fDepth_pos (show 1 ≤ k + n by omega) hΛ₀1
  refine ⟨⟨1, isOrthMat_one, 0, 1, κ, 0, emin hk, 0, κ / n, hF, by rw [mul_one],
    eucNorm_emin hk, hw, ?_, by positivity, box_ball hr hr1, by linarith, ?_, ?_, ?_⟩⟩
  · intro p hp
    rw [sub_zero]
    have h1 := box_norm hr hr1 hp
    have h2 : Θ * (1 / 4) ≤ Θ * t := mul_le_mul_of_nonneg_left ht_lo (by linarith)
    linarith
  · intro x hx y hy
    have h1 := diam_of_bound (fun p hp => box_norm hr hr1 hp) x hx y hy
    have h2 : ((k + n : ℕ) : ℝ) ≤ Λ₀ * g₀ := by
      rw [hg₀, mul_one_div, le_div_iff₀ (by positivity)]
      linarith [show ((k + n : ℕ) : ℝ) * (((k : ℝ) + 1) * (1 + cT)) =
        ((k + n : ℕ) : ℝ) * ((k : ℝ) + 1) * (1 + cT) by ring]
    have h3 : Λ₀ * g₀ ≤ Λ₀ * (2 * 1 / ((k : ℝ) + 1) / (1 + cT) - κ) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith
  · have hden : 0 < 2 * Λ₀ + fDepth (k + n) Λ₀ := by linarith
    have e : 2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * (κ / n)) =
        2 * κ * (ΛS * fDepth (k + n) Λ₀) / ((2 * Λ₀ + fDepth (k + n) Λ₀) * n) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : ℝ) ≤ 2 * κ)
    calc (1 + cT) * (2 * κ) * ((2 * Λ₀ + fDepth (k + n) Λ₀) * n)
        = 2 * κ * ((1 + cT) * n * (2 * Λ₀ + fDepth (k + n) Λ₀)) := by ring
      _ ≤ 2 * κ * (ΛS * fDepth (k + n) Λ₀) := this
  · rw [mul_one]
    have h1 : β₀ * (1 + κ) ≤ β₀ * 2 := mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h2 : β₀ * 2 ≤ fDepth (k + n) Λ₀ * g₀ := by
      have e : fDepth (k + n) Λ₀ * g₀ =
          2 * (fDepth (k + n) Λ₀ / (2 * ((k : ℝ) + 1) * (1 + cT))) := by
        rw [hg₀]; field_simp; ring
      rw [e]; linarith
    have h3 : fDepth (k + n) Λ₀ * g₀ ≤
        fDepth (k + n) Λ₀ * (2 * 1 / ((k : ℝ) + 1) / (1 + cT) - κ) :=
      mul_le_mul_of_nonneg_left hgap hf.le
    linarith

end Regime

section Main

variable (k n)

/-- **Theorem 10.4 with the width form of (G2), with a nonempty regime.** For `k, n ≥ 1`,
`c_T > 1/1600`, `Λ₀ ≥ (k+n)(k+1)(1+c_T)`, `Λ_S` with `(1+c_T) n (2Λ₀ + f) ≤ Λ_S f`
(`f = f_{k+n}(Λ₀)`), `Θ ≥ 4(k+n)` and `0 < β₀ ≤ f/(2(k+1)(1+c_T))`, there are designs and a
`κ > 0` such that (i) `s(K) ∈ K` and (ii) `|s(K) - s(L)| ≤ Kdim(k, n) d_H(K, L)` on
`WidthRegime (1/4) κ Θ β₀ c_T Λ₀ Λ_S`, and this regime contains the box
`[-1, 1]^k × [-κ/n, κ/n]^n`. -/
theorem theorem_10_4_width (hk : 1 ≤ k) (hn : 1 ≤ n) {Θ β₀ cT Λ₀ ΛS : ℝ} (hβ₀ : 0 < β₀)
    (hcT : 1 / 1600 < cT) (hΛ₀1 : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS) (hΘ : 4 * ((k + n : ℕ) : ℝ) ≤ Θ)
    (hΛ₀ : ((k + n : ℕ) : ℝ) * ((k : ℝ) + 1) * (1 + cT) ≤ Λ₀)
    (hsl : (1 + cT) * n * (2 * Λ₀ + fDepth (k + n) Λ₀) ≤ ΛS * fDepth (k + n) Λ₀)
    (hβ : β₀ ≤ fDepth (k + n) Λ₀ / (2 * ((k : ℝ) + 1) * (1 + cT))) :
    ∃ (R : ℕ) (h ε η κ : ℝ) (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η),
      0 < κ ∧
      (∃ K : CompactConvex (k + n), WidthRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K) ∧
      (∀ K : CompactConvex (k + n), WidthRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        designSel D Q (1 / 4) k K ∈ K.carrier) ∧
      ∀ (K L : CompactConvex (k + n)) (δ : ℝ), WidthRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        WidthRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS L → 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (designSel D Q (1 / 4) k K - designSel D Q (1 / 4) k L) ≤ Kdim k n * δ := by
  have hkn : 1 ≤ k + n := by omega
  have hm1 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast hkn
  have hΘ1 : 1 ≤ Θ := by linarith
  have hcT0 : 0 ≤ cT := by linarith
  have hf₀ := fDepth_pos hkn hΛ₀1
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
  have ev4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 :=
    ev_small (f := fun κ => κ) continuousAt_id (by norm_num)
  have ev5 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 / (((k : ℝ) + 1) * (1 + cT)) :=
    ev_small (f := fun κ => κ) continuousAt_id (by simp; positivity)
  have ev6 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2) (by fun_prop)
      (by simp)
  obtain ⟨R, h, ε, κ, hh, hε, hκ, ⟨hη₀, hηS, hcT', hκ1, hκT, hsm⟩, ⟨D⟩, ⟨Q⟩, hP, hS⟩ :=
    gap_conditions_exist_ev k n hk hΘ1 hβ₀ _
      (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))).frequently
  have hreg : ∀ J : CompactConvex (k + n), WidthRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS J →
      GapRegime D Q (1 / 4) κ Θ β₀ J := fun J hJ =>
    gapRegime_of_geo D Q hP hcT' hΛ₀1 hΛS hη₀ hηS (geoRegime_of_width hJ)
  exact ⟨R, h, ε, _, κ, D, Q, hκ,
    ⟨_, box_widthRegime hk hn hκ hκ1 hcT0 hκT hsm hΘ hΛ₀1 hΛ₀ hsl hβ hβ₀.le⟩,
    fun K hK => (hreg K hK).mem,
    fun K L δ hK hL hδ hH => designSel_lipschitz_dim D Q hP hS (hreg K hK) (hreg L hL) hδ hH⟩

end Main

end GapSelectorWidth
end DefinableSelector
