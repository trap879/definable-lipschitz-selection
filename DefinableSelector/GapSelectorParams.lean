import DefinableSelector.GapSelectorTheorem

/-!
# DefinableSelector.GapSelectorParams

**Non-vacuity of Theorem 10.4(ii)'s parameter conditions.** For every `k ≥ 1`, `n`, ratio bound
`Θ ≥ 1` and depth constant `β₀ > 0` there are a Gaussian design `(R, h, ε)`, a rational design
tolerance `η > 0` and parameters `c, κ, κ_d, s` satisfying `GapParams` and `GapSmall`, together
with designs `GaussDesignData (k+n) R h ε` and `RationalDesign (k+n) η`.

The choice is `c = 1/4`, `s = 1`, `κ_d = κ`, `η = κ / (16 m Θ)`: every condition in `κ` is
continuous at `κ = 0` and strict there, so all hold for some small `κ > 0` (`ev_small`); the
design conditions then follow from `exists_design_choice` at the larger ratio
`Θ₂ = (Θ(1+κ) + 4κ)/(1-κ)`, by monotonicity of `designErr` and `massLB` in the ratio.
-/

open Set Filter Topology

namespace DefinableSelector
namespace GapSelectorParams

open GaussDesign DesignFrame DesignChange RotatedFrame RationalDesigns GapFrameLipschitz
  GapFrameBounds GapSelectorTheorem GapSelectorDesign

lemma ev_small {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousAt f 0) (h0 : f 0 < b) :
    ∀ᶠ κ in 𝓝[>] (0 : ℝ), f κ ≤ b :=
  nhdsWithin_le_nhds ((hf.eventually (gt_mem_nhds h0)).mono fun _ h => h.le)

lemma designErr_mono (m R : ℕ) {h ε : ℝ} (hh : 0 ≤ h) (s : ℕ) {B B' : ℝ} (hBB : B ≤ B') :
    designErr m R h ε s B 1 ≤ designErr m R h ε s B' 1 := by
  unfold designErr; gcongr

lemma massLB_pos (k : ℕ) (hk : 1 ≤ k) {Θ : ℝ} (hΘ : 0 < Θ) : 0 < massLB k Θ := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  unfold massLB; positivity

lemma massLB_anti (k : ℕ) (hk : 1 ≤ k) {Θ Θ' : ℝ} (hΘ : 0 < Θ) (hΘΘ : Θ ≤ Θ') :
    massLB k Θ' ≤ massLB k Θ := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have hΘ' : 0 < Θ' := hΘ.trans_le hΘΘ
  unfold massLB
  gcongr

lemma lam0_nonneg {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) : 0 ≤ lam0 c L := by
  unfold lam0; positivity

lemma lipR_nonneg {a τ Θ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hΘ : 0 ≤ Θ) : 0 ≤ lipR a τ Θ := by
  unfold lipR
  have hd : 0 < (1 + a) ^ 2 - (1 + a) := by nlinarith
  positivity

variable (k n : ℕ)

set_option maxHeartbeats 2000000 in
/-- **The parameter conditions of Theorem 10.4(ii) can all be met**, together with any extra
condition `P κ` that holds for all small `κ > 0`; the choice is `c = 1/4`, `κ_d = κ`, `s = 1`,
`η = κ / (16 m Θ)`. -/
theorem gap_conditions_exist_ev (hk : 1 ≤ k) {Θ β₀ : ℝ} (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀)
    (P : ℝ → Prop) (hPev : ∃ᶠ κ in 𝓝[>] (0 : ℝ), P κ) :
    ∃ (R : ℕ) (h ε κ : ℝ), 0 < h ∧ 0 < ε ∧ 0 < κ ∧ P κ ∧
      Nonempty (GaussDesignData (k + n) R h ε) ∧
      Nonempty (RationalDesign (k + n) (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ)))) ∧
      GapParams k n R h ε (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) (1 / 4) κ κ Θ β₀ 1 ∧
      GapSmall k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) (1 / 4) κ κ Θ β₀ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + n by omega)
  have hm0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by linarith
  have hΘ0 : 0 < Θ := by linarith
  set m : ℝ := ((k + n : ℕ) : ℝ) with hm
  set η₁ : ℝ := 1 / (16 * m * Θ) with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  set S : ℝ := Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2 with hS
  -- the conditions in κ
  have e1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 / 2 :=
    ev_small (f := fun κ => κ) continuousAt_id (by norm_num)
  have e2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 400 * (k : ℝ) * κ ≤ 1 / 4 :=
    ev_small (f := fun κ => 400 * (k : ℝ) * κ) (by fun_prop) (by simp)
  have e3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 1 / 4 * (1 + 2 * κ) - 51 / 100 * (1 - κ) ≤ 0 :=
    ev_small (f := fun κ => 1 / 4 * (1 + 2 * κ) - 51 / 100 * (1 - κ)) (by fun_prop)
      (by norm_num)
  have e4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (10 * κ / (1 / 4))) ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (10 * κ / (1 / 4))) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp)
  have e5 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (4 * κ / (1 / 4 * (1 - κ)))) ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (4 * κ / (1 / 4 * (1 - κ)))) ^ 2)
      (by fun_prop (disch := norm_num)) (by simp)
  have e6 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (k : ℝ) * (2 * κ / (1 / 4)) * S ≤ 1 / 100 :=
    ev_small (f := fun κ => (k : ℝ) * (2 * κ / (1 / 4)) * S) (by fun_prop (disch := norm_num))
      (by simp)
  have e7 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (k : ℝ) * (4 * κ / (1 / 4 * (1 - κ))) * S ≤ 1 / 100 :=
    ev_small (f := fun κ => (k : ℝ) * (4 * κ / (1 / 4 * (1 - κ))) * S)
      (by fun_prop (disch := norm_num)) (by simp)
  have e8 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (24 * k * Real.sqrt (n + 2) * κ + κ * (1 / 4 * (1 + κ)) / 200) / 2 ≤ 1 :=
    ev_small (f := fun κ => (24 * k * Real.sqrt (n + 2) * κ + κ * (1 / 4 * (1 + κ)) / 200) / 2)
      (by fun_prop) (by simp)
  have e9 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (24 * k * Real.sqrt (n + 2) * (2 * κ) + κ * (1 / 4 * (1 + 2 * κ)) / 200) / (2 * (1 - κ)) ≤ 1 :=
    ev_small (f := fun κ => (24 * k * Real.sqrt (n + 2) * (2 * κ) +
      κ * (1 / 4 * (1 + 2 * κ)) / 200) / (2 * (1 - κ))) (by fun_prop (disch := norm_num))
      (by simp)
  have e10 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ * thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) ≤ 1 :=
    ev_small (f := fun κ => κ * thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n))
      (by unfold thetaF r1F; fun_prop (disch := norm_num)) (by simp)
  have e11 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 24 * k * Real.sqrt (n + 2) * κ + κ / 200 ≤ 1 :=
    ev_small (f := fun κ => 24 * k * Real.sqrt (n + 2) * κ + κ / 200) (by fun_prop) (by simp)
  have e12 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * κ + r1F k n (1 / 4) κ κ ≤ 1 :=
    ev_small (f := fun κ => 2 * κ + r1F k n (1 / 4) κ κ) (by unfold r1F; fun_prop)
      (by simp [r1F])
  have e13 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * m * (κ * η₁) ≤ 1 :=
    ev_small (f := fun κ => 2 * m * (κ * η₁)) (by fun_prop) (by simp)
  have e14 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      (2 * κ + accA 1 (r1F k n (1 / 4) κ κ) 1 κ) ≤ 1 :=
    ev_small (f := fun κ => thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      (2 * κ + accA 1 (r1F k n (1 / 4) κ κ) 1 κ))
      (by unfold thetaF r1F accA; fun_prop (disch := norm_num)) (by simp [accA, r1F])
  have e15 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      (2 * m * (κ * η₁) * (2 * Θ * (1 / 4 * (1 + κ)))) ≤ 1 :=
    ev_small (f := fun κ => thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      (2 * m * (κ * η₁) * (2 * Θ * (1 / 4 * (1 + κ)))))
      (by unfold thetaF r1F; fun_prop (disch := norm_num)) (by simp)
  have e16 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      ((1 + 1) * (2 * (2 * κ))) ≤ 1 :=
    ev_small (f := fun κ => thetaF 1 (r1F k n (1 / 4) κ κ) 1 (c1F k n) *
      ((1 + 1) * (2 * (2 * κ)))) (by unfold thetaF r1F; fun_prop (disch := norm_num)) (by simp)
  have e17 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      2 * κ + accA 1 (r1F k n (1 / 4) κ κ) 1 κ - β₀ * (1 - κ) ≤ 0 :=
    ev_small (f := fun κ => 2 * κ + accA 1 (r1F k n (1 / 4) κ κ) 1 κ - β₀ * (1 - κ))
      (by unfold accA r1F; fun_prop (disch := norm_num)) (by simp [accA, r1F]; linarith)
  have e18 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      2 * (2 * κ) + accA 1 (r2F k n (1 / 4) κ κ) (1 - κ) (2 * κ) - β₀ * (1 - κ) ≤ 0 :=
    ev_small (f := fun κ => 2 * (2 * κ) + accA 1 (r2F k n (1 / 4) κ κ) (1 - κ) (2 * κ) -
      β₀ * (1 - κ)) (by unfold accA r2F; fun_prop (disch := norm_num))
      (by simp [accA, r2F]; linarith)
  obtain ⟨κ, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩,
      hκ⟩, hPκ⟩ :=
    (((e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and (e10.and (e11.and
      (e12.and (e13.and (e14.and (e15.and (e16.and (e17.and e18))))))))))))))))).and
      self_mem_nhdsWithin).and_frequently hPev).exists
  have h1κ : 0 < 1 - κ := by linarith
  -- the design
  set Θ₂ := (Θ * (1 + κ) + κ / (1 / 4)) / (1 - κ) with hΘ₂
  have hΘΘ₂ : Θ ≤ Θ₂ := by
    rw [hΘ₂, le_div_iff₀ h1κ]
    have : 0 ≤ κ / (1 / 4) := by positivity
    nlinarith
  have hΘ₂1 : 1 ≤ Θ₂ := hΘ.trans hΘΘ₂
  set Lφ := lipR (1 / (200 * k)) (10 * κ / (1 / 4)) Θ with hLφ
  have hLφ0 : 0 ≤ Lφ := lipR_nonneg (by positivity) (by positivity) hΘ0.le
  have hM2 := massLB_pos k hk (by linarith : 0 < Θ₂)
  have hMa := massLB_anti k hk hΘ0 hΘΘ₂
  set c₀ := min 1 κ * massLB k Θ₂ / 1000 with hc₀
  have hc₀0 : 0 < c₀ := by have : 0 < min 1 κ := lt_min one_pos hκ; positivity
  have hc₀1 : c₀ ≤ massLB k Θ₂ / 1000 := by
    have := mul_le_mul_of_nonneg_right (min_le_left 1 κ) hM2.le; rw [hc₀]; linarith
  have hc₀κ : c₀ ≤ κ * massLB k Θ₂ / 1000 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 κ) hM2.le; rw [hc₀]; linarith
  obtain ⟨R, hR, h, ε, hh, hε, hd1, hd2⟩ :=
    exists_design_choice (k + n) k (B := Θ₂) (t := 1) (Lφ := Lφ) (c₀ := c₀) (by linarith)
      one_pos hLφ0 hc₀0
  rw [div_one] at hd1 hd2
  have hdE0 := designErr_nonneg (k + n) R hh.le hε.le k (by linarith : (0 : ℝ) ≤ Θ) one_pos
  have hdE20 := designErr_nonneg (k + n) R hh.le hε.le k (by linarith : (0 : ℝ) ≤ Θ₂) one_pos
  have hdmono := designErr_mono (k + n) R (ε := ε) hh.le k hΘΘ₂
  have hEE : designErr (k + n) R h ε k Θ 1 * (1 + Θ) ≤ designErr (k + n) R h ε k Θ₂ 1 * (1 + Θ₂) :=
    mul_le_mul hdmono (by linarith) (by linarith) hdE20
  have hlam0 : 0 ≤ lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R) Lφ * h :=
    mul_nonneg (lam0_nonneg (by positivity) hLφ0) hh.le
  refine ⟨R, h, ε, κ, hh, hε, hκ, hPκ,
    exists_gaussDesign (k + n) R hR hh hε,
    exists_Bk_invariant_rational_design (by omega) (by positivity), ?_, ?_⟩
  · exact
    { hR := hR, hh := hh.le, hε := hε.le, hη := by positivity, hc := by norm_num,
      hc1 := by norm_num, hκ := hκ, hκ1 := h1, hκd := hκ.le, hβ₀ := hβ₀, hΘ := hΘ,
      hΘ2 := hΘ₂1, h400 := h2, hct := by linarith, hsm1 := h4, hsm2 := h5, hσ1 := h6,
      hσ2 := h7,
      hE1 := by linarith,
      hE2 := by rw [← hΘ₂]; linarith,
      hΛ := by
        rw [← hLφ]
        have := mul_le_mul_of_nonneg_left (show 1 + Θ ≤ 1 + Θ₂ by linarith) hlam0
        linarith,
      hBE1 := by
        have : Θ * designErr (k + n) R h ε k Θ 1 ≤ designErr (k + n) R h ε k Θ 1 * (1 + Θ) := by
          nlinarith
        have h' := mul_le_mul_of_nonneg_left hMa hκ.le
        linarith,
      hBE2 := by
        rw [← hΘ₂]
        have : Θ₂ * designErr (k + n) R h ε k Θ₂ 1 ≤
            designErr (k + n) R h ε k Θ₂ 1 * (1 + Θ₂) := by nlinarith
        linarith,
      hs1 := h8,
      hs2 := h9, hθκ := h10 }
  · exact
    { hs := le_rfl, hκdκ := le_rfl, hr1 := h11, hα := h12,
      hηΛ := by
        show 2 * m * (κ * η₁) * (2 * (Θ * (1 / 4 * (1 + κ)))) ≤ κ
        have e : 2 * m * (κ * η₁) * (2 * (Θ * (1 / 4 * (1 + κ)))) = κ * ((1 + κ) / 16) := by
          rw [hη₁]; field_simp; ring
        rw [e]; nlinarith,
      hmη := h13,
      hS1 := h14, hS2 := h15, hS3 := h16,
      hS4 := by linarith, hS5 := by linarith }

/-- **The parameter conditions of Theorem 10.4(ii) can all be met.** -/
theorem gap_conditions_exist (hk : 1 ≤ k) {Θ β₀ : ℝ} (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀) :
    ∃ (R : ℕ) (h ε η c κ κd s : ℝ), 0 < h ∧ 0 < ε ∧ 0 < η ∧
      Nonempty (GaussDesignData (k + n) R h ε) ∧
      Nonempty (RationalDesign (k + n) η) ∧
      GapParams k n R h ε η c κ κd Θ β₀ s ∧ GapSmall k n η c κ κd Θ β₀ s := by
  obtain ⟨R, h, ε, κ, hh, hε, hκ, -, hD, hQ, hP, hS⟩ :=
    gap_conditions_exist_ev k n hk hΘ hβ₀ (fun _ => True)
      (Frequently.of_forall fun _ => trivial)
  have hm : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + n by omega)
  have hΘ0 : 0 < Θ := by linarith
  have hη : 0 < κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ)) := by positivity
  exact ⟨R, h, ε, _, _, κ, κ, 1, hh, hε, hη, hD, hQ, hP, hS⟩

/-- **Theorem 10.4(ii), packaged.** For every `k ≥ 1`, `n`, `Θ ≥ 1` and `β₀ > 0` there are designs
and parameters for which the selector `designSel` is `Kdim(k, n)`-Lipschitz on the regime
`GapRegime`. `Kdim` depends only on `k` and `n`. -/
theorem theorem_10_4_ii (hk : 1 ≤ k) {Θ β₀ : ℝ} (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀) :
    ∃ (R : ℕ) (h ε η c κ : ℝ) (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η),
      ∀ (K L : CompactConvex (k + n)) (δ : ℝ), GapRegime D Q c κ Θ β₀ K →
        GapRegime D Q c κ Θ β₀ L → 0 ≤ δ → EuclideanGeometry.EucHausdorffLe K L δ →
        EuclideanGeometry.eucNorm (designSel D Q c k K - designSel D Q c k L) ≤ Kdim k n * δ := by
  obtain ⟨R, h, ε, η, c, κ, κd, s, -, -, -, ⟨D⟩, ⟨Q⟩, hP, hS⟩ := gap_conditions_exist k n hk hΘ hβ₀
  exact ⟨R, h, ε, η, c, κ, D, Q, fun K L δ hK hL hδ hH =>
    designSel_lipschitz_dim D Q hP hS hK hL hδ hH⟩

end GapSelectorParams
end DefinableSelector
