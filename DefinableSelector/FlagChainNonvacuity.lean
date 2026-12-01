import DefinableSelector.FlagChain
import DefinableSelector.FlagNonvacuity

/-!
# Flags with any number of blocks: the conditions can be met

* `exists_chain`: for block sizes `k, k₂, …, k_g ≥ 1` and a final thin block `p ≥ 1`, and any
  bounds `L` (base spread / base radius), `Λc` (block spread / disc radius) and `θ` (tilts), there
  are designs and parameters for every level (a `Chain`) and thresholds `ε, δ₀ > 0` such that the
  numerical flag conditions `Chain.Num` hold for all numbers with tilt sum `σ ≤ ε` and scale
  ratios `≤ δ₀`. The parameters are chosen from the last level back: each level's tilt
  `s(κ) → 0` is made small against the next level's threshold.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector
namespace FlagChain.Chain

open EuclideanGeometry ConeFrame

lemma rsum_nonneg : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ : ℕ → ℝ), (∀ i, 0 ≤ ρ i) →
    0 ≤ c.rsum ρ
  | _, _, _, .last _ => fun _ _ => le_refl 0
  | _, _, _, .cons _ t => fun ρ hρ => by
      show 0 ≤ ρ 0 + t.rsum (fun i => ρ (i + 1))
      have := t.rsum_nonneg (fun i => ρ (i + 1)) (fun i => hρ (i + 1))
      linarith [hρ 0]

lemma rsum_mono : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ R : ℕ → ℝ) (Λc : ℝ),
    (∀ i, R i ≤ Λc * ρ i) → c.rsum R ≤ Λc * c.rsum ρ
  | _, _, _, .last _ => fun _ _ _ _ => by show (0 : ℝ) ≤ _ * 0; simp
  | _, _, _, .cons _ t => fun ρ R Λc h => by
      show R 0 + t.rsum (fun i => R (i + 1)) ≤ Λc * (ρ 0 + t.rsum (fun i => ρ (i + 1)))
      have := t.rsum_mono (fun i => ρ (i + 1)) (fun i => R (i + 1)) Λc (fun i => h (i + 1))
      have := h 0
      linarith

lemma rsum_le_two : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ : ℕ → ℝ) (δ : ℝ),
    (∀ i, 0 ≤ ρ i) → δ ≤ 1 / 2 → (∀ i, ρ (i + 1) ≤ δ * ρ i) → c.rsum ρ ≤ 2 * ρ 0
  | _, _, _, .last _ => fun ρ _ hρ _ _ => by show (0 : ℝ) ≤ _; linarith [hρ 0]
  | _, _, _, .cons _ t => fun ρ δ hρ hδ h => by
      show ρ 0 + t.rsum (fun i => ρ (i + 1)) ≤ 2 * ρ 0
      have h1 := t.rsum_le_two (fun i => ρ (i + 1)) δ (fun i => hρ (i + 1)) hδ (fun i => h (i + 1))
      have h2 := h 0
      have h3 : δ * ρ 0 ≤ 1 / 2 * ρ 0 := mul_le_mul_of_nonneg_right hδ (hρ 0)
      linarith

/-- The half widths of the later-base blocks of a box: `ρ 0, ρ 1, …` block by block. -/
def cw : {k q p : ℕ} → FlagChain.Chain k q p → (ℕ → ℝ) → Fin q → ℝ
  | _, _, _, .last _ => fun _ _ => 0
  | _, _, _, .cons _ t => fun ρ => Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1)))

lemma cw_nonneg : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ ρ : ℕ → ℝ, (∀ i, 0 ≤ ρ i) →
    ∀ j, 0 ≤ c.cw ρ j
  | _, _, _, .last _ => fun _ _ _ => le_refl 0
  | _, _, _, @FlagChain.Chain.cons _ k' q' _ _ t => fun ρ hρ j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · show 0 ≤ Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.castAdd q' j)
        rw [Fin.append_left]; exact hρ 0
      · show 0 ≤ Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.natAdd k' j)
        rw [Fin.append_right]; exact t.cw_nonneg _ (fun i => hρ (i + 1)) j

lemma coord_of_box : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ : ℕ → ℝ) (w : Fin q → ℝ),
    w ∈ c.box ρ → ∀ j, |w j| ≤ c.cw ρ j
  | _, _, _, .last _ => fun _ _ _ j => j.elim0
  | _, _, _, @FlagChain.Chain.cons _ k' q' _ _ t => fun ρ w hw j => by
      obtain ⟨h1, h2⟩ := hw
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · show |w (Fin.castAdd q' j)| ≤
          Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.castAdd q' j)
        rw [Fin.append_left]
        exact (abs_apply_le_eucNorm (eP w) j).trans h1
      · show |w (Fin.natAdd k' j)| ≤
          Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.natAdd k' j)
        rw [Fin.append_right]
        exact t.coord_of_box _ (fP w) h2 j

lemma box_mono : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ ρ' : ℕ → ℝ),
    (∀ i, ρ i ≤ ρ' i) → ∀ w ∈ c.box ρ, w ∈ c.box ρ'
  | _, _, _, .last _ => fun _ _ _ _ _ => mem_univ _
  | _, _, _, .cons _ t => fun ρ ρ' h w hw =>
      ⟨hw.1.trans (h 0), t.box_mono _ _ (fun i => h (i + 1)) _ hw.2⟩

lemma sqrt_le_nat (a b : ℕ) : Real.sqrt (a : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
  have h : (a : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ 2 := by
    have : a ≤ (a + b) ^ 2 := le_trans (Nat.le_add_right a b) (Nat.le_self_pow two_ne_zero _)
    exact_mod_cast this
  calc Real.sqrt (a : ℝ) ≤ Real.sqrt (((a + b : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = ((a + b : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

lemma box_of_coord : {k q p : ℕ} → (c : FlagChain.Chain k q p) → ∀ (ρ : ℕ → ℝ), (∀ i, 0 ≤ ρ i) →
    ∀ d : Fin q → ℝ, (∀ j, |d j| ≤ 2 * c.cw ρ j) → d ∈ c.box (fun i => 2 * (q : ℝ) * ρ i)
  | _, _, _, .last _ => fun _ _ _ _ => mem_univ _
  | _, _, _, @FlagChain.Chain.cons _ k' q' _ V t => fun ρ hρ d hd => by
      refine ⟨?_, ?_⟩
      · show eucNorm (eP d) ≤ 2 * ((k' + q' : ℕ) : ℝ) * ρ 0
        have h1 : eucNorm (eP d) ≤ Real.sqrt (k' : ℝ) * (2 * ρ 0) := by
          refine eucNorm_le_sqrt_card_mul (by linarith [hρ 0]) fun j => ?_
          have := hd (Fin.castAdd q' j)
          have e : (FlagChain.Chain.cons V t).cw ρ (Fin.castAdd q' j) = ρ 0 := by
            show Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.castAdd q' j) = ρ 0
            rw [Fin.append_left]
          rw [e] at this; exact this
        have h2 := mul_le_mul_of_nonneg_right (sqrt_le_nat k' q') (by linarith [hρ 0] :
          (0 : ℝ) ≤ 2 * ρ 0)
        linarith
      · have h1 := t.box_of_coord (fun i => ρ (i + 1)) (fun i => hρ (i + 1)) (fP d) (fun j => by
          have := hd (Fin.natAdd k' j)
          have e : (FlagChain.Chain.cons V t).cw ρ (Fin.natAdd k' j) =
              t.cw (fun i => ρ (i + 1)) j := by
            show Fin.append (fun _ => ρ 0) (t.cw (fun i => ρ (i + 1))) (Fin.natAdd k' j) = _
            rw [Fin.append_right]
          rw [e] at this; exact this)
        refine t.box_mono _ _ (fun i => ?_) _ h1
        have : (q' : ℝ) ≤ ((k' + q' : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left q' k'
        have := mul_le_mul_of_nonneg_right this (hρ (i + 1))
        show 2 * (q' : ℝ) * ρ (i + 1) ≤ 2 * ((k' + q' : ℕ) : ℝ) * ρ (i + 1)
        linarith

end FlagChain.Chain

namespace FlagChainNonvacuity

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector GapSelectorFrame GapRecursion SliceRegime GapSelectorDesign GapSelectorTheorem
  GapSelectorLipschitz SelectorScale IntrinsicWidths GaussDesign RationalDesigns
  GapSelectorRegime GapSelectorParams GapSelectorBox FlagSlices FlagNonvacuity FlagChain
  FlagChain.Chain


/-- The level inequalities shared by every level: the thin radius is `≤ κr` and the outer radius
`R_e + R_F` is `≤ (L+1)r`. -/
lemma level_core {L κ Λc δ₀ ε r a Rr σ Re : ℝ} (hL : 0 ≤ L) (hκ : 0 < κ)
    (hκ2 : κ ≤ 1 / 2) (hr : 0 < r) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Λc * δ₀ * r) (hRr0 : 0 ≤ Rr)
    (hRr : Rr ≤ δ₀ * r) (hσ0 : 0 ≤ σ) (hσ : σ ≤ ε) (hε : ε ≤ κ / (4 * (L + 1)))
    (hRe0 : 0 ≤ Re) (hRe : Re ≤ L * r) (hδ : (2 * Λc + 1) * δ₀ ≤ κ / 8) :
    0 ≤ thinR a Rr σ Re ∧ thinR a Rr σ Re ≤ κ * r ∧ Re + thinR a Rr σ Re ≤ (L + 1) * r := by
  have hL1 : 0 < L + 1 := by linarith
  have hε8 : ε ≤ 1 / 8 := by
    have : κ / (4 * (L + 1)) ≤ κ / 4 := div_le_div_of_nonneg_left hκ.le (by norm_num) (by linarith)
    linarith
  have hσ1 : σ < 1 := by linarith
  have h1 : σ * Re ≤ ε * (L * r) := mul_le_mul hσ hRe hRe0 (le_trans hσ0 hσ)
  have h2 : ε * (L * r) ≤ κ / (4 * (L + 1)) * (L * r) :=
    mul_le_mul_of_nonneg_right hε (by positivity)
  have h3 : κ / (4 * (L + 1)) * (L * r) ≤ κ * r / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : κ * (L * r) * 4 ≤ κ * r * (4 * (L + 1)) := by nlinarith [mul_pos hκ hr]
    linarith
  have h4 : (2 * Λc + 1) * δ₀ * r ≤ κ / 8 * r := mul_le_mul_of_nonneg_right hδ hr.le
  have h5 : κ * r * σ ≤ κ * r * (1 / 8) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ.le hr.le)
  have hnum : a + Rr + σ * Re ≤ κ * r * (1 - σ) := by nlinarith
  have hthin : thinR a Rr σ Re ≤ κ * r := by
    unfold thinR; rw [div_le_iff₀ (by linarith)]; exact hnum
  refine ⟨thinR_nonneg ha0 hRr0 hσ0 hσ1 hRe0, hthin, ?_⟩
  have : κ * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
  nlinarith

lemma g_gap (k : ℕ) {κ : ℝ} (hκ : κ ≤ 1 / (2 * ((k : ℝ) + 1))) :
    1 / (2 * ((k : ℝ) + 1)) ≤ 2 / (((k : ℝ) + 1) * (1 + 1)) - κ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have : 2 / (((k : ℝ) + 1) * (1 + 1)) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp; ring
  rw [this]; linarith

/-- The level constants `Θ = 4(L+1)`, `Λ = 2(k+1)(L+1)` meet the outer-radius conditions. -/
lemma outer_ok (k : ℕ) {L κ r B : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hκg : κ ≤ 1 / (2 * ((k : ℝ) + 1))) (hB : B ≤ (L + 1) * r) :
    B ≤ 4 * (L + 1) * (1 / 4) * r ∧
      B ≤ 2 * ((k : ℝ) + 1) * (L + 1) * (2 / (((k : ℝ) + 1) * (1 + 1)) - κ) * r := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 := g_gap k hκg
  have h2 : 2 * ((k : ℝ) + 1) * (L + 1) * (1 / (2 * ((k : ℝ) + 1))) * r = (L + 1) * r := by
    field_simp
  have h3 : 2 * ((k : ℝ) + 1) * (L + 1) * (1 / (2 * ((k : ℝ) + 1))) * r ≤
      2 * ((k : ℝ) + 1) * (L + 1) * (2 / (((k : ℝ) + 1) * (1 + 1)) - κ) * r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hr.le
  linarith

lemma scale_le {Λ x μ m : ℝ} (hΛ : 0 ≤ Λ) (hx : 0 ≤ x) (hm : 0 < m) (hmμ : m ≤ μ) :
    Λ * x ≤ Λ / m * (μ * x) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_left hmμ (mul_nonneg hΛ hx)]

lemma ratio_scale {x y δ₀ δt m μ : ℝ} (hx : x ≤ δ₀ * y) (hδ : δ₀ ≤ m * δt) (hmμ : m ≤ μ)
    (hy : 0 ≤ y) (hδt : 0 ≤ δt) : x ≤ δt * (μ * y) := by
  have h1 : δ₀ * y ≤ m * δt * y := mul_le_mul_of_nonneg_right hδ hy
  have h2 : m * δt * y ≤ μ * δt * y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmμ hδt) hy
  nlinarith

lemma tilt_le {s ν τ θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hν0 : 0 ≤ ν) (hν : ν ≤ θ) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ θ) : 0 ≤ 2 * s * (1 + ν) * (1 + τ) + ν ∧
      2 * s * (1 + ν) * (1 + τ) + ν ≤ 2 * (1 + θ) ^ 2 + θ := by
  have h1 : s * (1 + ν) ≤ 1 * (1 + θ) := mul_le_mul hs1 (by linarith) (by linarith) zero_le_one
  have h2 : s * (1 + ν) * (1 + τ) ≤ 1 * (1 + θ) * (1 + θ) :=
    mul_le_mul h1 (by linarith) (by linarith) (by linarith)
  have h3 : 0 ≤ s * (1 + ν) * (1 + τ) := by
    have := mul_nonneg (mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ 1 + ν)) (by linarith : (0 : ℝ) ≤ 1 + τ)
    exact this
  constructor <;> nlinarith

/-- The conclusion of `exists_chain` for given shape and bounds. -/
def ChainGoal (ks : List ℕ) (k p : ℕ) (L Λc θ : ℝ) : Prop :=
  ∃ (c : FlagChain.Chain k (ks.foldr (· + ·) 0) p) (ε δ₀ : ℝ), 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ (r : ℝ) (ρ R : ℕ → ℝ) (Re Rr σ τ ν : ℝ), 0 < r → 0 ≤ Re → Re ≤ L * r → 0 ≤ σ → σ ≤ ε →
      0 ≤ τ → τ ≤ θ → 0 ≤ ν → ν ≤ θ → 0 ≤ Rr → Rr ≤ δ₀ * r → (∀ i, 0 < ρ i) →
      (∀ i, 0 ≤ R i) → (∀ i, R i ≤ Λc * ρ i) → ρ 0 ≤ δ₀ * r → (∀ i, ρ (i + 1) ≤ δ₀ * ρ i) →
      (∀ i < ks.length, Rr ≤ δ₀ * ρ i) → c.Num r ρ R Re Rr σ τ ν

set_option maxHeartbeats 4000000 in
theorem chain_nil (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) (L Λc θ : ℝ) (hL : 0 ≤ L) :
    ChainGoal [] k p L Λc θ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn : 1 ≤ 0 + p := by omega
  set Θ : ℝ := 4 * (L + 1) with hΘ
  set Λ : ℝ := 2 * ((k : ℝ) + 1) * (L + 1) with hΛ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  set β : ℝ := fDepth (k + (0 + p)) Λ / (4 * ((k : ℝ) + 1)) with hβ
  have hβ0 : 0 < β := by
    have := fDepth_pos (show 1 ≤ k + (0 + p) by omega) hΛ1; positivity
  obtain ⟨R₀, h₀, ε₀, κ, hκ, hκh, hκg, -, -, ⟨D⟩, ⟨Q⟩, Lv⟩ :=
    flagLevel_exists k (0 + p) hk hΘ1 hβ0 hΛ1 le_rfl (fun _ => True)
      (Frequently.of_forall fun _ => trivial)
  let V : LevelData k (0 + p) := ⟨R₀, h₀, ε₀, _, 1 / 4, κ, κ, Θ, β, sF k (0 + p) κ, 1, Λ,
    D, Q, Lv, hk, hn⟩
  have hε : 0 < κ / (4 * (L + 1)) := div_pos hκ (by linarith)
  have hδ : 0 < min (1 / 2) (κ / 8) := lt_min (by norm_num) (by linarith)
  refine ⟨FlagChain.Chain.last V, κ / (4 * (L + 1)), min (1 / 2) (κ / 8), hε, hδ,
    min_le_left _ _, ?_⟩
  intro r ρ R Re Rr σ τ ν hr hRe0 hRe hσ0 hσ hτ0 hτ hν0 hν hRr0 hRr hρ hR0 hR hρ0 hρr hRrρ
  obtain ⟨c1, c2, c3⟩ := level_core (a := 0) (Λc := 0) (δ₀ := min (1 / 2) (κ / 8)) hL hκ hκh
    hr le_rfl (by simp) hRr0 hRr hσ0 hσ le_rfl hRe0 hRe (by linarith [min_le_right (1 / 2) (κ / 8)])
  obtain ⟨hBΘ, hBΛ⟩ := outer_ok k hL hr hκg c3
  exact ⟨hr, hRe0, hRr0, hσ0, by linarith [le_of_lt hε, (show κ / (4 * (L + 1)) ≤ κ / 4 from
    div_le_div_of_nonneg_left hκ.le (by norm_num) (by linarith))], c2, hBΘ, hBΛ⟩

set_option maxHeartbeats 4000000 in
theorem chain_cons (k' : ℕ) (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ k' :: ks, 1 ≤ x)
    (hp : 1 ≤ p) (L Λc θ : ℝ) (hL : 0 ≤ L) (hΛc : 0 ≤ Λc) (hθ : 0 ≤ θ)
    (ih : ∀ (L Λc θ : ℝ), 0 ≤ L → 0 ≤ Λc → 0 ≤ θ → ChainGoal ks k' (p + k) L Λc θ) :
    ChainGoal (k' :: ks) k p L Λc θ := by
  have hk' : 1 ≤ k' := hks k' (List.mem_cons_self _ _)
  have hks' : ∀ x ∈ ks, 1 ≤ x := fun x hx => hks x (List.mem_cons_of_mem _ hx)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn : 1 ≤ (k' + ks.foldr (· + ·) 0) + p := by omega
  set Θ : ℝ := 4 * (L + 1) with hΘ
  set Λ : ℝ := 2 * ((k : ℝ) + 1) * (L + 1) with hΛ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  set β : ℝ := fDepth (k + ((k' + ks.foldr (· + ·) 0) + p)) Λ / (4 * ((k : ℝ) + 1)) with hβ
  have hβ0 : 0 < β := by
    have := fDepth_pos (show 1 ≤ k + ((k' + ks.foldr (· + ·) 0) + p) by omega) hΛ1
    positivity
  set m : ℝ := β / (2 * (L + 1) + β) with hm
  have hm0 : 0 < m := div_pos hβ0 (by linarith)
  have hm1 : m ≤ 1 := by rw [hm, div_le_one (by linarith)]; linarith
  obtain ⟨t, εt, δt, hεt, hδt, hδt2, ht⟩ := ih (Λc / m) (Λc / m) (2 * (1 + θ) ^ 2 + θ)
    (div_nonneg hΛc hm0.le) (div_nonneg hΛc hm0.le) (by positivity)
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      sF k ((k' + ks.foldr (· + ·) 0) + p) κ ≤ εt / 2 ∧
      sF k ((k' + ks.foldr (· + ·) 0) + p) κ ≤ 1 / (2 * (θ + 1)) :=
    (ev_small (sF_continuousAt k _) (by rw [sF_zero]; linarith)).and
      (ev_small (sF_continuousAt k _) (by rw [sF_zero]; exact div_pos one_pos (by linarith)))
  obtain ⟨R₀, h₀, ε₀, κ, hκ, hκh, hκg, ⟨hsε, hsθ⟩, hs1, ⟨D⟩, ⟨Q⟩, Lv⟩ :=
    flagLevel_exists k ((k' + ks.foldr (· + ·) 0) + p) hk hΘ1 hβ0 hΛ1 le_rfl _ hev.frequently
  set s := sF k ((k' + ks.foldr (· + ·) 0) + p) κ with hsdef
  have hs0 : 0 ≤ s := s_nonneg Lv.gap
  let V : LevelData k ((k' + ks.foldr (· + ·) 0) + p) :=
    ⟨R₀, h₀, ε₀, _, 1 / 4, κ, κ, Θ, β, s, 1, Λ, D, Q, Lv, hk, hn⟩
  set ε := min (εt / 2) (κ / (4 * (L + 1))) with hεdef
  set δ₀ := min (min (1 / 2) (κ / (8 * (2 * Λc + 1)))) (min (m * δt) (1 / (8 * (1 + θ))))
    with hδdef
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos hκ (by linarith))
  have hδ0 : 0 < δ₀ := lt_min (lt_min (by norm_num) (div_pos hκ (by positivity)))
    (lt_min (mul_pos hm0 hδt) (div_pos one_pos (by positivity)))
  have hδh : δ₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδκ : δ₀ ≤ κ / (8 * (2 * Λc + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδm : δ₀ ≤ m * δt := (min_le_right _ _).trans (min_le_left _ _)
  have hδθ : δ₀ ≤ 1 / (8 * (1 + θ)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨FlagChain.Chain.cons V t, ε, δ₀, hε0, hδ0, hδh, ?_⟩
  intro r ρ R Re Rr σ τ ν hr hRe0 hRe hσ0 hσ hτ0 hτ hν0 hν hRr0 hRr hρ hR0 hR hρ0 hρr hRrρ
  have hρn : ∀ i, 0 ≤ ρ i := fun i => (hρ i).le
  have hsumρ := (FlagChain.Chain.cons V t).rsum_le_two ρ δ₀ hρn hδh hρr
  have hsumR := (FlagChain.Chain.cons V t).rsum_mono ρ R Λc hR
  have hsumR0 := (FlagChain.Chain.cons V t).rsum_nonneg R hR0
  have hsumρ0 := (FlagChain.Chain.cons V t).rsum_nonneg ρ hρn
  have ha : (FlagChain.Chain.cons V t).rsum R ≤ 2 * Λc * δ₀ * r := by
    have h1 := mul_le_mul_of_nonneg_left hsumρ hΛc
    have h2 : Λc * (2 * ρ 0) ≤ Λc * (2 * (δ₀ * r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hΛc
    linarith
  have hδc : (2 * Λc + 1) * δ₀ ≤ κ / 8 := by
    rw [le_div_iff₀ (by positivity)] at hδκ
    linarith
  obtain ⟨hRF0, hRFκ, hB⟩ := level_core hL hκ hκh hr hsumR0 ha hRr0 hRr hσ0
    (hσ.trans (min_le_right _ _)) le_rfl hRe0 hRe hδc
  obtain ⟨hBΘ, hBΛ⟩ := outer_ok k hL hr hκg hB
  set B := Re + thinR ((FlagChain.Chain.cons V t).rsum R) Rr σ Re with hBdef
  have hB0 : 0 ≤ B := by linarith
  set μ₀ := β * r / (2 * B + β * r) with hμ₀
  have hβr := mul_pos hβ0 hr
  have hden : 0 < 2 * B + β * r := by linarith only [hB0, hβr]
  have hμ0 : 0 < μ₀ := div_pos hβr hden
  have hμm : m ≤ μ₀ := by
    rw [hm, hμ₀, div_le_div_iff₀ (by linarith only [hL, hβ0]) hden]
    linarith only [mul_le_mul_of_nonneg_left hB hβ0.le]
  have hδt' : δ₀ ≤ δt := hδm.trans (mul_le_of_le_one_left hδt.le hm1)
  have hsτ : s * τ ≤ 1 / 2 := by
    have h1 : s * τ ≤ s * θ := mul_le_mul_of_nonneg_left hτ hs0
    have h2 : s * θ ≤ 1 / (2 * (θ + 1)) * θ := mul_le_mul_of_nonneg_right hsθ hθ
    have h3 : 1 / (2 * (θ + 1)) * θ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith only [hθ]) (by norm_num)]
      linarith only [hθ]
    linarith only [h1, h2, h3]
  have hW : 2 * s * ((1 + ν) * (FlagChain.Chain.cons V t).rsum ρ) ≤ r := by
    have e1 : (1 + ν) * (FlagChain.Chain.cons V t).rsum ρ ≤ (1 + θ) * (2 * (δ₀ * r)) :=
      mul_le_mul (by linarith only [hν]) (hsumρ.trans (by linarith only [hρ0])) hsumρ0
        (by linarith only [hθ])
    have e2 : 2 * s * ((1 + ν) * (FlagChain.Chain.cons V t).rsum ρ) ≤
        2 * 1 * ((1 + θ) * (2 * (δ₀ * r))) :=
      mul_le_mul (by linarith only [hs1]) e1 (mul_nonneg (by linarith only [hν0]) hsumρ0)
        (by norm_num)
    have e3 : (1 + θ) * δ₀ ≤ 1 / 8 := by
      rw [le_div_iff₀ (by linarith only [hθ])] at hδθ; linarith only [hδθ]
    have e4 : (1 + θ) * δ₀ * r ≤ 1 / 8 * r := mul_le_mul_of_nonneg_right e3 hr.le
    linarith only [e2, e4, hr]
  obtain ⟨hτ'0, hτ'⟩ := tilt_le hs0 hs1 hν0 hν hτ0 hτ
  refine ⟨hr, hρn, hRe0, hRr0, hσ0, by linarith [min_le_right (εt / 2) (κ / (4 * (L + 1))),
      (show κ / (4 * (L + 1)) ≤ κ / 4 from div_le_div_of_nonneg_left hκ.le (by norm_num)
        (by linarith))],
    hsumR0, hτ0, hν0, hRFκ, hBΘ, hBΛ, hsτ, hW, ?_⟩
  exact ht (μ₀ * ρ 0) (fun i => μ₀ * ρ (i + 1)) (fun i => R (i + 1)) (R 0) Rr (σ + s)
    (2 * s * (1 + ν) * (1 + τ) + ν) (2 * s * (1 + ν) * (1 + τ) + ν)
    (mul_pos hμ0 (hρ 0)) (hR0 0)
    ((hR 0).trans (scale_le hΛc (hρn 0) hm0 hμm)) (add_nonneg hσ0 hs0)
    (by linarith only [hσ, min_le_left (εt / 2) (κ / (4 * (L + 1))), hsε])
    hτ'0 hτ' hτ'0 hτ' hRr0
    (ratio_scale (hRrρ 0 (Nat.succ_pos _)) hδm hμm (hρn 0) hδt.le)
    (fun i => mul_pos hμ0 (hρ (i + 1))) (fun i => hR0 (i + 1))
    (fun i => (hR (i + 1)).trans (scale_le hΛc (hρn (i + 1)) hm0 hμm))
    (by
      have := mul_le_mul_of_nonneg_left ((hρr 0).trans
        (mul_le_mul_of_nonneg_right hδt' (hρn 0))) hμ0.le
      exact this.trans (le_of_eq (by ring)))
    (fun i => by
      have := mul_le_mul_of_nonneg_left ((hρr (i + 1)).trans
        (mul_le_mul_of_nonneg_right hδt' (hρn (i + 1)))) hμ0.le
      exact this.trans (le_of_eq (by ring)))
    (fun i hi => ratio_scale (hRrρ (i + 1) (Nat.succ_lt_succ hi)) hδm hμm (hρn (i + 1))
      hδt.le)

/-- **The flag conditions can be met, for any number of blocks.** For base `k ≥ 1`, later bases
`ks` (each `≥ 1`) and a final thin block `p ≥ 1`, and any bounds `L`, `Λc`, `θ ≥ 0`, there are a
chain of designs and parameters and thresholds `ε, δ₀ > 0` such that the numerical flag
conditions hold whenever the base spread is `≤ Lr`, the block spreads are `≤ Λc ×` the disc
radii, the tilts are `≤ θ`, the tilt sum is `≤ ε`, and all scale ratios are `≤ δ₀`. -/
theorem exists_chain (ks : List ℕ) : ∀ (k p : ℕ), 1 ≤ k → (∀ x ∈ ks, 1 ≤ x) → 1 ≤ p →
    ∀ (L Λc θ : ℝ), 0 ≤ L → 0 ≤ Λc → 0 ≤ θ → ChainGoal ks k p L Λc θ := by
  induction ks with
  | nil => intro k p hk _ hp L Λc θ hL _ _; exact chain_nil k p hk hp L Λc θ hL
  | cons k' ks ih =>
      intro k p hk hks hp L Λc θ hL hΛc hθ
      have hk' : 1 ≤ k' := hks k' (List.mem_cons_self _ _)
      have hks' : ∀ x ∈ ks, 1 ≤ x := fun x hx => hks x (List.mem_cons_of_mem _ hx)
      exact chain_cons k' ks k p hk hks hp L Λc θ hL hΛc hθ
        (fun L' Λ' θ' h1 h2 h3 => ih k' (p + k) hk' hks' (by omega) L' Λ' θ' h1 h2 h3)

/-- A box with the given half widths. -/
noncomputable def boxCC {m : ℕ} (W : Fin m → ℝ) (hW : ∀ i, 0 ≤ W i) : CompactConvex m where
  carrier := Set.pi univ fun i => Icc (-W i) (W i)
  nonempty := ⟨0, fun i _ => ⟨by simp; exact hW i, by simpa using hW i⟩⟩
  isCompact := isCompact_univ_pi fun _ => isCompact_Icc
  convex := convex_pi fun _ _ => convex_Icc _ _

lemma mem_boxCC {m : ℕ} {W : Fin m → ℝ} {hW : ∀ i, 0 ≤ W i} {x : Fin m → ℝ} :
    x ∈ (boxCC W hW).carrier ↔ ∀ i, |x i| ≤ W i := by
  show x ∈ Set.pi univ _ ↔ _
  simp only [Set.mem_pi, mem_univ, true_implies, Set.mem_Icc, abs_le]

set_option maxHeartbeats 4000000 in
/-- **Theorem 12.3 for flags with any number of blocks, with a nonempty class.** For a base
`k ≥ 1`, later bases `ks` (each `≥ 1`) and a final thin block `p ≥ 1` there are designs and
parameters for every level such that the multilevel selector (a design step at each level, the
Steiner point on the last slice) is translation equivariant, selects a point of every body of the
flag class, is Lipschitz there with the chain constant, and the class contains a multi-scale
box `[-1,1]^k × [-δ,δ]^{k₂} × [-δ²,δ²]^{k₃} × ⋯`. -/
theorem flag_theorem_nonempty (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x)
    (hp : 1 ≤ p) :
    ∃ c : FlagChain.Chain k (ks.foldr (· + ·) 0) p,
      (∀ (K : CompactConvex (k + (ks.foldr (· + ·) 0 + p))) (a : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ),
        c.sel (translateCC K a) = c.sel K + a) ∧
      (∀ K, c.Inv K → c.sel K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex (k + (ks.foldr (· + ·) 0 + p))) (δ : ℝ), c.Inv K → c.Inv L →
        0 ≤ δ → EucHausdorffLe K L δ → eucNorm (c.sel K - c.sel L) ≤ c.const * δ) ∧
      ∃ K, c.Inv K := by
  obtain ⟨c, ε, δ, hε, hδ, hδh, hc⟩ := exists_chain ks k p hk hks hp (2 * (k : ℝ)) (2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ))
    0 (by positivity) (by positivity) le_rfl
  obtain ⟨h1, h2, h3⟩ := c.selector_theorem
  refine ⟨c, h1, h2, h3, ?_⟩
  have hδ1 : δ ≤ 1 := by linarith
  set ρ : ℕ → ℝ := fun i => δ ^ (i + 1) with hρ
  have hρ0 : ∀ i, 0 < ρ i := fun i => pow_pos hδ _
  have hp0 : (0 : ℝ) < 2 * (p : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set wr : ℝ := δ ^ (ks.length + 2) / (2 * (p : ℝ)) with hwr
  have hwr0 : 0 ≤ wr := div_nonneg (pow_nonneg hδ.le _) hp0.le
  set W : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ := Fin.append (fun _ => 1) (Fin.append (c.cw ρ) (fun _ => wr))
    with hW
  have hW0 : ∀ i, 0 ≤ W i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hW, Fin.append_left]; norm_num
    · rw [hW, Fin.append_right]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; exact c.cw_nonneg ρ (fun i => (hρ0 i).le) j
      · simp only [Fin.append_right]; exact hwr0
  have hRr : 2 * (p : ℝ) * wr = δ ^ (ks.length + 2) := by
    rw [hwr]; field_simp
  refine ⟨boxCC W hW0, c.inv_of_state _ 1 ρ (fun i => 2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ) * ρ i) (2 * (k : ℝ))
    (2 * (p : ℝ) * wr) 0 0 0 ?_ ?_⟩
  · -- the flag state of the box
    refine ⟨1, isOrthMat_one, 0, 0, 0, ?_, fun u => by simp, fun w => by simp, ?_⟩
    · intro u w hu hw
      rw [rotCC_one, mem_boxCC]
      intro i
      refine Fin.addCases (fun j => ?_) (fun i => ?_) i
      · rw [hW, Fin.append_left]
        simp only [zero_add, Fin.append_left]
        exact (abs_apply_le_eucNorm u j).trans hu
      · rw [hW, Fin.append_right]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp only [zero_add, Fin.append_right, Fin.append_left]
          exact c.coord_of_box ρ w hw j
        · simp only [zero_add, Fin.append_right, zero_mulVec, add_zero, Pi.zero_apply, abs_zero]
          exact hwr0
    · intro z hz z' hz'
      rw [rotCC_one, mem_boxCC] at hz hz'
      have hd : ∀ i, |(z - z') i| ≤ 2 * W i := by
        intro i
        have := abs_sub (z i) (z' i)
        rw [Pi.sub_apply]
        linarith [hz i, hz' i]
      refine ⟨?_, ?_, ?_⟩
      · refine c.box_of_coord ρ (fun i => (hρ0 i).le) _ fun j => ?_
        have := hd (Fin.natAdd k (Fin.castAdd p j))
        rw [hW, Fin.append_right, Fin.append_left] at this
        exact this
      · have h1 : eucNorm (eP (k := k) (n := ks.foldr (· + ·) 0 + p) (z - z')) ≤ Real.sqrt (k : ℝ) * 2 := by
          refine eucNorm_le_sqrt_card_mul (by norm_num) fun j => ?_
          have := hd (Fin.castAdd (ks.foldr (· + ·) 0 + p) j)
          rw [hW, Fin.append_left] at this
          simpa using this
        have h2 := mul_le_mul_of_nonneg_right (sqrt_le_nat k 0) (by norm_num : (0 : ℝ) ≤ 2)
        simp only [add_zero] at h2
        linarith
      · have h1 : eucNorm (fP (k := ks.foldr (· + ·) 0) (n := p) (fP (k := k) (z - z'))) ≤
            Real.sqrt (p : ℝ) * (2 * wr) := by
          refine eucNorm_le_sqrt_card_mul (by linarith) fun j => ?_
          have := hd (Fin.natAdd k (Fin.natAdd (ks.foldr (· + ·) 0) j))
          rw [hW, Fin.append_right, Fin.append_right] at this
          exact this
        have h2 := mul_le_mul_of_nonneg_right (sqrt_le_nat p 0) (by linarith : (0 : ℝ) ≤ 2 * wr)
        simp only [add_zero] at h2
        rw [zero_mul, add_zero]
        linarith
  · -- the numerical conditions
    refine hc 1 ρ (fun i => 2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ) * ρ i) (2 * (k : ℝ)) (2 * (p : ℝ) * wr) 0 0 0 one_pos
      (by positivity) (by linarith) le_rfl hε.le le_rfl le_rfl le_rfl le_rfl
      (by positivity) ?_ hρ0 (fun i => by positivity) (fun i => le_rfl) ?_ ?_ ?_
    · rw [hRr, mul_one]
      calc δ ^ (ks.length + 2) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
        _ = δ := pow_one δ
    · show δ ^ (0 + 1) ≤ δ * 1; simp
    · intro i; show δ ^ (i + 1 + 1) ≤ δ * δ ^ (i + 1); rw [pow_succ]; linarith
    · intro i hi
      rw [hRr]
      show δ ^ (ks.length + 2) ≤ δ * δ ^ (i + 1)
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hδ.le hδ1 (by omega)

end FlagChainNonvacuity
end DefinableSelector
