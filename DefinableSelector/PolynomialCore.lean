import DefinableSelector.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# DefinableSelector.PolynomialCore

Lean 4 + Mathlib (`v4.16.0`) formalization of the core polynomial-selector
theorems from `POLYNOMIAL_DEFINABLE_LIPSCHITZ_SELECTION.md` /
`PLANAR_SELECTOR_AND_POLYNOMIAL_PROGRAM.md`:
* Lemma 6.1 (`two_scale_fiber_stability_same_base`,
  `two_scale_fiber_stability_move_base`): scale-invariant fiber stability
* Theorem 9.4 (`two_scale_shallow_base_lipschitz`): shallow-base two-scale
  Euclidean bound independent of `Λ` and `γ ≥ γ_0`
* Section 10.2 (`sylvester_invariant_graph_eq`, `quadratic_bootstrap`): exact
  Sylvester invariant-graph equation and continuous quadratic bootstrap
* Lemma 12.2 (`gram_schmidt_zero_downward_leakage`): zero downward leakage
  under upper-triangular Gram–Schmidt flag propagation
* Lemma 14.5 (`cauchy_schwarz_cone_sqrt_n`, `multilevel_sqrt_sum_le`):
  `√n` Cauchy–Schwarz cone-frame cancellation and `O(m^{3/2})` multi-level sum
* Lemma 14.6 (`symmetric_john_outer_sandwich`): symmetric-John outer sandwich
  `(1/d) ℰ_D ⊆ ℰ_K ⊆ K` and `K - K ⊆ 2√d ℰ_D`
* Section 14.3 (`octaveChi_variation_le`, `adaptive_decision_tree_mem`,
  `adaptive_decision_tree_lipschitz`, `theorem_14_7_constant_le_450_m_sq`):
  top-down adaptive decision-tree engine and the `450 m^2` bound for all `m ≥ 2`
-/

open Set Finset
open scoped Pointwise

namespace DefinableSelector
namespace PolynomialCore

section TwoScaleFiber

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fiber `{y : F | (b, y) ∈ K}` of `K ⊆ E × F` over `b : E`. -/
def fiber (K : Set (E × F)) (b : E) : Set F := {y | (b, y) ∈ K}

/-- Base projection `π_E(K) ⊆ E`. -/
def projE (K : Set (E × F)) : Set E := Prod.fst '' K

/-- **Lemma 6.1 (i) (fiber stability at a common base point):**
`d_H(F_K(b), F_L(b)) ≤ δ (1 + W / ρ)`. -/
theorem two_scale_fiber_stability_same_base {L : Set (E × F)}
    (hLconv : Convex ℝ L) {b b' : E} {y y' : F} {ρ δ W : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hW_bound : ∀ p ∈ L, ∀ q ∈ L, ‖p.2 - q.2‖ ≤ W)
    (hball : Metric.closedBall b ρ ⊆ projE L)
    (hmem : (b', y') ∈ L) (hbb' : ‖b - b'‖ ≤ δ) (hyy' : ‖y - y'‖ ≤ δ) :
    ∃ y'' ∈ fiber L b, ‖y - y''‖ ≤ δ * (1 + W / ρ) := by
  by_cases hbeq : b = b'
  · refine ⟨y', ?_, ?_⟩
    · simpa [fiber, hbeq] using hmem
    · have h1 : 1 ≤ 1 + W / ρ := le_add_of_nonneg_right (div_nonneg hW hρ.le)
      exact le_trans hyy' (le_mul_of_one_le_right hδ h1)
  · set d : ℝ := ‖b - b'‖
    have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hbeq)
    set b'' : E := b + (ρ / d) • (b - b')
    have hb''_ball : b'' ∈ Metric.closedBall b ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : b'' - b = (ρ / d) • (b - b') := by simp [b'']
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hdpos.le)]
      change (ρ / d) * d ≤ ρ
      rw [div_mul_cancel₀ ρ (ne_of_gt hdpos)]
    obtain ⟨⟨b0, z⟩, hzL, hz_eq⟩ := hball hb''_ball
    have hb0 : b0 = b'' := hz_eq
    rw [hb0] at hzL
    set t : ℝ := d / (d + ρ)
    have ht0 : 0 ≤ t := div_nonneg hdpos.le (by linarith)
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hcomb : (1 - t) • (b', y') + t • (b'', z) ∈ L :=
      hLconv hmem hzL (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hfst : ((1 - t) • (b', y') + t • (b'', z)).1 = b := by
      change (1 - t) • b' + t • (b + (ρ / d) • (b - b')) = b
      have hc1 : 1 - t = ρ / (d + ρ) := by
        dsimp [t]; field_simp [show d + ρ ≠ 0 by linarith]
      have hc2 : t * (ρ / d) = ρ / (d + ρ) := by
        dsimp [t]; field_simp [ne_of_gt hdpos, show d + ρ ≠ 0 by linarith]; ring
      rw [smul_add, smul_smul, hc1, hc2]
      calc (ρ / (d + ρ)) • b' + (t • b + (ρ / (d + ρ)) • (b - b'))
          = (ρ / (d + ρ)) • (b' + (b - b')) + t • b := by rw [smul_add]; abel
        _ = (ρ / (d + ρ)) • b + t • b := by simp [add_sub_cancel]
        _ = (ρ / (d + ρ) + t) • b := by rw [← add_smul]
        _ = (1 : ℝ) • b := by
            congr 1; dsimp [t]; field_simp [show d + ρ ≠ 0 by linarith]; ring
        _ = b := one_smul ℝ b
    set y'' : F := (1 - t) • y' + t • z
    refine ⟨y'', ?_, ?_⟩
    · have : (b, y'') = (1 - t) • (b', y') + t • (b'', z) := by
        ext
        · exact hfst.symm
        · rfl
      rwa [fiber, mem_setOf_eq, this]
    · have hsub : y - y'' = (y - y') - t • (z - y') := by
        dsimp [y'']; rw [sub_smul, one_smul, smul_sub]; abel
      have ht_le : t ≤ δ / ρ := by
        dsimp [t]
        calc d / (d + ρ) ≤ d / ρ := div_le_div_of_nonneg_left hdpos.le hρ (by linarith)
          _ ≤ δ / ρ := div_le_div_of_nonneg_right hbb' hρ.le
      have hzy : ‖z - y'‖ ≤ W := hW_bound (b'', z) hzL (b', y') hmem
      calc ‖y - y''‖ = ‖(y - y') - t • (z - y')‖ := by rw [hsub]
        _ ≤ ‖y - y'‖ + ‖t • (z - y')‖ := norm_sub_le _ _
        _ = ‖y - y'‖ + t * ‖z - y'‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ δ + (δ / ρ) * W := add_le_add hyy' (mul_le_mul ht_le hzy (norm_nonneg _) (div_nonneg hδ hρ.le))
        _ = δ * (1 + W / ρ) := by ring

/-- **Lemma 6.1 (ii) (fiber stability under moving base point):**
`d_H(F_L(b), F_L(b')) ≤ ‖b - b'‖ (W / ρ)`. -/
theorem two_scale_fiber_stability_move_base {L : Set (E × F)}
    (hLconv : Convex ℝ L) {b b' : E} {y : F} {ρ W : ℝ}
    (hρ : 0 < ρ) (_hW : 0 ≤ W)
    (hW_bound : ∀ p ∈ L, ∀ q ∈ L, ‖p.2 - q.2‖ ≤ W)
    (hball : Metric.closedBall b' ρ ⊆ projE L)
    (hmem : (b, y) ∈ L) :
    ∃ y'' ∈ fiber L b', ‖y - y''‖ ≤ ‖b - b'‖ * (W / ρ) := by
  by_cases hbeq : b' = b
  · refine ⟨y, ?_, ?_⟩
    · simpa [fiber, hbeq] using hmem
    · simp [hbeq]
  · set d : ℝ := ‖b' - b‖
    have hdpos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hbeq)
    set b'' : E := b' + (ρ / d) • (b' - b)
    have hb''_ball : b'' ∈ Metric.closedBall b' ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : b'' - b' = (ρ / d) • (b' - b) := by simp [b'']
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hdpos.le)]
      change (ρ / d) * d ≤ ρ
      rw [div_mul_cancel₀ ρ (ne_of_gt hdpos)]
    obtain ⟨⟨b0, z⟩, hzL, hz_eq⟩ := hball hb''_ball
    have hb0 : b0 = b'' := hz_eq
    rw [hb0] at hzL
    set t : ℝ := d / (d + ρ)
    have ht0 : 0 ≤ t := div_nonneg hdpos.le (by linarith)
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hcomb : (1 - t) • (b, y) + t • (b'', z) ∈ L :=
      hLconv hmem hzL (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hfst : ((1 - t) • (b, y) + t • (b'', z)).1 = b' := by
      change (1 - t) • b + t • (b' + (ρ / d) • (b' - b)) = b'
      have hc1 : 1 - t = ρ / (d + ρ) := by
        dsimp [t]; field_simp [show d + ρ ≠ 0 by linarith]
      have hc2 : t * (ρ / d) = ρ / (d + ρ) := by
        dsimp [t]; field_simp [ne_of_gt hdpos, show d + ρ ≠ 0 by linarith]; ring
      rw [smul_add, smul_smul, hc1, hc2]
      calc (ρ / (d + ρ)) • b + (t • b' + (ρ / (d + ρ)) • (b' - b))
          = (ρ / (d + ρ)) • (b + (b' - b)) + t • b' := by rw [smul_add]; abel
        _ = (ρ / (d + ρ) + t) • b' := by simp [add_sub_cancel, add_smul]
        _ = b' := by
            have : ρ / (d + ρ) + t = 1 := by
              dsimp [t]; field_simp [show d + ρ ≠ 0 by linarith]; ring
            rw [this, one_smul]
    set y'' : F := (1 - t) • y + t • z
    refine ⟨y'', ?_, ?_⟩
    · have : (b', y'') = (1 - t) • (b, y) + t • (b'', z) := by
        ext
        · exact hfst.symm
        · rfl
      rwa [fiber, mem_setOf_eq, this]
    · have hsub : y - y'' = -(t • (z - y)) := by
        dsimp [y'']; rw [sub_smul, one_smul, smul_sub]; abel
      have hzy : ‖z - y‖ ≤ W := hW_bound (b'', z) hzL (b, y) hmem
      have ht_le : t ≤ ‖b - b'‖ / ρ := by
        dsimp [t]
        rw [norm_sub_rev b b']
        exact div_le_div_of_nonneg_left hdpos.le hρ (by linarith)
      calc ‖y - y''‖ = t * ‖z - y‖ := by rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht0]
        _ ≤ (‖b - b'‖ / ρ) * W := mul_le_mul ht_le hzy (norm_nonneg _) (div_nonneg (norm_nonneg _) hρ.le)
        _ = ‖b - b'‖ * (W / ρ) := by ring

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- **Theorem 9.4 (shallow-base two-scale Euclidean bound):** combining orthogonal base and
fiber errors in both `δ ≤ R_F` and `R_F < δ` gives a bound independent of `Λ` and `γ`. -/
theorem two_scale_shallow_base_lipschitz {m : ℕ} (_hm : 1 ≤ m)
    {b_K b_L : E} {y_K y_L : F} {C_E C_F R_F δ : ℝ}
    (hδ : 0 ≤ δ) (_hCF : 0 ≤ C_F)
    (hbase : ‖b_K - b_L‖ ≤ C_E * δ)
    (hsmall : δ ≤ R_F → ‖y_K - y_L‖ ≤ (1 + 1 / (m : ℝ)) * C_F * δ)
    (hlarge : R_F < δ → ‖y_K - y_L‖ ≤ 3 * δ) :
    ‖b_K - b_L‖ ^ 2 + ‖y_K - y_L‖ ^ 2 ≤
      (C_E ^ 2 + (max ((1 + 1 / (m : ℝ)) * C_F) 3) ^ 2) * δ ^ 2 := by
  have h1 : ‖b_K - b_L‖ ^ 2 ≤ (C_E * δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbase 2
  have hF : ‖y_K - y_L‖ ≤ max ((1 + 1 / (m : ℝ)) * C_F) 3 * δ := by
    by_cases hs : δ ≤ R_F
    · exact le_trans (hsmall hs) (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    · push_neg at hs
      exact le_trans (hlarge hs) (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  have h2 : ‖y_K - y_L‖ ^ 2 ≤ (max ((1 + 1 / (m : ℝ)) * C_F) 3 * δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hF 2
  nlinarith

end TwoScaleFiber

section SylvesterAndLeakage

/-- **Section 10.2 exact Sylvester invariant-graph identity:**
subtracting `M_EF + M_EE T = T(M_FF + M_FE T)` from its perturbed counterpart yields
`X A₁ - A₂ X = R` for `X = T' - T`. -/
theorem sylvester_invariant_graph_eq
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (M_EE M_EE' : E →ₗ[ℝ] E) (M_FF M_FF' : F →ₗ[ℝ] F)
    (M_EF M_EF' : F →ₗ[ℝ] E) (M_FE M_FE' : E →ₗ[ℝ] F)
    (T T' : F →ₗ[ℝ] E)
    (hinv : M_EF + M_EE.comp T = T.comp (M_FF + M_FE.comp T))
    (hinv' : M_EF' + M_EE'.comp T' = T'.comp (M_FF' + M_FE'.comp T')) :
    (T' - T).comp (M_FF + M_FE.comp T') - (M_EE - T.comp M_FE).comp (T' - T) =
      (M_EF' - M_EF) + (M_EE' - M_EE).comp T' -
        T'.comp (M_FF' - M_FF) - T'.comp ((M_FE' - M_FE).comp T') := by
  ext f
  have h1 := LinearMap.congr_fun hinv f
  have h2 := LinearMap.congr_fun hinv' f
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, map_add] at h1 h2 ⊢
  -- Express `M_EF' f` and `M_EF f` from `h2` and `h1`
  have hE1 : M_EF f = T (M_FF f) + T (M_FE (T f)) - M_EE (T f) := eq_sub_of_add_eq h1
  have hE2 : M_EF' f = T' (M_FF' f) + T' (M_FE' (T' f)) - M_EE' (T' f) := eq_sub_of_add_eq h2
  rw [hE1, hE2]
  abel

/-- **Section 10.2 continuous quadratic bootstrap:** if `x(0) = 0`, `x` is continuous on `[0, 1]`,
`x(s) ≤ α + β x(s) + q x(s)^2`, and `4 α q < (1 - β)^2`, then `x(s) ≤ 2 α / (1 - β)` on `[0, 1]`. -/
theorem quadratic_bootstrap {x : ℝ → ℝ} {α β q : ℝ}
    (hcont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0) (_hxnn : ∀ s ∈ Set.Icc 0 1, 0 ≤ x s)
    (hα : 0 ≤ α) (_hβ0 : 0 ≤ β) (hβ1 : β < 1) (hq : 0 ≤ q)
    (hdisc : 4 * α * q < (1 - β) ^ 2)
    (hineq : ∀ s ∈ Set.Icc 0 1, x s ≤ α + β * x s + q * (x s) ^ 2) :
    ∀ s ∈ Set.Icc 0 1, x s ≤ 2 * α / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hstrict : ∀ y : ℝ, 0 < y → α + β * y + q * y ^ 2 < y → ∀ s ∈ Set.Icc 0 1, x s ≤ y := by
    intro y hy0 hy_lt s hs
    by_contra hgt
    push_neg at hgt
    have hy_mem : y ∈ Set.Icc (x 0) (x s) := ⟨by rw [hx0]; exact hy0.le, hgt.le⟩
    have hsub_ivt := intermediate_value_Icc hs.1 (hcont.mono (Set.Icc_subset_Icc_right hs.2)) hy_mem
    obtain ⟨t, ht, hxt⟩ := hsub_ivt
    have ht01 : t ∈ Set.Icc 0 1 := ⟨ht.1, le_trans ht.2 hs.2⟩
    have ht_ineq := hineq t ht01
    rw [hxt] at ht_ineq
    linarith
  by_cases hα0 : α = 0
  · subst hα0
    simp only [mul_zero, zero_div]
    intro s hs
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set y := min ε ((1 - β) / (2 * (q + 1)))
    have hy0 : 0 < y := lt_min hε (div_pos h1β (by linarith))
    have hy_lt : 0 + β * y + q * y ^ 2 < y := by
      have hqy : q * y < 1 - β := by
        have hy_le : y ≤ (1 - β) / (2 * (q + 1)) := min_le_right _ _
        have h1 : q * y ≤ q * ((1 - β) / (2 * (q + 1))) := mul_le_mul_of_nonneg_left hy_le hq
        have h2 : q * ((1 - β) / (2 * (q + 1))) < 1 - β := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
        exact lt_of_le_of_lt h1 h2
      nlinarith
    have hle := hstrict y hy0 hy_lt s hs
    have hle' : x s ≤ ε := le_trans hle (min_le_left _ _)
    linarith
  · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    set y := 2 * α / (1 - β)
    have hy0 : 0 < y := div_pos (by linarith) h1β
    have hy_lt : α + β * y + q * y ^ 2 < y := by
      have hcalc : α + β * y + q * y ^ 2 - y =
          α * (4 * α * q - (1 - β) ^ 2) / (1 - β) ^ 2 := by
        dsimp [y]; field_simp [ne_of_gt h1β]; ring
      have hneg : α * (4 * α * q - (1 - β) ^ 2) / (1 - β) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hαpos (sub_neg.mpr hdisc)) (sq_pos_of_pos h1β)
      linarith
    exact hstrict y hy0 hy_lt

/-- **Lemma 12.2 (zero downward leakage):** under upper-triangular Gram–Schmidt,
blocks `s < r` lie in `ker(P_r ∘ J_T)` and contribute zero to `P_r (J_T f)`. -/
theorem gram_schmidt_zero_downward_leakage {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {g : ℕ} (P_r : V →ₗ[ℝ] W) (J_T : V →ₗ[ℝ] V) (f : Fin g → V) (r : Fin g)
    (horth : ∀ s : Fin g, s < r → P_r (J_T (f s)) = 0) :
    P_r (J_T (∑ s : Fin g, f s)) =
      ∑ s ∈ Finset.univ.filter (fun s => r ≤ s), P_r (J_T (f s)) := by
  rw [map_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin g => r ≤ s)]
  have hzero : ∑ s ∈ Finset.univ.filter (fun s : Fin g => ¬ r ≤ s), P_r (J_T (f s)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    exact horth s (lt_of_not_ge (Finset.mem_filter.mp hs).2)
  rw [hzero, add_zero]

end SylvesterAndLeakage

section SharpenedO_m2

/-- **Lemma 14.5 (Cauchy–Schwarz cone cancellation):** if `∑ w_i ≤ M` and
`∑ w_i a_i^2 ≤ M / n`, then `∑ w_i |a_i| ≤ M / √n`. -/
theorem cauchy_schwarz_cone_sqrt_n {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {M n : ℝ} (hM : 0 ≤ M) (hn : 0 < n)
    (hsum_w : ∑ i ∈ s, w i ≤ M) (hsum_sq : ∑ i ∈ s, w i * (a i) ^ 2 ≤ M / n) :
    ∑ i ∈ s, w i * |a i| ≤ M / Real.sqrt n := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * |a i|)
  have hlhs : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * |a i|) = ∑ i ∈ s, w i * |a i| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hr1 : ∑ i ∈ s, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, w i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hr2 : ∑ i ∈ s, (Real.sqrt (w i) * |a i|) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  rw [hlhs, hr1, hr2] at hcs
  have hprod : (∑ i ∈ s, w i * |a i|) ^ 2 ≤ (M / Real.sqrt n) ^ 2 := by
    calc (∑ i ∈ s, w i * |a i|) ^ 2
        ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (a i) ^ 2) := hcs
      _ ≤ M * (M / n) := mul_le_mul hsum_w hsum_sq
          (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) hM
      _ = (M / Real.sqrt n) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hn.le]; ring
  have hnn : 0 ≤ M / Real.sqrt n := div_nonneg hM (Real.sqrt_nonneg _)
  exact (abs_le_of_sq_le_sq' hprod hnn).2

private lemma sqrt_diff_mul_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * Real.sqrt a ≤ (2 / 3 : ℝ) * (b * Real.sqrt b - a * Real.sqrt a) := by
  set u := Real.sqrt a
  set v := Real.sqrt b
  have hu : 0 ≤ u := Real.sqrt_nonneg a
  have huv : u ≤ v := Real.sqrt_le_sqrt hab
  have ha_eq : a = u ^ 2 := (Real.sq_sqrt ha).symm
  have hb_eq : b = v ^ 2 := (Real.sq_sqrt (le_trans ha hab)).symm
  rw [ha_eq, hb_eq]
  change (v ^ 2 - u ^ 2) * u ≤ (2 / 3 : ℝ) * (v ^ 2 * v - u ^ 2 * u)
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2 * v + u by linarith)]

/-- **Lemma 14.5 (multi-level `O(m^{3/2})` sum):**
`∑_{i<g} k_i √(n_i) ≤ (2/3) m √m` where `n_i = ∑_{j > i} k_j` and `m = ∑_i k_i`. -/
theorem multilevel_sqrt_sum_le (g : ℕ) (k : Fin g → ℕ) :
    ∑ i : Fin g, (k i : ℝ) * Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => i < j), k j : ℕ) ≤
      (2 / 3 : ℝ) * ((∑ i : Fin g, k i : ℕ) : ℝ) *
        Real.sqrt ((∑ i : Fin g, k i : ℕ) : ℝ) := by
  let S : ℕ → ℕ := fun r => ∑ j ∈ Finset.univ.filter (fun j : Fin g => r ≤ j.val), k j
  have hstep : ∀ i : Fin g,
      (k i : ℝ) * Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => i < j), k j : ℕ) ≤
      (2 / 3 : ℝ) * ((S i.val : ℝ) * Real.sqrt (S i.val) -
        (S (i.val + 1) : ℝ) * Real.sqrt (S (i.val + 1))) := by
    intro i
    have hsplit : S i.val = k i + S (i.val + 1) := by
      dsimp [S]
      have hfilt : Finset.univ.filter (fun j : Fin g => i.val ≤ j.val) =
          insert i (Finset.univ.filter (fun j : Fin g => i.val + 1 ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin g => i.val + 1 ≤ j.val) := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, Finset.sum_insert hnot]
    have hrem : ∑ j ∈ Finset.univ.filter (fun j : Fin g => i < j), k j = S (i.val + 1) := by
      dsimp [S]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      omega
    rw [hrem]
    have hk_eq : (k i : ℝ) = (S i.val : ℝ) - (S (i.val + 1) : ℝ) := by
      have : (S i.val : ℝ) = (k i : ℝ) + (S (i.val + 1) : ℝ) := by exact_mod_cast hsplit
      linarith
    rw [hk_eq]
    exact sqrt_diff_mul_le (Nat.cast_nonneg _) (by exact_mod_cast (by omega : S (i.val + 1) ≤ S i.val))
  calc ∑ i : Fin g, (k i : ℝ) * Real.sqrt (∑ j ∈ Finset.univ.filter (fun j => i < j), k j : ℕ)
      ≤ ∑ i : Fin g, (2 / 3 : ℝ) * ((S i.val : ℝ) * Real.sqrt (S i.val) -
          (S (i.val + 1) : ℝ) * Real.sqrt (S (i.val + 1))) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = (2 / 3 : ℝ) * ∑ r ∈ Finset.range g, ((S r : ℝ) * Real.sqrt (S r) -
          (S (r + 1) : ℝ) * Real.sqrt (S (r + 1))) := by
        rw [← Finset.mul_sum]; congr 1; rw [← Fin.sum_univ_eq_sum_range]
    _ = (2 / 3 : ℝ) * ((S 0 : ℝ) * Real.sqrt (S 0) - (S g : ℝ) * Real.sqrt (S g)) := by
        rw [Finset.sum_range_sub' (fun r => (S r : ℝ) * Real.sqrt (S r)) g]
    _ = (2 / 3 : ℝ) * ((∑ i : Fin g, k i : ℕ) : ℝ) *
          Real.sqrt ((∑ i : Fin g, k i : ℕ) : ℝ) := by
        have hS0 : S 0 = ∑ i : Fin g, k i := by
          dsimp [S]
          rw [Finset.filter_eq_self.mpr]
          intro j _; exact Nat.zero_le _
        have hSg : S g = 0 := by
          dsimp [S]
          have : Finset.univ.filter (fun j : Fin g => g ≤ j.val) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
              iff_false, not_le]; exact j.isLt
          rw [this, Finset.sum_empty]
        rw [hS0, hSg]; simp only [CharP.cast_eq_zero, zero_mul, sub_zero]; ring

/-- **Lemma 14.6 (symmetric-John outer sandwich):**
`(1/d) • E_D ⊆ E_K` and `K - K ⊆ (2 √d) • E_D`. -/
theorem symmetric_john_outer_sandwich {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K E_K E_D : Set V} {a : V} {d : ℝ} (hd : 0 < d)
    (hEK_conv : Convex ℝ E_K) (_hEK_zero : (0 : V) ∈ E_K)
    (hEK_symm : ∀ z ∈ E_K, -z ∈ E_K)
    (hK_in : a +ᵥ E_K ⊆ K) (hK_out : K ⊆ a +ᵥ (d • E_K))
    (hED_in : E_D ⊆ (1 / 2 : ℝ) • (K - K))
    (hED_out : (1 / 2 : ℝ) • (K - K) ⊆ (Real.sqrt d) • E_D) :
    (1 / d) • E_D ⊆ E_K ∧ a +ᵥ ((1 / d) • E_D) ⊆ K ∧ K - K ⊆ (2 * Real.sqrt d) • E_D := by
  have hED_sub : (1 / d) • E_D ⊆ E_K := by
    intro w hw
    rcases hw with ⟨u, huED, rfl⟩
    have huD : u ∈ (1 / 2 : ℝ) • (K - K) := hED_in huED
    rcases huD with ⟨z, hzKK, rfl⟩
    rcases hzKK with ⟨x, hxK, y, hyK, rfl⟩
    obtain ⟨ux, hux, hx_eq⟩ := hK_out hxK
    obtain ⟨uy, huy, hy_eq⟩ := hK_out hyK
    rcases hux with ⟨vx, hvx, rfl⟩
    rcases huy with ⟨vy, hvy, rfl⟩
    have hzx : x = a + d • vx := hx_eq.symm
    have hzy : y = a + d • vy := hy_eq.symm
    have hcomb : (1 / 2 : ℝ) • vx + (1 / 2 : ℝ) • (-vy) ∈ E_K :=
      hEK_conv hvx (hEK_symm vy hvy) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / d) • ((1 / 2 : ℝ) • (x - y)) = (1 / 2 : ℝ) • vx + (1 / 2 : ℝ) • (-vy) := by
      rw [hzx, hzy]
      have hd0 : d ≠ 0 := ne_of_gt hd
      calc (1 / d) • ((1 / 2 : ℝ) • ((a + d • vx) - (a + d • vy)))
          = (1 / d) • ((1 / 2 : ℝ) • (d • (vx - vy))) := by simp [smul_sub]
        _ = ((1 / d) * (1 / 2 : ℝ) * d) • (vx - vy) := by simp [smul_smul, mul_assoc]
        _ = (1 / 2 : ℝ) • (vx - vy) := by congr 1; field_simp [hd0]
        _ = (1 / 2 : ℝ) • vx + (1 / 2 : ℝ) • (-vy) := by simp [sub_eq_add_neg, smul_add]
    change (1 / d) • ((1 / 2 : ℝ) • (x - y)) ∈ E_K
    rwa [heq]
  refine ⟨hED_sub, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact hK_in ⟨w, hED_sub hw, rfl⟩
  · intro z hzKK
    have hzD : (1 / 2 : ℝ) • z ∈ (1 / 2 : ℝ) • (K - K) := Set.smul_mem_smul_set hzKK
    obtain ⟨u, huED, hu_eq⟩ := hED_out hzD
    change Real.sqrt d • u = (1 / 2 : ℝ) • z at hu_eq
    refine ⟨u, huED, ?_⟩
    change (2 * Real.sqrt d) • u = z
    calc (2 * Real.sqrt d) • u = (2 : ℝ) • (Real.sqrt d • u) := by rw [smul_smul]
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • z) := by rw [hu_eq]
      _ = z := by simp [smul_smul]

end SharpenedO_m2

section AdaptiveDecisionTreeAndConstant

/-- Continuous piecewise octave-linear cut weight `χ_u(hi / lo)` as a sum of `J` ramps. -/
noncomputable def octaveChi (A : ℝ) (J : ℕ) (hi lo : ℝ) : ℝ :=
  if lo ≤ 0 then 1
  else
    ∑ r ∈ Finset.range J,
      (1 / (J : ℝ)) * min 1 (max 0 (((hi / lo) - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))

lemma octaveChi_nonneg (A : ℝ) (J : ℕ) (hi lo : ℝ) : 0 ≤ octaveChi A J hi lo := by
  unfold octaveChi
  split_ifs
  · exact zero_le_one
  · refine Finset.sum_nonneg fun r _ => ?_
    exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg J)) (le_min zero_le_one (le_max_left _ _))

lemma octaveChi_le_one (A : ℝ) (J : ℕ) (hJ : 1 ≤ J) (hi lo : ℝ) : octaveChi A J hi lo ≤ 1 := by
  unfold octaveChi
  split_ifs
  · exact le_rfl
  · have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ∑ r ∈ Finset.range J,
          (1 / (J : ℝ)) * min 1 (max 0 (((hi / lo) - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))
        ≤ ∑ _r ∈ Finset.range J, (1 / (J : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg zero_le_one (Nat.cast_nonneg J))
      _ = 1 := by simp [Finset.sum_const, Finset.card_range, hJ0]

lemma octaveChi_eq_zero_of_le (A : ℝ) (hA : 0 < A) (J : ℕ) {hi lo : ℝ}
    (hlo : 0 < lo) (hle : hi ≤ A * lo) : octaveChi A J hi lo = 0 := by
  unfold octaveChi
  rw [if_neg (not_le.mpr hlo)]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hq : hi / lo ≤ A * (2 : ℝ) ^ r := by
    calc hi / lo ≤ A := (div_le_iff₀ hlo).mpr hle
      _ ≤ A * (2 : ℝ) ^ r := le_mul_of_one_le_right hA.le hpow
  have hnum : (hi / lo - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (by positivity)
  simp [max_eq_left hnum]

lemma octaveChi_eq_one_of_ge (A : ℝ) (hA : 0 < A) (J : ℕ) (hJ : 1 ≤ J) {hi lo : ℝ}
    (hlo : 0 < lo) (hge : A * (2 : ℝ) ^ J * lo ≤ hi) : octaveChi A J hi lo = 1 := by
  unfold octaveChi
  rw [if_neg (not_le.mpr hlo)]
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ r ∈ Finset.range J,
      min 1 (max 0 (((hi / lo) - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) = 1 := by
    intro r hr
    have hr_lt : r + 1 ≤ J := Finset.mem_range.mp hr
    have hpow : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ J := pow_le_pow_right₀ (by norm_num) hr_lt
    have hq : A * (2 : ℝ) ^ (r + 1) ≤ hi / lo := by
      rw [le_div_iff₀ hlo]
      calc A * (2 : ℝ) ^ (r + 1) * lo = (A * lo) * (2 : ℝ) ^ (r + 1) := by ring
        _ ≤ (A * lo) * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA.le hlo.le)
        _ = A * (2 : ℝ) ^ J * lo := by ring
        _ ≤ hi := hge
    have h1 : 1 ≤ ((hi / lo) - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) := by
      rw [le_div_iff₀ (by positivity)]
      have h2p : A * (2 : ℝ) ^ (r + 1) = 2 * (A * (2 : ℝ) ^ r) := by rw [pow_succ]; ring
      linarith
    simp [le_trans zero_le_one h1, h1]
  calc ∑ r ∈ Finset.range J,
        (1 / (J : ℝ)) * min 1 (max 0 (((hi / lo) - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))
      = ∑ _r ∈ Finset.range J, (1 / (J : ℝ)) * 1 := by
        refine Finset.sum_congr rfl fun r hr => by rw [hterm r hr]
    _ = 1 := by simp [Finset.sum_const, Finset.card_range, hJ0]

private lemma clamp01_sub_le {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    min 1 (max 0 x₂) - min 1 (max 0 x₁) ≤ x₂ - x₁ := by
  have hmax : max 0 x₂ - max 0 x₁ ≤ x₂ - x₁ := by
    rcases le_total 0 x₁ with h1 | h1 <;> rcases le_total 0 x₂ with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; linarith
  have hmin : min 1 (max 0 x₂) - min 1 (max 0 x₁) ≤ max 0 x₂ - max 0 x₁ := by
    rcases le_total (max 0 x₁) 1 with h1 | h1 <;> rcases le_total (max 0 x₂) 1 with h2 | h2
    · rw [min_eq_right h1, min_eq_right h2]
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_left h1, min_eq_right h2]; linarith [max_le_max (le_refl (0 : ℝ)) hx]
    · rw [min_eq_left h1, min_eq_left h2]; simpa using sub_nonneg.mpr (max_le_max (le_refl (0 : ℝ)) hx)
  linarith

private lemma ramp_diff_le {a q₁ q₂ : ℝ} (ha : 0 < a) (hq : q₁ ≤ q₂) :
    |min 1 (max 0 ((q₂ - a) / a)) - min 1 (max 0 ((q₁ - a) / a))| ≤ (q₂ - q₁) / a := by
  have hmono : min 1 (max 0 ((q₁ - a) / a)) ≤ min 1 (max 0 ((q₂ - a) / a)) :=
    min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hq a) ha.le))
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  have h := clamp01_sub_le (div_le_div_of_nonneg_right (sub_le_sub_right hq a) ha.le)
  have heq : (q₂ - a) / a - (q₁ - a) / a = (q₂ - q₁) / a := by ring
  linarith

private lemma ramp_zero_of_disjoint {a q₁ q₂ : ℝ} (ha : 0 < a) (hq : q₁ ≤ q₂)
    (h : q₂ ≤ a ∨ 2 * a ≤ q₁) :
    min 1 (max 0 ((q₂ - a) / a)) - min 1 (max 0 ((q₁ - a) / a)) = 0 := by
  rcases h with hle | hge
  · have h1 : (q₁ - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    have h2 : (q₂ - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
    simp [max_eq_left h1, max_eq_left h2]
  · have h1 : 1 ≤ (q₁ - a) / a := by rw [le_div_iff₀ ha]; linarith
    have h2 : 1 ≤ (q₂ - a) / a := by rw [le_div_iff₀ ha]; linarith
    simp [le_trans zero_le_one h1, h1, le_trans zero_le_one h2, h2]

private lemma ramp_diff_le_noabs {a q₁ q₂ : ℝ} (ha : 0 < a) (hq : q₁ ≤ q₂) :
    min 1 (max 0 ((q₂ - a) / a)) - min 1 (max 0 ((q₁ - a) / a)) ≤ (q₂ - q₁) / a := by
  have h := clamp01_sub_le (div_le_div_of_nonneg_right (sub_le_sub_right hq a) ha.le)
  have heq : (q₂ - a) / a - (q₁ - a) / a = (q₂ - q₁) / a := by ring
  linarith

private lemma sum_ramps_bound (A : ℝ) (hA : 0 < A) (J : ℕ) {q_lo q_hi : ℝ}
    (hq_lo_pos : 0 < q_lo) (hqq' : q_hi ≤ (5 / 3 : ℝ) * q_lo) (hle : q_lo ≤ q_hi) :
    ∑ r ∈ Finset.range J,
      (min 1 (max 0 ((q_hi - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
       min 1 (max 0 ((q_lo - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))) ≤
      3 * (q_hi - q_lo) / q_lo := by
  classical
  let f : ℕ → ℝ := fun r =>
    min 1 (max 0 ((q_hi - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
    min 1 (max 0 ((q_lo - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))
  have hf_nn : ∀ r : ℕ, 0 ≤ f r := fun r =>
    sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub_right hle _) (by positivity))))
  let act := (Finset.range J).filter (fun r : ℕ => A * (2 : ℝ) ^ r < q_hi ∧ q_lo < 2 * (A * (2 : ℝ) ^ r))
  have hact_eq : ∑ r ∈ Finset.range J, f r = ∑ r ∈ act, f r := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J)
      (fun r : ℕ => A * (2 : ℝ) ^ r < q_hi ∧ q_lo < 2 * (A * (2 : ℝ) ^ r))]
    have h0 : ∑ r ∈ (Finset.range J).filter
        (fun r : ℕ => ¬(A * (2 : ℝ) ^ r < q_hi ∧ q_lo < 2 * (A * (2 : ℝ) ^ r))), f r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hnot := (Finset.mem_filter.mp hr).2
      rw [not_and_or] at hnot
      refine ramp_zero_of_disjoint (by positivity) hle ?_
      rcases hnot with h1 | h2
      · exact Or.inl (le_of_not_gt h1)
      · exact Or.inr (le_of_not_gt h2)
    change (∑ r ∈ act, f r) + _ = ∑ r ∈ act, f r
    rw [h0, add_zero]
  rw [show (∑ r ∈ Finset.range J,
      (min 1 (max 0 ((q_hi - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
       min 1 (max 0 ((q_lo - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))))) =
      ∑ r ∈ Finset.range J, f r from rfl, hact_eq]
  by_cases hne : act.Nonempty
  · obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := act.exists_min_image id hne
    have hr₀_prop := (Finset.mem_filter.mp hr₀_mem).2
    have hsub_pair : act ⊆ {r₀, r₀ + 1} := by
      intro r hr
      have hr_prop := (Finset.mem_filter.mp hr).2
      have hr_ge : r₀ ≤ r := hr₀_min r hr
      have hnot2 : ¬ (r₀ + 2 ≤ r) := by
        intro h2
        have hpow : (4 : ℝ) * (A * (2 : ℝ) ^ r₀) ≤ A * (2 : ℝ) ^ r := by
          have : (2 : ℝ) ^ (r₀ + 2) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) h2
          calc (4 : ℝ) * (A * (2 : ℝ) ^ r₀) = A * (2 : ℝ) ^ (r₀ + 2) := by ring
            _ ≤ A * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left this hA.le
        linarith [hr₀_prop.2, hr_prop.1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have ha0 : q_lo / 2 < A * (2 : ℝ) ^ r₀ := by linarith [hr₀_prop.2]
    have hterm0 : f r₀ ≤ (q_hi - q_lo) / (A * (2 : ℝ) ^ r₀) :=
      ramp_diff_le_noabs (by positivity) hle
    have hterm1 : f (r₀ + 1) ≤ (q_hi - q_lo) / (2 * (A * (2 : ℝ) ^ r₀)) := by
      have hpow : A * (2 : ℝ) ^ (r₀ + 1) = 2 * (A * (2 : ℝ) ^ r₀) := by ring
      dsimp [f]
      rw [hpow]
      exact ramp_diff_le_noabs (by positivity) hle
    have hsum_le : ∑ r ∈ act, f r ≤ f r₀ + f (r₀ + 1) := by
      calc ∑ r ∈ act, f r
          ≤ ∑ r ∈ ({r₀, r₀ + 1} : Finset ℕ), f r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pair fun r _ _ => hf_nn r
        _ = f r₀ + f (r₀ + 1) := Finset.sum_pair (by omega)
    calc ∑ r ∈ act, f r
        ≤ f r₀ + f (r₀ + 1) := hsum_le
      _ ≤ (q_hi - q_lo) / (A * (2 : ℝ) ^ r₀) + (q_hi - q_lo) / (2 * (A * (2 : ℝ) ^ r₀)) :=
          add_le_add hterm0 hterm1
      _ = (3 / 2 : ℝ) * (q_hi - q_lo) / (A * (2 : ℝ) ^ r₀) := by ring
      _ ≤ (3 / 2 : ℝ) * (q_hi - q_lo) / (q_lo / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by linarith) ha0.le
      _ = 3 * (q_hi - q_lo) / q_lo := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)) hq_lo_pos.le

/-- **Octave-linear cut weight stability:** when `δ ≤ lo / 4` and `δ ≤ lo' / 4`,
`|octaveChi A J hi lo - octaveChi A J hi' lo'| ≤ (8 / J) * δ / lo`. -/
theorem octaveChi_variation_le (A : ℝ) (hA : 0 < A) (J : ℕ) (hJ : 1 ≤ J)
    {hi lo hi' lo' δ : ℝ} (hδ : 0 ≤ δ) (hlo : 0 < lo) (hlo' : 0 < lo')
    (hle : lo ≤ hi) (hle' : lo' ≤ hi')
    (hhi_d : |hi - hi'| ≤ δ) (hlo_d : |lo - lo'| ≤ δ)
    (hsmall : δ ≤ lo / 4) (_hsmall' : δ ≤ lo' / 4) :
    |octaveChi A J hi lo - octaveChi A J hi' lo'| ≤ (8 / (J : ℝ)) * δ / lo := by
  set q := hi / lo
  set q' := hi' / lo'
  set q_lo := min q q'
  set q_hi := max q q'
  have hhi_nn : 0 ≤ hi := le_trans hlo.le hle
  have hhi'_nn : 0 ≤ hi' := le_trans hlo'.le hle'
  have hq_lo_pos : 1 ≤ q_lo := le_min ((one_le_div hlo).mpr hle) ((one_le_div hlo').mpr hle')
  have hlo_ratio : (3 / 4 : ℝ) * lo ≤ lo' ∧ lo' ≤ (5 / 4 : ℝ) * lo := by
    have := abs_le.mp hlo_d; constructor <;> linarith
  have hhi_ratio : (3 / 4 : ℝ) * hi ≤ hi' ∧ hi' ≤ (5 / 4 : ℝ) * hi := by
    have := abs_le.mp hhi_d; constructor <;> linarith
  have hqq' : q_hi ≤ (5 / 3 : ℝ) * q_lo := by
    rcases le_total q q' with h | h
    · simp only [q_lo, q_hi, min_eq_left h, max_eq_right h, q, q']
      rw [mul_div_assoc', div_le_div_iff₀ hlo' hlo]
      calc hi' * lo ≤ ((5 / 4 : ℝ) * hi) * lo := mul_le_mul_of_nonneg_right hhi_ratio.2 hlo.le
        _ = (5 / 3 : ℝ) * hi * ((3 / 4 : ℝ) * lo) := by ring
        _ ≤ (5 / 3 : ℝ) * hi * lo' := mul_le_mul_of_nonneg_left hlo_ratio.1 (by positivity)
    · simp only [q_lo, q_hi, min_eq_right h, max_eq_left h, q, q']
      rw [mul_div_assoc', div_le_div_iff₀ hlo hlo']
      calc hi * lo' ≤ hi * ((5 / 4 : ℝ) * lo) := mul_le_mul_of_nonneg_left hlo_ratio.2 hhi_nn
        _ = (5 / 3 : ℝ) * ((3 / 4 : ℝ) * hi) * lo := by ring
        _ ≤ (5 / 3 : ℝ) * hi' * lo :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_ratio.1 (by norm_num)) hlo.le
  have hq_diff : q_hi - q_lo ≤ (8 / 3 : ℝ) * q_lo * δ / lo := by
    rcases le_total q q' with h | h
    · simp only [q_lo, q_hi, min_eq_left h, max_eq_right h, q, q']
      have h1 : hi' ≤ hi + δ := by linarith [(abs_le.mp hhi_d).1]
      have h2 : lo - δ ≤ lo' := by linarith [(abs_le.mp hlo_d).2]
      have h3 : 0 < lo - δ := by linarith
      calc hi' / lo' - hi / lo
          ≤ (hi + δ) / (lo - δ) - hi / lo :=
            sub_le_sub_right (div_le_div₀ (by positivity) h1 h3 h2) _
        _ = δ * (hi + lo) / (lo * (lo - δ)) := by field_simp [ne_of_gt hlo, ne_of_gt h3]; ring
        _ ≤ δ * (2 * hi) / (lo * ((3 / 4 : ℝ) * lo)) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_left (by linarith) hδ
            · positivity
            · exact mul_le_mul_of_nonneg_left (by linarith) hlo.le
        _ = (8 / 3 : ℝ) * (hi / lo) * δ / lo := by field_simp [ne_of_gt hlo]; ring
    · simp only [q_lo, q_hi, min_eq_right h, max_eq_left h, q, q']
      by_cases hlo_cmp : lo' ≤ lo
      · have h1 : hi ≤ hi' + δ := by linarith [(abs_le.mp hhi_d).2]
        have hq'1 : 1 ≤ hi' / lo' := (one_le_div hlo').mpr hle'
        calc hi / lo - hi' / lo'
            ≤ (hi' + δ) / lo' - hi' / lo' :=
              sub_le_sub_right (div_le_div₀ (by positivity) h1 hlo' hlo_cmp) _
          _ = δ / lo' := by ring
          _ ≤ (4 / 3 : ℝ) * δ / lo := by
              rw [div_le_div_iff₀ hlo' hlo]
              calc δ * lo = (4 / 3 : ℝ) * δ * ((3 / 4 : ℝ) * lo) := by ring
                _ ≤ (4 / 3 : ℝ) * δ * lo' := mul_le_mul_of_nonneg_left hlo_ratio.1 (by positivity)
          _ ≤ (8 / 3 : ℝ) * (hi' / lo') * δ / lo := by
              have hfac : (4 / 3 : ℝ) ≤ (8 / 3 : ℝ) * (hi' / lo') := by linarith
              calc (4 / 3 : ℝ) * δ / lo = (4 / 3 : ℝ) * (δ / lo) := by ring
                _ ≤ ((8 / 3 : ℝ) * (hi' / lo')) * (δ / lo) :=
                    mul_le_mul_of_nonneg_right hfac (div_nonneg hδ hlo.le)
                _ = (8 / 3 : ℝ) * (hi' / lo') * δ / lo := by ring
      · push_neg at hlo_cmp
        have h1 : hi ≤ hi' + δ := by linarith [(abs_le.mp hhi_d).2]
        have h2 : lo' - lo ≤ δ := by linarith [(abs_le.mp hlo_d).1]
        calc hi / lo - hi' / lo'
            ≤ (hi' + δ) / lo - hi' / lo' :=
              sub_le_sub_right (div_le_div_of_nonneg_right h1 hlo.le) _
          _ = (δ * lo' + hi' * (lo' - lo)) / (lo * lo') := by
              field_simp [ne_of_gt hlo, ne_of_gt hlo']; ring
          _ ≤ (δ * lo' + hi' * δ) / (lo * lo') := by
              apply div_le_div_of_nonneg_right _ (mul_nonneg hlo.le hlo'.le)
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hhi'_nn)
          _ ≤ (δ * (2 * hi')) / (lo * lo') := by
              apply div_le_div_of_nonneg_right _ (mul_nonneg hlo.le hlo'.le)
              have hmul : δ * lo' ≤ δ * hi' := mul_le_mul_of_nonneg_left hle' hδ
              linarith
          _ = 2 * (hi' / lo') * δ / lo := by
              field_simp [ne_of_gt hlo, ne_of_gt hlo']; ring
          _ ≤ (8 / 3 : ℝ) * (hi' / lo') * δ / lo := by
              calc 2 * (hi' / lo') * δ / lo = 2 * ((hi' / lo') * δ / lo) := by ring
                _ ≤ (8 / 3 : ℝ) * ((hi' / lo') * δ / lo) :=
                    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                _ = (8 / 3 : ℝ) * (hi' / lo') * δ / lo := by ring
  unfold octaveChi
  rw [if_neg (not_le.mpr hlo), if_neg (not_le.mpr hlo')]
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℝ := fun r =>
    min 1 (max 0 ((q - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
    min 1 (max 0 ((q' - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))
  have hsum_eq :
      ∑ r ∈ Finset.range J, (1 / (J : ℝ)) * min 1 (max 0 ((q - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
      ∑ r ∈ Finset.range J, (1 / (J : ℝ)) * min 1 (max 0 ((q' - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) =
      (1 / (J : ℝ)) * ∑ r ∈ Finset.range J, g r := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp [g]; ring
  rw [hsum_eq, abs_mul, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg J))]
  have hg_abs : ∀ r : ℕ, |g r| =
      min 1 (max 0 ((q_hi - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
      min 1 (max 0 ((q_lo - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) := by
    intro r
    rcases le_total q q' with h | h
    · simp only [g, q_lo, q_hi, min_eq_left h, max_eq_right h]
      rw [← abs_neg, neg_sub]
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      apply min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right h _) (by positivity)))
    · simp only [g, q_lo, q_hi, min_eq_right h, max_eq_left h]
      apply abs_of_nonneg
      apply sub_nonneg.mpr
      apply min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right h _) (by positivity)))
  have hsum_abs : |∑ r ∈ Finset.range J, g r| ≤ 3 * (q_hi - q_lo) / q_lo := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    simp_rw [hg_abs]
    exact sum_ramps_bound A hA J (by linarith) hqq' min_le_max
  calc (1 / (J : ℝ)) * |∑ r ∈ Finset.range J, g r|
      ≤ (1 / (J : ℝ)) * (3 * (q_hi - q_lo) / q_lo) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ ≤ (1 / (J : ℝ)) * (3 * ((8 / 3 : ℝ) * q_lo * δ / lo) / q_lo) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_diff (by norm_num)) (by linarith)
    _ = (8 / (J : ℝ)) * δ / lo := by
        have hq0 : q_lo ≠ 0 := by linarith
        field_simp [hJ0, hq0, ne_of_gt hlo]; ring

section TreeEngine

variable {Body V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Recursive top-down adaptive decision-tree evaluator (Theorems 11.1, 13.1, 14.7). -/
noncomputable def evalTree (chi : List Bool → Body → ℝ) (leaf : List Bool → Body → V) :
    ℕ → List Bool → Body → V
  | 0, u, K => leaf u K
  | rem + 1, u, K =>
      let w := chi u K
      w • evalTree chi leaf rem (true :: u) K + (1 - w) • evalTree chi leaf rem (false :: u) K

/-- Inductive active-leaf predicate: `LeafReachable chi rem u K C` means leaf `C` is
reached from `(rem, u)` with nonzero product of weights. -/
def LeafReachable (chi : List Bool → Body → ℝ) : ℕ → List Bool → Body → List Bool → Prop
  | 0, u, _, C => C = u
  | rem + 1, u, K, C =>
      (0 < chi u K ∧ LeafReachable chi rem (true :: u) K C) ∨
      (chi u K < 1 ∧ LeafReachable chi rem (false :: u) K C)

/-- **Adaptive decision-tree membership:** if every reachable leaf lies in convex `S`
and cut weights lie in `[0, 1]`, then `evalTree chi leaf rem u K ∈ S`. -/
theorem adaptive_decision_tree_mem (chi : List Bool → Body → ℝ)
    (leaf : List Bool → Body → V) (S : Set V) (hS : Convex ℝ S) (K : Body)
    (hchi : ∀ u, 0 ≤ chi u K ∧ chi u K ≤ 1) :
    ∀ (rem : ℕ) (u : List Bool),
      (∀ C, LeafReachable chi rem u K C → leaf C K ∈ S) →
      evalTree chi leaf rem u K ∈ S := by
  intro rem
  induction rem with
  | zero =>
    intro u hleaf
    exact hleaf u rfl
  | succ rem ih =>
    intro u hleaf
    dsimp [evalTree]
    set w := chi u K
    have hw0 : 0 ≤ w := (hchi u).1
    have hw1 : w ≤ 1 := (hchi u).2
    by_cases hw_zero : w = 0
    · rw [hw_zero, zero_smul, sub_zero, one_smul, zero_add]
      refine ih (false :: u) fun C hC => hleaf C (Or.inr ⟨by linarith, hC⟩)
    · by_cases hw_one : w = 1
      · rw [hw_one, one_smul, sub_self, zero_smul, add_zero]
        refine ih (true :: u) fun C hC => hleaf C (Or.inl ⟨by linarith, hC⟩)
      · have hw_pos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_zero)
        have hw_lt : w < 1 := lt_of_le_of_ne hw1 hw_one
        have hT : evalTree chi leaf rem (true :: u) K ∈ S :=
          ih (true :: u) fun C hC => hleaf C (Or.inl ⟨hw_pos, hC⟩)
        have hF : evalTree chi leaf rem (false :: u) K ∈ S :=
          ih (false :: u) fun C hC => hleaf C (Or.inr ⟨hw_lt, hC⟩)
        exact hS hT hF hw0 (sub_nonneg.mpr hw1) (add_sub_cancel w 1)

/-- **Adaptive decision-tree backward-induction Lipschitz theorem:**
abstracts the exact backward induction of Theorems 11.1, 13.1, and 14.7.
At every pair `(K, L)` satisfying an invariant `Inv rem u K L`:
- at leaves (`rem = 0`), `‖leaf u K - leaf u L‖ ≤ C_leaf * δ`;
- at internal nodes (`rem + 1`), either the large-perturbation regime holds directly
  (`‖evalTree ... (rem+1) u K - evalTree ... (rem+1) u L‖ ≤ C_leaf * δ`),
  or the small-perturbation regime passes `Inv rem` to active branches (`0 < chi v K ∨ 0 < chi v L`
  for `true`, and `chi v K < 1 ∨ chi v L < 1` for `false`) with cross term `≤ step_err * δ`. -/
theorem adaptive_decision_tree_lipschitz
    (chi : List Bool → Body → ℝ) (leaf : List Bool → Body → V)
    (Inv : ℕ → List Bool → Body → Body → Prop)
    (C_leaf step_err δ : ℝ) (hδ : 0 ≤ δ) (hstep : 0 ≤ step_err)
    (hchi : ∀ u K, 0 ≤ chi u K ∧ chi u K ≤ 1)
    (hbase : ∀ u K L, Inv 0 u K L → ‖leaf u K - leaf u L‖ ≤ C_leaf * δ)
    (hind : ∀ rem u K L, Inv (rem + 1) u K L →
      ‖evalTree chi leaf (rem + 1) u K - evalTree chi leaf (rem + 1) u L‖ ≤ C_leaf * δ ∨
      ((0 < chi u K → 0 < chi u L → Inv rem (true :: u) K L) ∧
       (chi u K < 1 → chi u L < 1 → Inv rem (false :: u) K L) ∧
       (chi u L ≤ chi u K →
         (0 < chi u L → Inv rem (true :: u) K L) ∧
         (chi u L < 1 → Inv rem (false :: u) K L) ∧
         (chi u K - chi u L) * ‖evalTree chi leaf rem (true :: u) K - evalTree chi leaf rem (false :: u) K‖ ≤ step_err * δ) ∧
       (chi u K ≤ chi u L →
         (0 < chi u K → Inv rem (true :: u) L K) ∧
         (chi u K < 1 → Inv rem (false :: u) L K) ∧
         (chi u L - chi u K) * ‖evalTree chi leaf rem (true :: u) L - evalTree chi leaf rem (false :: u) L‖ ≤ step_err * δ))) :
    ∀ (rem : ℕ) (u : List Bool) (K L : Body), Inv rem u K L →
      ‖evalTree chi leaf rem u K - evalTree chi leaf rem u L‖ ≤ (C_leaf + (rem : ℝ) * step_err) * δ := by
  intro rem
  induction rem with
  | zero =>
    intro u K L hInv
    simpa using hbase u K L hInv
  | succ rem ih =>
    intro u K L hInv
    rcases hind rem u K L hInv with hlarge | ⟨_, _, hKL, hLK⟩
    · have hadd : C_leaf * δ ≤ (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by
        have h0 : 0 ≤ ((rem + 1 : ℕ) : ℝ) * step_err * δ := by positivity
        nlinarith
      exact le_trans hlarge hadd
    · have hsplit : ∀ A B : Body, chi u B ≤ chi u A →
          (0 < chi u B → Inv rem (true :: u) A B) →
          (chi u B < 1 → Inv rem (false :: u) A B) →
          (chi u A - chi u B) * ‖evalTree chi leaf rem (true :: u) A - evalTree chi leaf rem (false :: u) A‖ ≤ step_err * δ →
          ‖evalTree chi leaf (rem + 1) u A - evalTree chi leaf (rem + 1) u B‖ ≤
            (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by
        intro A B hBA hT hF hcross
        set wA := chi u A
        set wB := chi u B
        set T_A := evalTree chi leaf rem (true :: u) A
        set F_A := evalTree chi leaf rem (false :: u) A
        set T_B := evalTree chi leaf rem (true :: u) B
        set F_B := evalTree chi leaf rem (false :: u) B
        have hwB0 : 0 ≤ wB := (hchi u B).1
        have hwB1 : wB ≤ 1 := (hchi u B).2
        have hdiff_eq : evalTree chi leaf (rem + 1) u A - evalTree chi leaf (rem + 1) u B =
            wB • (T_A - T_B) + (1 - wB) • (F_A - F_B) + (wA - wB) • (T_A - F_A) := by
          dsimp only [evalTree, wA, wB, T_A, F_A, T_B, F_B]
          module
        have htermT : ‖wB • (T_A - T_B)‖ ≤ wB * ((C_leaf + (rem : ℝ) * step_err) * δ) := by
          rw [norm_smul, Real.norm_of_nonneg hwB0]
          by_cases h0 : wB = 0
          · simp [h0]
          · have hpos : 0 < wB := lt_of_le_of_ne hwB0 (Ne.symm h0)
            exact mul_le_mul_of_nonneg_left (ih (true :: u) A B (hT hpos)) hwB0
        have htermF : ‖(1 - wB) • (F_A - F_B)‖ ≤ (1 - wB) * ((C_leaf + (rem : ℝ) * step_err) * δ) := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hwB1)]
          by_cases h1 : wB = 1
          · simp [h1]
          · have hlt : wB < 1 := lt_of_le_of_ne hwB1 h1
            exact mul_le_mul_of_nonneg_left (ih (false :: u) A B (hF hlt)) (sub_nonneg.mpr hwB1)
        have htermC : ‖(wA - wB) • (T_A - F_A)‖ ≤ step_err * δ := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hBA)]
          exact hcross
        calc ‖evalTree chi leaf (rem + 1) u A - evalTree chi leaf (rem + 1) u B‖
            = ‖wB • (T_A - T_B) + (1 - wB) • (F_A - F_B) + (wA - wB) • (T_A - F_A)‖ := by rw [hdiff_eq]
          _ ≤ ‖wB • (T_A - T_B) + (1 - wB) • (F_A - F_B)‖ + ‖(wA - wB) • (T_A - F_A)‖ := norm_add_le _ _
          _ ≤ (‖wB • (T_A - T_B)‖ + ‖(1 - wB) • (F_A - F_B)‖) + ‖(wA - wB) • (T_A - F_A)‖ :=
              add_le_add_right (norm_add_le _ _) _
          _ ≤ (wB * ((C_leaf + (rem : ℝ) * step_err) * δ) +
               (1 - wB) * ((C_leaf + (rem : ℝ) * step_err) * δ)) + step_err * δ :=
              add_le_add (add_le_add htermT htermF) htermC
          _ = (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by
              push_cast; ring
      rcases le_total (chi u L) (chi u K) with h | h
      · obtain ⟨hT, hF, hcross⟩ := hKL h
        exact hsplit K L h hT hF hcross
      · obtain ⟨hT, hF, hcross⟩ := hLK h
        rw [norm_sub_rev]
        exact hsplit L K h hT hF hcross

end TreeEngine

private lemma exp_one_le_279_div_100 : Real.exp 1 ≤ 279 / 100 := by
  have hexp : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 20 : ℝ)
    linarith
  have hinv : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
    have hpos : 0 < Real.exp (1 / 20 : ℝ) := Real.exp_pos _
    have hneg : Real.exp (-1 / 20 : ℝ) = (Real.exp (1 / 20 : ℝ))⁻¹ := by
      have : (-1 / 20 : ℝ) = -(1 / 20 : ℝ) := by ring
      rw [this, Real.exp_neg]
    rw [hneg] at hexp
    rw [← inv_inv (Real.exp (1 / 20 : ℝ))]
    calc (Real.exp (1 / 20 : ℝ))⁻¹⁻¹ ≤ (19 / 20 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hexp
      _ = 20 / 19 := by norm_num
  have h20 : Real.exp 1 = (Real.exp (1 / 20 : ℝ)) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (Real.exp (1 / 20 : ℝ)) ^ 20 ≤ (20 / 19 : ℝ) ^ 20 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hinv 20
    _ ≤ 279 / 100 := by norm_num

/-- **Theorem 14.7 arithmetic verification:** for every dimension `m ≥ 2` and
Steiner constant `0 ≤ c_m ≤ √m`, the closed-form Theorem 14.7 bound is at most `450 m²`. -/
theorem theorem_14_7_constant_le_450_m_sq (m : ℕ) (hm : 2 ≤ m) {c_m : ℝ}
    (hc0 : 0 ≤ c_m) (hcm : c_m ≤ Real.sqrt m) :
    Real.exp 1 * (c_m + 1) * (54 * (m : ℝ) * Real.sqrt m + m) +
      185 * (m : ℝ) ^ 2 + Real.exp 1 * (c_m + 1) + 6 ≤ 450 * (m : ℝ) ^ 2 := by
  have he : Real.exp 1 ≤ 279 / 100 := exp_one_le_279_div_100
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set s : ℝ := Real.sqrt m
  have hs0 : 0 ≤ s := Real.sqrt_nonneg m
  have hs2 : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have h1 : Real.exp 1 * (c_m + 1) * (54 * (m : ℝ) * s + m) +
      185 * (m : ℝ) ^ 2 + Real.exp 1 * (c_m + 1) + 6 ≤
      (279 / 100 : ℝ) * (s + 1) * (54 * (m : ℝ) * s + m + 1) + 185 * (m : ℝ) ^ 2 + 6 := by
    have ha : Real.exp 1 * (c_m + 1) ≤ (279 / 100 : ℝ) * (s + 1) :=
      mul_le_mul he (by linarith) (by linarith) (by norm_num)
    have hb : 0 ≤ 54 * (m : ℝ) * s + m + 1 := by positivity
    nlinarith
  refine le_trans h1 ?_
  by_cases hm2 : m = 2
  · rw [hm2] at hs2 h1 ⊢
    have hs_ub : s ≤ 1415 / 1000 := by
      have : s ^ 2 ≤ (1415 / 1000 : ℝ) ^ 2 := by rw [hs2]; norm_num
      exact (abs_le_of_sq_le_sq' this (by norm_num)).2
    nlinarith [hs0, hs_ub, hs2]
  · by_cases hm3 : m = 3
    · rw [hm3] at hs2 h1 ⊢
      have hs_ub : s ≤ 1733 / 1000 := by
        have : s ^ 2 ≤ (1733 / 1000 : ℝ) ^ 2 := by rw [hs2]; norm_num
        exact (abs_le_of_sq_le_sq' this (by norm_num)).2
      nlinarith [hs0, hs_ub, hs2]
    · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
      have hs2_ge : 2 ≤ s := by
        have : (2 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs2]; linarith
        nlinarith [hs0]
      -- Since `2 ≤ s`, `s + 1 ≤ (3 / 2) * s` and `m ≤ m * s / 2`, `1 ≤ m * s / 8`
      have h_lin : (s + 1) ≤ (3 / 2 : ℝ) * s := by linarith
      have h_ms : (m : ℝ) * s ≤ (m : ℝ) ^ 2 / 2 := by
        have : s ≤ (m : ℝ) / 2 := by nlinarith [hs2]
        nlinarith
      have h_m1 : (m : ℝ) + 1 ≤ (5 / 4 : ℝ) * (m : ℝ) := by linarith
      nlinarith [hs2, hs0, h_lin, h_ms, h_m1]

end AdaptiveDecisionTreeAndConstant

end PolynomialCore
end DefinableSelector
