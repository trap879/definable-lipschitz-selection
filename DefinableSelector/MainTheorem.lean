import DefinableSelector.Defs
import DefinableSelector.WeightsAndCross
import DefinableSelector.CoordAndSection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DefinableSelector.MainTheorem

Main Layer-1 results of `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`:
* `selector_mem` (Theorem 2.1 (1)): `selector θ K ∈ K.carrier`
* `selector_lipschitz` (Theorem 2.1 (2 & 4)): single-exponential `ℓ^∞`
  Hausdorff-Lipschitz bound with constant `C_rec θ m`
* `selector_euclidean_lipschitz` (Section 8): Euclidean norm transfer with
  constant `√m * C_rec θ m`
-/

open Set Finset

namespace DefinableSelector

/-- Theorem 2.1 (1): `selector θ K ∈ K.carrier` for all `m ≥ 1` and `θ ∈ (0, 1)`. -/
theorem selector_mem {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ K : CompactConvex m, selector θ K ∈ K.carrier
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, K => by
    obtain ⟨x, hx, hx0⟩ := centralSection_nonempty K 0
    have heq : selector θ K = x := by
      funext i
      fin_cases i
      exact hx0.symm
    rwa [heq]
  | m + 2, _, K => by
    simp only [selector]
    split_ifs with hZ
    · have hD : infDiam K = 0 := infDiam_eq_zero_of_totalWeight_eq_zero hθ1 K hZ
      obtain ⟨x, hx⟩ := K.nonempty
      rwa [← eq_coordMid_of_infDiam_eq_zero K hD hx]
    · have hZpos : 0 < totalWeight θ K :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeight_nonneg θ K i) (Ne.symm hZ)
      refine K.convex.sum_mem
        (fun i _ => div_nonneg (threshWeight_nonneg θ K i) (le_of_lt hZpos)) ?_ ?_
      · rw [← Finset.sum_div]
        exact div_self hZ
      · intro i _
        have hmem := selector_mem hθ0 hθ1 (m := m + 1) (by omega) (projSectionCC K i)
        rcases hmem with ⟨x, hxsec, hxrem⟩
        have hins : insertCoord i (coordMid K i) (selector θ (projSectionCC K i)) = x := by
          dsimp only [insertCoord]
          rw [← hxrem, ← hxsec.2]
          exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) i x
        rw [hins]
        exact hxsec.1

/-- Singleton-case helper: if `infDiam K = 0`, any `v ∈ L` is within `d_H(K, L)` of `coordMid K`. -/
lemma dist_coordMid_le_of_infDiam_eq_zero {m : ℕ} (K L : CompactConvex m)
    (hD : infDiam K = 0) {v : Fin m → ℝ} (hv : v ∈ L.carrier) :
    dist (coordMid K) v ≤ Metric.hausdorffDist K.carrier L.carrier := by
  obtain ⟨u, huK, hud⟩ :=
    exists_mem_dist_le_hausdorffDist L.isCompact K.isCompact K.nonempty hv
  rw [Metric.hausdorffDist_comm] at hud
  rw [eq_coordMid_of_infDiam_eq_zero K hD huK] at hud
  rwa [dist_comm]

/-- Theorem 2.1 (2 & 4): single-exponential `ℓ^∞` Hausdorff-Lipschitz bound. -/
theorem selector_lipschitz {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ K L : CompactConvex m,
      dist (selector θ K) (selector θ L) ≤
        C_rec θ m * Metric.hausdorffDist K.carrier L.carrier
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, K, L => by
    simp only [C_rec, one_mul, selector]
    rw [dist_pi_le_iff Metric.hausdorffDist_nonneg]
    intro i
    fin_cases i
    simpa [Real.dist_eq] using coordMid_dist_le K L 0
  | m + 2, _, K, L => by
    set δ := Metric.hausdorffDist K.carrier L.carrier
    have hδ : 0 ≤ δ := Metric.hausdorffDist_nonneg
    have hCm1 : 1 ≤ C_rec θ (m + 1) := C_rec_ge_one hθ0 hθ1 (by omega)
    have hCm2 : 1 ≤ C_rec θ (m + 2) := C_rec_ge_one hθ0 hθ1 (by omega)
    -- Section 6.1: singleton cases
    by_cases hZK : totalWeight θ K = 0
    · have hDK : infDiam K = 0 := infDiam_eq_zero_of_totalWeight_eq_zero hθ1 K hZK
      have hsK : selector θ K = coordMid K := by simp [selector, hZK]
      have hsL : selector θ L ∈ L.carrier := selector_mem hθ0 hθ1 (by omega) L
      rw [hsK]
      exact le_trans (dist_coordMid_le_of_infDiam_eq_zero K L hDK hsL) (by nlinarith)
    by_cases hZL : totalWeight θ L = 0
    · have hDL : infDiam L = 0 := infDiam_eq_zero_of_totalWeight_eq_zero hθ1 L hZL
      have hsL : selector θ L = coordMid L := by simp [selector, hZL]
      have hsK : selector θ K ∈ K.carrier := selector_mem hθ0 hθ1 (by omega) K
      rw [hsL, dist_comm]
      have h1 := dist_coordMid_le_of_infDiam_eq_zero L K hDL hsK
      rw [Metric.hausdorffDist_comm] at h1
      exact le_trans h1 (by nlinarith)
    -- Non-singleton case: Z_K > 0 and Z_L > 0
    have hZKpos : 0 < totalWeight θ K :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeight_nonneg θ K i) (Ne.symm hZK)
    have hZLpos : 0 < totalWeight θ L :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeight_nonneg θ L i) (Ne.symm hZL)
    set α : Fin (m + 2) → ℝ := fun i => threshWeight θ K i / totalWeight θ K
    set β : Fin (m + 2) → ℝ := fun i => threshWeight θ L i / totalWeight θ L
    set γ : Fin (m + 2) → ℝ := fun i => min (α i) (β i)
    set r : ℝ := 1 - ∑ i, γ i
    set pK : Fin (m + 2) → (Fin (m + 2) → ℝ) :=
      fun i => insertCoord i (coordMid K i) (selector θ (projSectionCC K i))
    set pL : Fin (m + 2) → (Fin (m + 2) → ℝ) :=
      fun i => insertCoord i (coordMid L i) (selector θ (projSectionCC L i))
    have hpK_mem : ∀ i, pK i ∈ K.carrier := by
      intro i
      have hmem := selector_mem hθ0 hθ1 (m := m + 1) (by omega) (projSectionCC K i)
      rcases hmem with ⟨x, hxsec, hxrem⟩
      have hins : pK i = x := by
        dsimp only [pK, insertCoord]; rw [← hxrem, ← hxsec.2]
        exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) i x
      rw [hins]; exact hxsec.1
    have hpL_mem : ∀ i, pL i ∈ L.carrier := by
      intro i
      have hmem := selector_mem hθ0 hθ1 (m := m + 1) (by omega) (projSectionCC L i)
      rcases hmem with ⟨x, hxsec, hxrem⟩
      have hins : pL i = x := by
        dsimp only [pL, insertCoord]; rw [← hxrem, ← hxsec.2]
        exact Fin.insertNth_self_removeNth (α := fun _ => ℝ) i x
      rw [hins]; exact hxsec.1
    have hsumα : ∑ i, α i = 1 := by
      simp only [α, ← Finset.sum_div]; exact div_self hZK
    have hsumβ : ∑ i, β i = 1 := by
      simp only [β, ← Finset.sum_div]; exact div_self hZL
    -- Apply Lemma 5.1 (normalized weight variation)
    obtain ⟨hr0, hr1, hrE⟩ := normalized_weight_variation
      (threshWeight θ K) (threshWeight θ L)
      (threshWeight_nonneg θ K) (threshWeight_nonneg θ L) hZKpos hZLpos
    -- Bound E = ∑ |v_i(K) - v_i(L)| ≤ 2(1 + θ)(m + 2)δ
    have hE : ∑ i : Fin (m + 2), |threshWeight θ K i - threshWeight θ L i| ≤
        2 * (1 + θ) * (m + 2 : ℕ) * δ := by
      calc
        ∑ i : Fin (m + 2), |threshWeight θ K i - threshWeight θ L i|
            ≤ ∑ _i : Fin (m + 2), 2 * (1 + θ) * δ :=
              Finset.sum_le_sum fun i _ => threshWeight_dist_le (le_of_lt hθ0) K L i
        _ = (m + 2 : ℕ) * (2 * (1 + θ) * δ) := by simp
        _ = 2 * (1 + θ) * (m + 2 : ℕ) * δ := by ring
    -- Split selector difference (Eq. 6.1)
    have hsplit : selector θ K - selector θ L =
        (∑ i, γ i • (pK i - pL i)) +
        ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i)) := by
      simp only [selector, hZK, hZL, dite_false]
      simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    -- Section 6.2: Common-weight bound (Eq. 6.2)
    have ih := selector_lipschitz hθ0 hθ1 (m := m + 1) (by omega)
    have hcommon :
        ‖∑ i, γ i • (pK i - pL i)‖ ≤ (1 - r) * (1 + 4 / θ) * C_rec θ (m + 1) * δ := by
      have hterm : ∀ i, ‖γ i • (pK i - pL i)‖ ≤ γ i * ((1 + 4 / θ) * C_rec θ (m + 1) * δ) := by
        intro i
        have hγ0 : 0 ≤ γ i :=
          le_min (div_nonneg (threshWeight_nonneg θ K i) (le_of_lt hZKpos))
                 (div_nonneg (threshWeight_nonneg θ L i) (le_of_lt hZLpos))
        by_cases hγpos : 0 < γ i
        · have hvK : 0 < threshWeight θ K i := by
            have hαpos : 0 < α i := lt_of_lt_of_le hγpos (min_le_left _ _)
            exact (div_pos_iff_of_pos_right hZKpos).mp hαpos
          have hvL : 0 < threshWeight θ L i := by
            have hβpos : 0 < β i := lt_of_lt_of_le hγpos (min_le_right _ _)
            exact (div_pos_iff_of_pos_right hZLpos).mp hβpos
          rw [norm_smul, Real.norm_of_nonneg hγ0, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (liftedPoint_dist_le hθ0 hCm1 ih K L i hvK hvL) hγ0
        · have hγeq : γ i = 0 := le_antisymm (not_lt.mp hγpos) hγ0
          simp [hγeq]
      calc
        ‖∑ i, γ i • (pK i - pL i)‖
            ≤ ∑ i, ‖γ i • (pK i - pL i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, γ i * ((1 + 4 / θ) * C_rec θ (m + 1) * δ) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i, γ i) * ((1 + 4 / θ) * C_rec θ (m + 1) * δ) := by rw [← Finset.sum_mul]
        _ = (1 - r) * (1 + 4 / θ) * C_rec θ (m + 1) * δ := by
              have : ∑ i, γ i = 1 - r := by dsimp only [r]; ring
              rw [this]; ring
    -- Section 6.3: Residual-weight bound (Eq. 6.4)
    have hresid :
        ‖(∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i)‖ ≤
          (2 * (1 + θ) / (1 - θ)) * (m + 2 : ℕ) * δ + r * δ := by
      by_cases hr_zero : r = 0
      · have hαeq : ∀ i, α i - γ i = 0 := by
          have hsum : ∑ i, (α i - γ i) = 0 := by
            rw [Finset.sum_sub_distrib, hsumα]; dsimp only [r] at hr_zero; linarith
          have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))), 0 ≤ α i - γ i :=
            fun i _ => sub_nonneg.mpr (min_le_left _ _)
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
        have hβeq : ∀ i, β i - γ i = 0 := by
          have hsum : ∑ i, (β i - γ i) = 0 := by
            rw [Finset.sum_sub_distrib, hsumβ]; dsimp only [r] at hr_zero; linarith
          have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))), 0 ≤ β i - γ i :=
            fun i _ => sub_nonneg.mpr (min_le_right _ _)
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
        simp only [hαeq, hβeq, zero_smul, Finset.sum_const_zero, sub_self, norm_zero, hr_zero,
          zero_mul, add_zero]
        have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
        positivity
      · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        set u : Fin (m + 2) → ℝ := ∑ i, ((α i - γ i) / r) • pK i
        set v : Fin (m + 2) → ℝ := ∑ i, ((β i - γ i) / r) • pL i
        have huK : u ∈ K.carrier := by
          refine K.convex.sum_mem
            (fun i _ => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (le_of_lt hrpos)) ?_
            (fun i _ => hpK_mem i)
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hsumα]
          exact div_self hr_zero
        have hvL : v ∈ L.carrier := by
          refine L.convex.sum_mem
            (fun i _ => div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (le_of_lt hrpos)) ?_
            (fun i _ => hpL_mem i)
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hsumβ]
          exact div_self hr_zero
        have hruv : (∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i) = r • (u - v) := by
          rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
            rw [smul_smul, mul_div_cancel₀ _ hr_zero]
        have hZmax : (1 - θ) * max (infDiam K) (infDiam L) ≤ max (totalWeight θ K) (totalWeight θ L) := by
          rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr (le_of_lt hθ1))]
          exact max_le_max (totalWeight_ge θ K) (totalWeight_ge θ L)
        have hrmindiam : r * min (infDiam K) (infDiam L) ≤
            (2 * (1 + θ) / (1 - θ)) * (m + 2 : ℕ) * δ := by
          have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
          have hmaxpos : 0 < max (totalWeight θ K) (totalWeight θ L) :=
            lt_of_lt_of_le hZKpos (le_max_left _ _)
          have hmin_le : (1 - θ) * min (infDiam K) (infDiam L) ≤
              max (totalWeight θ K) (totalWeight θ L) :=
            le_trans (mul_le_mul_of_nonneg_left
              (le_trans (min_le_left _ _) (le_max_left _ _)) (le_of_lt h1θ)) hZmax
          have hrE' : r * max (totalWeight θ K) (totalWeight θ L) ≤
              2 * (1 + θ) * (m + 2 : ℕ) * δ :=
            le_trans ((le_div_iff₀ hmaxpos).mp hrE) hE
          have hstep : r * ((1 - θ) * min (infDiam K) (infDiam L)) ≤
              2 * (1 + θ) * (m + 2 : ℕ) * δ :=
            le_trans (mul_le_mul_of_nonneg_left hmin_le hr0) hrE'
          have : r * min (infDiam K) (infDiam L) * (1 - θ) ≤
              2 * (1 + θ) * (m + 2 : ℕ) * δ := by linarith
          calc
            r * min (infDiam K) (infDiam L)
                ≤ (2 * (1 + θ) * (m + 2 : ℕ) * δ) / (1 - θ) := (le_div_iff₀ h1θ).mpr this
            _ = (2 * (1 + θ) / (1 - θ)) * (m + 2 : ℕ) * δ := by ring
        have hr0' : 0 ≤ r := by
          change 0 ≤ 1 - ∑ i : Fin (m + 2), γ i
          simpa [γ, α, β] using hr0
        rw [hruv, norm_smul, Real.norm_of_nonneg hr0', ← dist_eq_norm]
        calc
          r * dist u v ≤ r * (min (infDiam K) (infDiam L) + δ) :=
            mul_le_mul_of_nonneg_left (cross_pair_dist_le K L huK hvL) hr0
          _ = r * min (infDiam K) (infDiam L) + r * δ := by ring
          _ ≤ (2 * (1 + θ) / (1 - θ)) * (m + 2 : ℕ) * δ + r * δ :=
            add_le_add_right hrmindiam _
    -- Section 6.4: Combine common + residual and drop `-r((1 + 4/θ)C_{m+1} - 1)δ ≤ 0`
    rw [dist_eq_norm, hsplit]
    have hsum_bound :
        ‖(∑ i, γ i • (pK i - pL i)) +
          ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i))‖ ≤
        (1 - r) * (1 + 4 / θ) * C_rec θ (m + 1) * δ +
          ((2 * (1 + θ) / (1 - θ)) * (m + 2 : ℕ) * δ + r * δ) :=
      le_trans (norm_add_le _ _) (add_le_add hcommon hresid)
    have hdrop : 0 ≤ r * ((1 + 4 / θ) * C_rec θ (m + 1) - 1) * δ := by
      have ha : 1 ≤ 1 + 4 / θ := by
        have : 0 < 4 / θ := div_pos (by norm_num) hθ0
        linarith
      have hge1 : 0 ≤ (1 + 4 / θ) * C_rec θ (m + 1) - 1 := by nlinarith
      exact mul_nonneg (mul_nonneg hr0 hge1) hδ
    simp only [C_rec]
    let C : ℝ := (1 + 4 / θ) * C_rec θ (m + 1)
    let A : ℝ := 2 * (1 + θ) / (1 - θ) * (↑m + 2 : ℝ)
    change ‖(∑ i, γ i • (pK i - pL i)) +
        ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i))‖ ≤ (C + A) * δ
    calc
      ‖(∑ i, γ i • (pK i - pL i)) +
          ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i))‖
          ≤ (1 - r) * C * δ + (A * δ + r * δ) := by
              simpa [C, A, mul_assoc] using hsum_bound
      _ = (C + A) * δ - r * (C - 1) * δ := by ring
      _ ≤ (C + A) * δ := by
          have hdrop' : 0 ≤ r * (C - 1) * δ := by simpa [C] using hdrop
          linarith

/-- Section 8: Euclidean Hausdorff-Lipschitz bound with constant `√m * C_m(θ)`. -/
theorem selector_euclidean_lipschitz {m : ℕ} (hm : 1 ≤ m) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (K L : CompactConvex m) :
    let e := (WithLp.equiv 2 (Fin m → ℝ)).symm
    dist (e (selector θ K)) (e (selector θ L)) ≤
      Real.sqrt m * C_rec θ m * Metric.hausdorffDist (e '' K.carrier) (e '' L.carrier) := by
  intro e
  have hnorm_le_sqrt : ∀ v : Fin m → ℝ, ‖e v‖ ≤ Real.sqrt m * ‖v‖ := by
    intro v
    change ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖ ≤ Real.sqrt m * ‖v‖
    rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin m, ‖v‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2)
      _ = Real.sqrt ((m : ℝ) * ‖v‖ ^ 2) := by simp
      _ = Real.sqrt m * ‖v‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg v)]
  have hnorm_inf_le : ∀ v : Fin m → ℝ, ‖v‖ ≤ ‖e v‖ := by
    intro v
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (e v))]
    intro i
    change ‖v i‖ ≤ ‖(WithLp.equiv 2 (Fin m → ℝ)).symm v‖
    rw [EuclideanSpace.norm_eq]
    calc
      ‖v i‖ = Real.sqrt (‖v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin m, ‖v j‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  have h1 : dist (e (selector θ K)) (e (selector θ L)) ≤
      Real.sqrt m * dist (selector θ K) (selector θ L) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hnorm_le_sqrt (selector θ K - selector θ L)
  have h2 : Metric.hausdorffDist K.carrier L.carrier ≤
      Metric.hausdorffDist (e '' K.carrier) (e '' L.carrier) := by
    have he_cont : Continuous e := by
      simpa [e] using
        ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv).continuous
    refine hausdorffDist_le_of_forall_exists K.isCompact L.isCompact K.nonempty L.nonempty
      Metric.hausdorffDist_nonneg ?_ ?_
    · intro x hx
      obtain ⟨y', hy', hd⟩ :=
        exists_mem_dist_le_hausdorffDist
          (K.isCompact.image he_cont) (L.isCompact.image he_cont)
          (L.nonempty.image e) ⟨x, hx, rfl⟩
      rcases hy' with ⟨y, hy, rfl⟩
      refine ⟨y, hy, le_trans ?_ hd⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact hnorm_inf_le (x - y)
    · intro y hy
      obtain ⟨x', hx', hd⟩ :=
        exists_mem_dist_le_hausdorffDist
          (L.isCompact.image he_cont) (K.isCompact.image he_cont)
          (K.nonempty.image e) ⟨y, hy, rfl⟩
      rw [Metric.hausdorffDist_comm] at hd
      rcases hx' with ⟨x, hx, rfl⟩
      refine ⟨x, hx, le_trans ?_ hd⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact hnorm_inf_le (y - x)
  have hC0 : 0 ≤ C_rec θ m := le_trans zero_le_one (C_rec_ge_one hθ0 hθ1 hm)
  calc
    dist (e (selector θ K)) (e (selector θ L))
        ≤ Real.sqrt m * dist (selector θ K) (selector θ L) := h1
    _ ≤ Real.sqrt m * (C_rec θ m * Metric.hausdorffDist K.carrier L.carrier) :=
          mul_le_mul_of_nonneg_left (selector_lipschitz hθ0 hθ1 hm K L) (Real.sqrt_nonneg m)
    _ ≤ Real.sqrt m * (C_rec θ m * Metric.hausdorffDist (e '' K.carrier) (e '' L.carrier)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC0) (Real.sqrt_nonneg m)
    _ = Real.sqrt m * C_rec θ m * Metric.hausdorffDist (e '' K.carrier) (e '' L.carrier) := by
          ring

end DefinableSelector
