import DefinableSelector.FrameAlignedSetup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DefinableSelector.FrameAlignedTheorem4

End-to-end machine-checked proof of **Theorem 4** (Theorem 11.1 / Appendix J of
`POLYNOMIAL_DEFINABLE_LIPSCHITZ_SELECTION.md`): for every `m ≥ 2` and `Λ ≥ 1`, the
concrete frame-aligned adaptive octave-linear decision-tree selector
`frameAlignedSelector m hm Λ hΛ` satisfies on `𝒦_box(Λ)`:
* **Membership (`theorem_4_frame_aligned_mem` in `FrameAlignedSetup`):**
  `frameAlignedSelector m hm Λ hΛ K ∈ K.carrier` (including ties and degenerate profiles);
* **Lipschitz continuity (`theorem_4_frame_aligned_lipschitz` and `theorem_4_frame_aligned_lipschitz_34`):**
  `eucNorm (S K - S L) ≤ (27 * √m + 6) * δ ≤ 34 * √m * δ` for all `K, L ∈ 𝒦_box(Λ)`
  with `EucHausdorffLe K L δ`, independent of `Λ` and the coordinate width profile;
* **Non-Archimedean real closed field constant (`theorem_4_non_archimedean_constant_le_34_sqrt_m`):**
  `26.84 * √m + 5.62 + 2 / m ≤ 27 * √m + 7 ≤ 34 * √m`.
-/

open Set Finset

namespace DefinableSelector
namespace FrameAligned

open EuclideanGeometry GaussianSteiner RationalDesigns FixedFlagComposite

section HelpersAndTreeEngine

lemma convex_closedEucBall {m : ℕ} (c : Fin m → ℝ) (R : ℝ) :
    Convex ℝ (closedEucBall c R) := by
  intro x hx y hy a b ha hb hab
  change eucNorm ((a • x + b • y) - c) ≤ R
  have hsplit : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - c i = a * x i + b * y i - (a + b) * c i := by rw [hab, one_mul]
      _ = a * (x i - c i) + b * (y i - c i) := by ring
  rw [hsplit]
  calc eucNorm (a • (x - c) + b • (y - c))
      ≤ eucNorm (a • (x - c)) + eucNorm (b • (y - c)) := eucNorm_add_le _ _
    _ = a * eucNorm (x - c) + b * eucNorm (y - c) := by
        rw [eucNorm_smul, eucNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

lemma convex_proj_eq {m : ℕ} (B : Finset (Fin m)) (b : Fin B.card → ℝ) :
    Convex ℝ {x : Fin m → ℝ | projVec B x = b} := by
  intro x hx y hy s t _ _ hst
  simp only [mem_setOf_eq] at hx hy ⊢
  funext j
  simp only [projVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hxj := congrFun hx j
  have hyj := congrFun hy j
  simp only [projVec] at hxj hyj
  rw [hxj, hyj]
  calc s * b j + t * b j = (s + t) * b j := by ring
    _ = b j := by rw [hst, one_mul]

/-- Euclidean-norm backward-induction engine directly on `PolynomialCore.evalTree` over `Fin m → ℝ`. -/
theorem evalTree_eucNorm_lipschitz {Body : Type*} {m : ℕ}
    (chi : List Bool → Body → ℝ) (leaf : List Bool → Body → Fin m → ℝ)
    (Inv : ℕ → List Bool → Body → Body → Prop)
    (C_leaf step_err δ : ℝ) (hδ : 0 ≤ δ) (hstep : 0 ≤ step_err)
    (hchi : ∀ u K, 0 ≤ chi u K ∧ chi u K ≤ 1)
    (hbase : ∀ u K L, Inv 0 u K L → eucNorm (leaf u K - leaf u L) ≤ C_leaf * δ)
    (hind : ∀ rem u K L, Inv (rem + 1) u K L →
      eucNorm (PolynomialCore.evalTree chi leaf (rem + 1) u K -
        PolynomialCore.evalTree chi leaf (rem + 1) u L) ≤ C_leaf * δ ∨
      ((chi u L ≤ chi u K →
         (0 < chi u L → Inv rem (true :: u) K L) ∧
         (chi u L < 1 → Inv rem (false :: u) K L) ∧
         (chi u K - chi u L) *
           eucNorm (PolynomialCore.evalTree chi leaf rem (true :: u) K -
             PolynomialCore.evalTree chi leaf rem (false :: u) K) ≤ step_err * δ) ∧
       (chi u K ≤ chi u L →
         (0 < chi u K → Inv rem (true :: u) L K) ∧
         (chi u K < 1 → Inv rem (false :: u) L K) ∧
         (chi u L - chi u K) *
           eucNorm (PolynomialCore.evalTree chi leaf rem (true :: u) L -
             PolynomialCore.evalTree chi leaf rem (false :: u) L) ≤ step_err * δ))) :
    ∀ (rem : ℕ) (u : List Bool) (K L : Body), Inv rem u K L →
      eucNorm (PolynomialCore.evalTree chi leaf rem u K -
        PolynomialCore.evalTree chi leaf rem u L) ≤ (C_leaf + (rem : ℝ) * step_err) * δ := by
  intro rem
  induction rem with
  | zero =>
    intro u K L hInv
    simpa using hbase u K L hInv
  | succ rem ih =>
    intro u K L hInv
    rcases hind rem u K L hInv with hlarge | ⟨hKL, hLK⟩
    · have hadd : C_leaf * δ ≤ (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by
        have h0 : 0 ≤ ((rem + 1 : ℕ) : ℝ) * step_err * δ := by positivity
        nlinarith
      exact le_trans hlarge hadd
    · have hsplit : ∀ A B : Body, chi u B ≤ chi u A →
          (0 < chi u B → Inv rem (true :: u) A B) →
          (chi u B < 1 → Inv rem (false :: u) A B) →
          (chi u A - chi u B) *
            eucNorm (PolynomialCore.evalTree chi leaf rem (true :: u) A -
              PolynomialCore.evalTree chi leaf rem (false :: u) A) ≤ step_err * δ →
          eucNorm (PolynomialCore.evalTree chi leaf (rem + 1) u A -
            PolynomialCore.evalTree chi leaf (rem + 1) u B) ≤
            (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by
        intro A B hBA hT hF hcross
        set wA := chi u A
        set wB := chi u B
        set T_A := PolynomialCore.evalTree chi leaf rem (true :: u) A
        set F_A := PolynomialCore.evalTree chi leaf rem (false :: u) A
        set T_B := PolynomialCore.evalTree chi leaf rem (true :: u) B
        set F_B := PolynomialCore.evalTree chi leaf rem (false :: u) B
        have hwB0 : 0 ≤ wB := (hchi u B).1
        have hwB1 : wB ≤ 1 := (hchi u B).2
        have hdiff_eq : PolynomialCore.evalTree chi leaf (rem + 1) u A -
            PolynomialCore.evalTree chi leaf (rem + 1) u B =
            wB • (T_A - T_B) + (1 - wB) • (F_A - F_B) + (wA - wB) • (T_A - F_A) := by
          dsimp only [PolynomialCore.evalTree, wA, wB, T_A, F_A, T_B, F_B]
          module
        have htermT : eucNorm (wB • (T_A - T_B)) ≤ wB * ((C_leaf + (rem : ℝ) * step_err) * δ) := by
          rw [eucNorm_smul, abs_of_nonneg hwB0]
          by_cases h0 : wB = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (ih (true :: u) A B (hT (lt_of_le_of_ne hwB0 (Ne.symm h0)))) hwB0
        have htermF : eucNorm ((1 - wB) • (F_A - F_B)) ≤
            (1 - wB) * ((C_leaf + (rem : ℝ) * step_err) * δ) := by
          rw [eucNorm_smul, abs_of_nonneg (sub_nonneg.mpr hwB1)]
          by_cases h1 : wB = 1
          · simp [h1]
          · exact mul_le_mul_of_nonneg_left
              (ih (false :: u) A B (hF (lt_of_le_of_ne hwB1 h1))) (sub_nonneg.mpr hwB1)
        have htermC : eucNorm ((wA - wB) • (T_A - F_A)) ≤ step_err * δ := by
          rw [eucNorm_smul, abs_of_nonneg (sub_nonneg.mpr hBA)]
          exact hcross
        calc eucNorm (PolynomialCore.evalTree chi leaf (rem + 1) u A -
              PolynomialCore.evalTree chi leaf (rem + 1) u B)
            = eucNorm (wB • (T_A - T_B) + (1 - wB) • (F_A - F_B) + (wA - wB) • (T_A - F_A)) := by
              rw [hdiff_eq]
          _ ≤ eucNorm (wB • (T_A - T_B) + (1 - wB) • (F_A - F_B)) +
              eucNorm ((wA - wB) • (T_A - F_A)) := eucNorm_add_le _ _
          _ ≤ (eucNorm (wB • (T_A - T_B)) + eucNorm ((1 - wB) • (F_A - F_B))) +
              eucNorm ((wA - wB) • (T_A - F_A)) := add_le_add_right (eucNorm_add_le _ _) _
          _ ≤ (wB * ((C_leaf + (rem : ℝ) * step_err) * δ) +
               (1 - wB) * ((C_leaf + (rem : ℝ) * step_err) * δ)) + step_err * δ :=
              add_le_add (add_le_add htermT htermF) htermC
          _ = (C_leaf + ((rem + 1 : ℕ) : ℝ) * step_err) * δ := by push_cast; ring
      rcases le_total (chi u L) (chi u K) with h | h
      · obtain ⟨hT, hF, hcross⟩ := hKL h
        exact hsplit K L h hT hF hcross
      · obtain ⟨hT, hF, hcross⟩ := hLK h
        rw [eucNorm_sub_rev]
        exact hsplit L K h hT hF hcross

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he := exp_one_le_279_div_100
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) h1
  rwa [Real.log_exp] at hlog

lemma octaveChi_mono_ratio (A : ℝ) (hA : 0 < A) (J : ℕ) {hiL loL hiK loK : ℝ}
    (hloL : 0 < loL) (hloK : 0 < loK) (hq : hiL / loL ≤ hiK / loK) :
    PolynomialCore.octaveChi A J hiL loL ≤ PolynomialCore.octaveChi A J hiK loK := by
  unfold PolynomialCore.octaveChi
  rw [if_neg (not_le.mpr hloL), if_neg (not_le.mpr hloK)]
  refine Finset.sum_le_sum fun r _ => ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg J))
  exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right hq _) (by positivity)))

/-- **Octave ramp logarithmic difference bound (Appendix J.3(f)):**
at most `log_2(q_K / q_L) + 2` ramps meet `[q_L, q_K]`, so
`octaveChi A J hiK loK - octaveChi A J hiL loL ≤ (log(q_K / q_L) / log 2 + 2) / J`. -/
theorem octaveChi_sub_le_log (A : ℝ) (hA : 0 < A) (J : ℕ) (_hJ : 1 ≤ J)
    {hiL loL hiK loK : ℝ} (hloL : 0 < loL) (hloK : 0 < loK)
    (hqL_pos : 0 < hiL / loL) (hq_le : hiL / loL ≤ hiK / loK) :
    PolynomialCore.octaveChi A J hiK loK - PolynomialCore.octaveChi A J hiL loL ≤
      (Real.log ((hiK / loK) / (hiL / loL)) / Real.log 2 + 2) / (J : ℝ) := by
  classical
  set qK := hiK / loK
  set qL := hiL / loL
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
  have hrat_ge1 : 1 ≤ qK / qL := (one_le_div hqL_pos).mpr hq_le
  have hlog_nn : 0 ≤ Real.log (qK / qL) := Real.log_nonneg hrat_ge1
  unfold PolynomialCore.octaveChi
  rw [if_neg (not_le.mpr hloK), if_neg (not_le.mpr hloL)]
  let f : ℕ → ℝ := fun r =>
    min 1 (max 0 ((qK - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) -
    min 1 (max 0 ((qL - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))
  have hsum_eq :
      (∑ r ∈ Finset.range J, (1 / (J : ℝ)) * min 1 (max 0 ((qK - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))) -
      (∑ r ∈ Finset.range J, (1 / (J : ℝ)) * min 1 (max 0 ((qL - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r)))) =
      (1 / (J : ℝ)) * ∑ r ∈ Finset.range J, f r := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by dsimp [f]; ring
  rw [hsum_eq, one_div_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg J)
  let act := (Finset.range J).filter fun r : ℕ => A * (2 : ℝ) ^ r < qK ∧ qL < 2 * (A * (2 : ℝ) ^ r)
  have hact_eq : ∑ r ∈ Finset.range J, f r = ∑ r ∈ act, f r := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J)
      (fun r : ℕ => A * (2 : ℝ) ^ r < qK ∧ qL < 2 * (A * (2 : ℝ) ^ r))]
    have h0 : ∑ r ∈ (Finset.range J).filter
        (fun r : ℕ => ¬(A * (2 : ℝ) ^ r < qK ∧ qL < 2 * (A * (2 : ℝ) ^ r))), f r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hnot := (Finset.mem_filter.mp hr).2
      rw [not_and_or] at hnot
      dsimp [f]
      rcases hnot with h1 | h2
      · have hleK : qK ≤ A * (2 : ℝ) ^ r := le_of_not_gt h1
        have hleL : qL ≤ A * (2 : ℝ) ^ r := le_trans hq_le hleK
        have h1' : (qK - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have h2' : (qL - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        simp [max_eq_left h1', max_eq_left h2']
      · have hgeL : 2 * (A * (2 : ℝ) ^ r) ≤ qL := le_of_not_gt h2
        have hgeK : 2 * (A * (2 : ℝ) ^ r) ≤ qK := le_trans hgeL hq_le
        have h1' : 1 ≤ (qK - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2' : 1 ≤ (qL - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        simp [le_trans zero_le_one h1', h1', le_trans zero_le_one h2', h2']
    change (∑ r ∈ act, f r) + _ = ∑ r ∈ act, f r
    rw [h0, add_zero]
  rw [hact_eq]
  have hf_le1 : ∀ r, f r ≤ 1 := fun r => by
    dsimp [f]
    have h1 : min 1 (max 0 ((qK - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ min 1 (max 0 ((qL - A * (2 : ℝ) ^ r) / (A * (2 : ℝ) ^ r))) :=
      le_min zero_le_one (le_max_left _ _)
    linarith
  by_cases hne : act.Nonempty
  · set r_min := act.min' hne
    set r_max := act.max' hne
    have hr_min_mem : r_min ∈ act := Finset.min'_mem act hne
    have hr_max_mem : r_max ∈ act := Finset.max'_mem act hne
    have hr_le : r_min ≤ r_max := Finset.min'_le act r_max hr_max_mem
    have hsub_icc : act ⊆ Finset.Icc r_min r_max := fun r hr =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le act r hr, Finset.le_max' act r hr⟩
    have hcard_le : act.card ≤ r_max - r_min + 1 := by
      have h1 := Finset.card_le_card hsub_icc
      rw [Nat.card_Icc] at h1
      omega
    have hmin_prop := (Finset.mem_filter.mp hr_min_mem).2
    have hmax_prop := (Finset.mem_filter.mp hr_max_mem).2
    have hpow_lt : (2 : ℝ) ^ (r_max - r_min) < 2 * (qK / qL) := by
      have hpow_eq : A * (2 : ℝ) ^ r_max = (A * (2 : ℝ) ^ r_min) * (2 : ℝ) ^ (r_max - r_min) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hr_le]
      have h1 : (A * (2 : ℝ) ^ r_min) * (2 : ℝ) ^ (r_max - r_min) < qK := hpow_eq ▸ hmax_prop.1
      have h2 : qL / 2 < A * (2 : ℝ) ^ r_min := by linarith [hmin_prop.2]
      have h3 : (qL / 2) * (2 : ℝ) ^ (r_max - r_min) < qK :=
        lt_trans (mul_lt_mul_of_pos_right h2 (by positivity)) h1
      have h4 : (2 : ℝ) ^ (r_max - r_min) * qL < 2 * qK := by linarith
      calc (2 : ℝ) ^ (r_max - r_min) < (2 * qK) / qL := (lt_div_iff₀ hqL_pos).mpr h4
        _ = 2 * (qK / qL) := by ring
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog_lt
    have hdiff_lt : ((r_max - r_min : ℕ) : ℝ) < Real.log (qK / qL) / Real.log 2 + 1 := by
      have h1 : ((r_max - r_min : ℕ) : ℝ) * Real.log 2 < (Real.log (qK / qL) / Real.log 2 + 1) * Real.log 2 := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hlog2_pos.ne']; linarith
      exact lt_of_mul_lt_mul_right h1 hlog2_pos.le
    calc ∑ r ∈ act, f r ≤ ∑ _r ∈ act, (1 : ℝ) := Finset.sum_le_sum fun r _ => hf_le1 r
      _ = (act.card : ℝ) := by simp
      _ ≤ ((r_max - r_min : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      _ ≤ Real.log (qK / qL) / Real.log 2 + 2 := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

/-- Coordinate-subset diameter bound `EucDiamLe (projCC B J) (2 * √m * h_K(start))`. -/
lemma eucDiamLe_projCC_of_tail {m : ℕ} {K J : CompactConvex m} (hsub : J.carrier ⊆ K.carrier)
    {start : ℕ} (hstart : start < m) {B : Finset (Fin m)} (hB : B ⊆ tailSet K start) :
    EucDiamLe (projCC B J) (2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hsq : eucNormSq (projVec B x - projVec B y) ≤
      (2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩) ^ 2 := by
    have hdiff : projVec B x - projVec B y = projVec B (x - y) := rfl
    rw [hdiff, eucNormSq_projVec]
    calc ∑ i ∈ B, (x i - y i) ^ 2
        ≤ ∑ _i ∈ B, (2 * sortedHalfWidth K ⟨start, hstart⟩) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := abs_sub_le_two_halfWidth K i (hsub hx) (hsub hy)
          have hrank := (tailSet_mem_iff K start i).mp (hB hi)
          have hanti : halfWidth K i ≤ sortedHalfWidth K ⟨start, hstart⟩ := by
            have := sortedHalfWidth_antitone K (show (⟨start, hstart⟩ : Fin m) ≤ (sortedOrder K).symm i from hrank)
            simpa [sortedHalfWidth] using this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ = (B.card : ℝ) * (2 * sortedHalfWidth K ⟨start, hstart⟩) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (2 * sortedHalfWidth K ⟨start, hstart⟩) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have : B.card ≤ m := by
            simpa using Finset.card_le_univ B
          exact_mod_cast this
      _ = (2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  rw [eucNorm, ← Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m))
    (sortedHalfWidth_nonneg K _))]
  exact Real.sqrt_le_sqrt hsq

/-- Tail circumradius around `coordMid K`: `‖P_F(x - coordMid K)‖ ≤ √|F| * h_K(c)`. -/
lemma tail_circ_of_rank {m : ℕ} {K J : CompactConvex m} (hsub : J.carrier ⊆ K.carrier)
    {c : ℕ} (hc : c < m) {F : Finset (Fin m)} (hF : F ⊆ tailSet K c) :
    ∀ x ∈ J.carrier, eucNorm (projVec F (x - coordMid K)) ≤
      Real.sqrt F.card * sortedHalfWidth K ⟨c, hc⟩ := by
  intro x hx
  have hsq : eucNormSq (projVec F (x - coordMid K)) ≤
      (Real.sqrt F.card * sortedHalfWidth K ⟨c, hc⟩) ^ 2 := by
    rw [eucNormSq_projVec]
    calc ∑ i ∈ F, (x i - coordMid K i) ^ 2
        ≤ ∑ _i ∈ F, (sortedHalfWidth K ⟨c, hc⟩) ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := abs_sub_coordMid_le_halfWidth K i (hsub hx)
          have hrank := (tailSet_mem_iff K c i).mp (hF hi)
          have hanti : halfWidth K i ≤ sortedHalfWidth K ⟨c, hc⟩ := by
            have := sortedHalfWidth_antitone K (show (⟨c, hc⟩ : Fin m) ≤ (sortedOrder K).symm i from hrank)
            simpa [sortedHalfWidth] using this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans h1 hanti) 2
      _ = (F.card : ℝ) * (sortedHalfWidth K ⟨c, hc⟩) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt F.card * sortedHalfWidth K ⟨c, hc⟩) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [eucNorm, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (sortedHalfWidth_nonneg K _))]
  exact Real.sqrt_le_sqrt hsq

/-- Unified design-error bound: whenever `h_K(start) ≤ M_max * (5 * B_max + 1) * S` (`0 ≤ S`),
any block `B ⊆ tailSet K start` on any sub-body `J ⊆ K` has quadrature error `≤ S / (2 * m)`. -/
lemma design_err_of_scale {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K J : CompactConvex m} (hsub : J.carrier ⊆ K.carrier)
    {start : ℕ} (hstart : start < m) {B : Finset (Fin m)} (hB : 1 ≤ B.card)
    (hB_tail : B ⊆ tailSet K start) {S : ℝ} (hS : 0 ≤ S)
    (hscale : sortedHalfWidth K ⟨start, hstart⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * S) :
    eucNorm ((chosenDesign m hm Λ hΛ B.card hB).eval (projCC B J) -
      steinerPoint (projCC B J)) ≤ S / (2 * (m : ℝ)) := by
  have hdiam := eucDiamLe_projCC_of_tail hsub hstart hB_tail
  have hquad := (chosenDesign m hm Λ hΛ B.card hB).eval_sub_steinerPoint_le (projCC B J)
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) (sortedHalfWidth_nonneg K _)) hdiam
  have hB_le_m : (B.card : ℝ) ≤ (m : ℝ) := by
    have : B.card ≤ m := by simpa using Finset.card_le_univ B
    exact_mod_cast this
  have htol := designTol_le_quad hm Λ
  have htol0 : 0 ≤ designTol m hm Λ := (designTol_pos hm hΛ).le
  set D_fac : ℝ := 2 * Real.sqrt m * M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1)
  have hD_nn : 0 ≤ D_fac := by
    have hM := one_le_M_max hm hΛ
    have hB0 : (0 : ℝ) ≤ (B_max m hm Λ : ℝ) := Nat.cast_nonneg _
    positivity
  have hdiam_le : 2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩ ≤ D_fac * S := by
    calc 2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩
        ≤ 2 * Real.sqrt m * (M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * S) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = D_fac * S := by dsimp [D_fac]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  calc eucNorm ((chosenDesign m hm Λ hΛ B.card hB).eval (projCC B J) - steinerPoint (projCC B J))
      ≤ 2 * (B.card : ℝ) * designTol m hm Λ * (2 * Real.sqrt m * sortedHalfWidth K ⟨start, hstart⟩) := hquad
    _ ≤ 2 * (m : ℝ) * designTol m hm Λ * (D_fac * S) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_m (by norm_num)) htol0)
          hdiam_le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) (sortedHalfWidth_nonneg K _))
          (by positivity)
    _ ≤ 2 * (m : ℝ) * (1 / (4 * (m : ℝ) ^ 2 * (D_fac + 1))) * (D_fac * S) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htol (by positivity)) (by positivity)
    _ = (D_fac / (D_fac + 1)) * (S / (2 * (m : ℝ))) := by
        have hden : D_fac + 1 ≠ 0 := by linarith
        field_simp [hm_pos.ne', hden]; ring
    _ ≤ 1 * (S / (2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by linarith)) (by positivity)
    _ = S / (2 * (m : ℝ)) := one_mul _

/-- All points of `prefixSlice u K` share identical prefix coordinates outside `tailSet K start`. -/
lemma prefixSlice_eq_outside_tail {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {u : List Bool} (hu : u.length < m) {K : CompactConvex m}
    (hKbox : InBoxClass m Λ K) (hval : PaddedValid Λ u K)
    {x y : Fin m → ℝ} (hx : x ∈ (prefixSlice hm hΛ u K).carrier)
    (hy : y ∈ (prefixSlice hm hΛ u K).carrier) :
    projVec (Finset.univ \ tailSet K (pathState m Λ u).start) (x - y) = 0 := by
  have hpref_self : SmallPrefixCuts Λ 0 u K K := fun b _ =>
    ⟨fun hhi => ⟨by linarith [sortedHalfWidth_nonneg K ⟨b.hi, hhi⟩],
      by linarith [sortedHalfWidth_nonneg K ⟨b.hi, hhi⟩]⟩, rfl⟩
  have hprop := prefix_slice_prop hm hΛ le_rfl hu hKbox hKbox (EucHausdorffLe.refl K le_rfl)
    hval hval hpref_self
  have h0 := hprop.2 x hx y hy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h0
  exact eucNormSq_eq_zero.mp (le_antisymm h0 (eucNormSq_nonneg _))

/-- Subtree points under `u` lie in `prefixSlice u K`, and on `true :: u` also fix block
`E = rankBlock K (start, u.length + 1)` to `(chosenDesign E.card _).eval (projCC E K_u)`. -/
lemma evalTree_in_prefixSlice {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {rem : ℕ} {u : List Bool} (hlen : rem + u.length = m - 1)
    {K : CompactConvex m} (hKbox : InBoxClass m Λ K) (hval : PaddedValid Λ u K) :
    PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem u K ∈
      (prefixSlice hm hΛ u K).carrier := by
  refine PolynomialCore.adaptive_decision_tree_mem (cutWeight m hm Λ) (leafSelector m hm Λ hΛ)
    (prefixSlice hm hΛ u K).carrier (prefixSlice hm hΛ u K).convex K
    (fun v => cutWeight_bounds hm Λ v K) rem u ?_
  intro C hreach
  exact (leaf_under_u_props hm hΛ hlen hKbox hval hreach).1

lemma evalTree_true_proj_block {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {rem : ℕ} {u : List Bool} (hlen : rem + (u.length + 1) = m - 1)
    {K : CompactConvex m} (hKbox : InBoxClass m Λ K) (hvalT : PaddedValid Λ (true :: u) K)
    (hE : 1 ≤ (rankBlock K ((parsePath u).2, u.length + 1)).card) :
    let E := rankBlock K ((parsePath u).2, u.length + 1)
    PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K ∈
      (prefixSlice hm hΛ u K).carrier ∧
    projVec E (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K) =
      (chosenDesign m hm Λ hΛ E.card hE).eval (projCC E (prefixSlice hm hΛ u K)) := by
  set E := rankBlock K ((parsePath u).2, u.length + 1)
  set qE := (chosenDesign m hm Λ hΛ E.card hE).eval (projCC E (prefixSlice hm hΛ u K))
  set S : Set (Fin m → ℝ) := (prefixSlice hm hΛ u K).carrier ∩ {x | projVec E x = qE}
  have hS_conv : Convex ℝ S := (prefixSlice hm hΛ u K).convex.inter (convex_proj_eq E qE)
  suffices hmem : PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K ∈ S by
    exact hmem
  refine PolynomialCore.adaptive_decision_tree_mem (cutWeight m hm Λ) (leafSelector m hm Λ hΛ)
    S hS_conv K (fun v => cutWeight_bounds hm Λ v K) rem (true :: u) ?_
  intro C hreach
  have hreach_u : PolynomialCore.LeafReachable (cutWeight m hm Λ) (rem + 1) u K C ∨
      ∃ suff : List Bool, suff.length = rem ∧ C = suff ++ (true :: u) :=
    Or.inr (leafReachable_exists_suffix hm Λ K rem (true :: u) C hreach)
  obtain ⟨hvalC, hClen⟩ := leafReachable_paddedValid hm hΛ K rem (true :: u) C hvalT hreach
  have hC_m : C.length = m - 1 := by simp only [List.length_cons] at hClen; omega
  obtain ⟨hadmC, hmultiC⟩ := leaf_admissible_and_inMultiLevel hm hΛ hC_m hKbox hvalC
  -- Use `leaf_under_u_props` on `true :: u`! Notice `prefixSlice (true :: u) K` slices `prefixSlice u K` by `E`!
  have hpropsT := leaf_under_u_props hm hΛ (by simp only [List.length_cons]; omega : rem + (true :: u).length = m - 1)
    hKbox hvalT hreach
  have hmemT : leafSelector m hm Λ hΛ C K ∈ (prefixSlice hm hΛ (true :: u) K).carrier := hpropsT.1
  -- Show `prefixSlice (true :: u) K = sliceBlocks D [E] (prefixSlice u K)` via `sliceBlocks_append_admissible`!
  have hprefT : prefixBlocks (true :: u) K = prefixBlocks u K ++ [E] := by
    unfold prefixBlocks; simp [parsePath, E]
  obtain ⟨suff, hsuff_len, hC_eq⟩ := leafReachable_exists_suffix hm Λ K rem (true :: u) C hreach
  have hclosed_append : ∀ (v t : List Bool), ∃ ex : List ClosedBlockInfo,
      (pathState m Λ (t ++ v)).closed = (pathState m Λ v).closed ++ ex := by
    intro v t
    induction t with
    | nil => exact ⟨[], by simp⟩
    | cons b t iht =>
      obtain ⟨ex, hex⟩ := iht
      cases b
      · exact ⟨ex, by simpa [pathState] using hex⟩
      · refine ⟨ex ++ [⟨(pathState m Λ (t ++ v)).start, (t ++ v).length + 1,
          curLam1 Λ (pathState m Λ (t ++ v)) (t ++ v).length,
          curLamR Λ (pathState m Λ (t ++ v)) (t ++ v).length,
          curGam1 m Λ (pathState m Λ (t ++ v)) (t ++ v).length,
          (pathState m Λ (t ++ v)).curProd, (pathState m Λ (t ++ v)).cumMu,
          threshAOf m Λ (pathState m Λ (t ++ v)) (t ++ v).length⟩], ?_⟩
        simp only [List.cons_append, pathState, ↓reduceIte, hex, List.append_assoc]
  obtain ⟨extra', hextra'⟩ := hclosed_append (true :: u) suff
  rw [← hC_eq] at hextra'
  let prefSpecs := (pathState m Λ u).closed.map (blockSpecOfInfo Λ K)
  let prefTSpecs := (pathState m Λ (true :: u)).closed.map (blockSpecOfInfo Λ K)
  let suffTSpecs := (extra' ++ [(⟨(pathState m Λ C).start, m,
    curLam1 Λ (pathState m Λ C) (m - 1), curLamR Λ (pathState m Λ C) (m - 1),
    curGam1 m Λ (pathState m Λ C) (m - 1), (pathState m Λ C).curProd,
    (pathState m Λ C).cumMu, threshAOf m Λ (pathState m Λ C) (m - 1)⟩ : ClosedBlockInfo)]).map
      (blockSpecOfInfo Λ K)
  have hspecs_splitT : specsOfLeaf Λ C K = prefTSpecs ++ suffTSpecs := by
    unfold specsOfLeaf leafBlocks; dsimp only
    rw [hextra', List.append_assoc, List.map_append]
  have hprefB : prefSpecs.map BlockSpec.B = prefixBlocks u K := by
    dsimp [prefSpecs, prefixBlocks, blockSpecOfInfo]
    rw [List.map_map, ← (pathState_parsePath m Λ u).1, List.map_map]; rfl
  let blkE : ClosedBlockInfo := ⟨(pathState m Λ u).start, u.length + 1,
    curLam1 Λ (pathState m Λ u) u.length, curLamR Λ (pathState m Λ u) u.length,
    curGam1 m Λ (pathState m Λ u) u.length, (pathState m Λ u).curProd,
    (pathState m Λ u).cumMu, threshAOf m Λ (pathState m Λ u) u.length⟩
  have hblk_E : prefTSpecs = prefSpecs ++ [blockSpecOfInfo Λ K blkE] := by
    dsimp [prefTSpecs, prefSpecs, blkE]; simp [pathState]
  have hE_eq : (blockSpecOfInfo Λ K blkE).B = E := by
    simp [blockSpecOfInfo, blkE, E, (pathState_parsePath m Λ u).2]
  rw [hspecs_splitT, hblk_E, List.append_assoc] at hadmC hmultiC
  -- Walk `prefSpecs` to verify the slice along `E` is nonempty!
  have hstep_congr : ∀ (L₁ L₂ : List (Finset (Fin m))) (M : CompactConvex m) (B : Finset (Fin m))
      (hB : 1 ≤ B.card)
      (hne1 : ((sliceBlocks (chosenDesign m hm Λ hΛ) L₁ M).carrier ∩
        {x | projVec B x = (chosenDesign m hm Λ hΛ B.card hB).eval
          (projCC B (sliceBlocks (chosenDesign m hm Λ hΛ) L₁ M))}).Nonempty),
      L₁ = L₂ →
      sliceBlocks (chosenDesign m hm Λ hΛ) (L₁ ++ [B]) M =
        sliceCC B ((chosenDesign m hm Λ hΛ B.card hB).eval
          (projCC B (sliceBlocks (chosenDesign m hm Λ hΛ) L₁ M)))
          (sliceBlocks (chosenDesign m hm Λ hΛ) L₁ M) hne1 →
      ∃ hne2 : ((sliceBlocks (chosenDesign m hm Λ hΛ) L₂ M).carrier ∩
        {x | projVec B x = (chosenDesign m hm Λ hΛ B.card hB).eval
          (projCC B (sliceBlocks (chosenDesign m hm Λ hΛ) L₂ M))}).Nonempty,
        sliceBlocks (chosenDesign m hm Λ hΛ) (L₂ ++ [B]) M =
          sliceCC B ((chosenDesign m hm Λ hΛ B.card hB).eval
            (projCC B (sliceBlocks (chosenDesign m hm Λ hΛ) L₂ M)))
            (sliceBlocks (chosenDesign m hm Λ hΛ) L₂ M) hne2 := by
    rintro L _ M B hB hne1 rfl heq; exact ⟨hne1, heq⟩
  have hstep_walk : ∀ (n : ℕ) (N : Finset (Fin m)) (p q : List (BlockSpec m)) (M : CompactConvex m),
      p.length = n →
      AdmissibleSpecs m (designTol m hm Λ) (p ++ q) →
      InMultiLevel N (p ++ q) M →
      ∀ s0 qs, q = s0 :: qs →
        ∃ hB0 : 1 ≤ s0.B.card,
          ∃ hne0 : ((sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B) M).carrier ∩
            {x | projVec s0.B x = (chosenDesign m hm Λ hΛ s0.B.card hB0).eval
              (projCC s0.B (sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B) M))}).Nonempty,
            sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B ++ [s0.B]) M =
              sliceCC s0.B ((chosenDesign m hm Λ hΛ s0.B.card hB0).eval
                (projCC s0.B (sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B) M)))
                (sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B) M) hne0 := by
    intro n
    induction n with
    | zero =>
      intro N p q M hp ha hm' s0 qs hq
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero hp
      subst hp0; subst hq
      obtain ⟨_, hne0, _⟩ := sliceBlocks_step_mem (chosenDesign m hm Λ hΛ) ha hm'
      have hBne0 : s0.B.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one ha.1)
      exact ⟨ha.1, hne0, by simp [sliceBlocks, dif_pos hBne0, dif_pos hne0]⟩
    | succ n ihn =>
      intro N p q M hp ha hm' s0 qs hq
      cases p with
      | nil => simp at hp
      | cons sp pr =>
        subst hq
        obtain ⟨_, hne, hM'⟩ := sliceBlocks_step_mem (chosenDesign m hm Λ hΛ) ha hm'
        have hBne : sp.B.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one ha.1)
        set μ0 := fDepth sp.B.card sp.Λ / (3 * sp.Λ)
        have ha' : AdmissibleSpecs m (designTol m hm Λ)
            (inheritSpecs μ0 pr ++ inheritSpecs μ0 (s0 :: qs)) := by
          have h1 : AdmissibleSpecs m (designTol m hm Λ) (inheritSpecs μ0 (pr ++ (s0 :: qs))) :=
            admissibleSpecs_tail ha
          rwa [show inheritSpecs μ0 (pr ++ (s0 :: qs)) =
            inheritSpecs μ0 pr ++ inheritSpecs μ0 (s0 :: qs) from List.map_append _ pr (s0 :: qs)] at h1
        have hm'' : InMultiLevel (N \ sp.B) (inheritSpecs μ0 pr ++ inheritSpecs μ0 (s0 :: qs))
            (sliceCC sp.B ((chosenDesign m hm Λ hΛ sp.B.card ha.1).eval (projCC sp.B M)) M hne) := by
          have h1 : InMultiLevel (N \ sp.B) (inheritSpecs μ0 (pr ++ (s0 :: qs)))
              (sliceCC sp.B ((chosenDesign m hm Λ hΛ sp.B.card ha.1).eval (projCC sp.B M)) M hne) := hM'
          rwa [show inheritSpecs μ0 (pr ++ (s0 :: qs)) =
            inheritSpecs μ0 pr ++ inheritSpecs μ0 (s0 :: qs) from List.map_append _ pr (s0 :: qs)] at h1
        have hlen_pr : (inheritSpecs μ0 pr).length = n := by
          simp only [inheritSpecs, List.length_map]; simp only [List.length_cons] at hp; omega
        obtain ⟨hB0, hne0, heq0⟩ := ihn (N \ sp.B) (inheritSpecs μ0 pr) (inheritSpecs μ0 (s0 :: qs)) _
          hlen_pr ha' hm'' ⟨s0.B, μ0 * s0.r, s0.R, s0.Λ / μ0, μ0 * s0.γ⟩ (inheritSpecs μ0 qs) rfl
        obtain ⟨hne0', heq0'⟩ := hstep_congr _ _ _ s0.B hB0 hne0 (inheritSpecs_blocks μ0 pr) heq0
        refine ⟨hB0, ?_, ?_⟩
        · simpa only [List.map_cons, sliceBlocks, dif_pos ha.1, dif_pos hne] using hne0'
        · simpa only [List.map_cons, List.cons_append, sliceBlocks, dif_pos ha.1, dif_pos hne] using heq0'
  obtain ⟨hB0, hne0, heqE⟩ := hstep_walk prefSpecs.length Finset.univ prefSpecs
    (blockSpecOfInfo Λ K blkE :: suffTSpecs) K rfl hadmC hmultiC (blockSpecOfInfo Λ K blkE) suffTSpecs rfl
  obtain ⟨hne0', heqE0⟩ := hstep_congr _ _ K (blockSpecOfInfo Λ K blkE).B hB0 hne0 hprefB heqE
  have haux_E : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card)
      (hne1 : ((prefixSlice hm hΛ u K).carrier ∩
        {x | projVec B₁ x = (chosenDesign m hm Λ hΛ B₁.card h1).eval
          (projCC B₁ (prefixSlice hm hΛ u K))}).Nonempty),
      B₁ = B₂ →
      sliceBlocks (chosenDesign m hm Λ hΛ) (prefixBlocks u K ++ [B₁]) K =
        sliceCC B₁ ((chosenDesign m hm Λ hΛ B₁.card h1).eval (projCC B₁ (prefixSlice hm hΛ u K)))
          (prefixSlice hm hΛ u K) hne1 →
      ∃ hne2 : ((prefixSlice hm hΛ u K).carrier ∩
        {x | projVec B₂ x = (chosenDesign m hm Λ hΛ B₂.card h2).eval
          (projCC B₂ (prefixSlice hm hΛ u K))}).Nonempty,
        sliceBlocks (chosenDesign m hm Λ hΛ) (prefixBlocks u K ++ [B₂]) K =
          sliceCC B₂ ((chosenDesign m hm Λ hΛ B₂.card h2).eval (projCC B₂ (prefixSlice hm hΛ u K)))
            (prefixSlice hm hΛ u K) hne2 := by
    rintro B _ h1 h2 hne1 rfl heq; exact ⟨hne1, heq⟩
  obtain ⟨hneE, heqE'⟩ := haux_E (blockSpecOfInfo Λ K blkE).B E hB0 hE hne0' hE_eq heqE0
  have hslice_eq : prefixSlice hm hΛ (true :: u) K =
      sliceCC E qE (prefixSlice hm hΛ u K) hneE := by
    unfold prefixSlice
    rw [hprefT]
    exact heqE'
  rw [hslice_eq] at hmemT
  exact hmemT

private lemma projVec_eval_congr {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {B₁ B₂ : Finset (Fin m)} (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card)
    {p : Fin m → ℝ} {J : CompactConvex m} (hB : B₁ = B₂)
    (h : projVec B₁ p = (chosenDesign m hm Λ hΛ B₁.card h1).eval (projCC B₁ J)) :
    projVec B₂ p = (chosenDesign m hm Λ hΛ B₂.card h2).eval (projCC B₂ J) := by
  subst hB; exact h

/-- Orthogonal splitting helper: for `G ⊆ N`:
`eucNormSq x = eucNormSq (projVec (univ \ N) x) + eucNormSq (projVec G x) + eucNormSq (projVec (N \ G) x)`. -/
private lemma eucNormSq_split_three {m : ℕ} (N G : Finset (Fin m)) (hGN : G ⊆ N) (x : Fin m → ℝ) :
    eucNormSq x = eucNormSq (projVec (Finset.univ \ N) x) +
      eucNormSq (projVec G x) + eucNormSq (projVec (N \ G) x) := by
  have hu1 : (Finset.univ : Finset (Fin m)) = (Finset.univ \ N) ∪ N := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]; tauto
  have hu2 : N = G ∪ (N \ G) := (Finset.union_sdiff_of_subset hGN).symm
  have h1 : ∑ i : Fin m, x i ^ 2 = (∑ i ∈ Finset.univ \ N, x i ^ 2) + ∑ i ∈ N, x i ^ 2 := by
    conv_lhs => rw [hu1]
    exact Finset.sum_union Finset.sdiff_disjoint
  have h2 : ∑ i ∈ N, x i ^ 2 = (∑ i ∈ G, x i ^ 2) + ∑ i ∈ N \ G, x i ^ 2 := by
    conv_lhs => rw [hu2]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [eucNormSq_projVec, eucNormSq_projVec, eucNormSq_projVec, add_assoc]
  unfold eucNormSq
  rw [h1, h2]

/-- Triangle inequality for orthogonal error: `√((a + c)^2 + b^2) ≤ √(a^2 + b^2) + c` for `a, b, c ≥ 0`. -/
private lemma sqrt_add_sq_add_le {a b c : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt ((a + c) ^ 2 + b ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + c := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hc)]
  apply Real.sqrt_le_sqrt
  rw [add_sq, add_sq, Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have ha_le : a ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hmul : 2 * a * c ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  linarith

end HelpersAndTreeEngine

section SmallPerturbationCrossTerm

/-- **Appendix H.2 (Repaired small-perturbation cross term):**
If `K ∈ 𝒦_box(Λ)` satisfies both `PaddedValid Λ (true :: u) K` and `PaddedValid Λ (false :: u) K`,
then `‖S_{true :: u}(K) - S_{false :: u}(K)‖_2 ≤ (m + 3/2 + 1/m) * h_{(j+1)}(K)`. -/
theorem small_perturbation_cross_term {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {rem : ℕ} {u : List Bool} (hlen : rem + (u.length + 1) = m - 1)
    {K : CompactConvex m} (hKbox : InBoxClass m Λ K)
    (hvalT : PaddedValid Λ (true :: u) K) (hvalF : PaddedValid Λ (false :: u) K) :
    eucNorm
      (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K -
       PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) K) ≤
      ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * sortedHalfWidth K ⟨u.length + 1, by omega⟩ := by
  have hu : u.length + 1 < m := by omega
  have hval : PaddedValid Λ u K := hvalT.1
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_eq : (parsePath u).2 = start := (pathState_parsePath m Λ u).2.symm
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  set K_u := prefixSlice hm hΛ u K
  set N_tail := tailSet K start
  set E := rankBlock K (start, j + 1)
  have hE_card : E.card = j + 1 - start := rankBlock_card K (by omega) (by omega)
  have hE_pos : 1 ≤ E.card := by omega
  have hE_sub : E ⊆ N_tail := fun i hi =>
    (tailSet_mem_iff K start i).mpr ((rankBlock_mem_iff K (start, j + 1) i).mp hi).1
  set h := sortedHalfWidth K ⟨j + 1, hu⟩
  have hh0 : 0 ≤ h := sortedHalfWidth_nonneg K _
  -- Scale bound for design error: `h_K(start) ≤ M_max * h`
  have hscale : sortedHalfWidth K ⟨start, hstart_lt⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * h := by
    have hrat := curBlock_ratio_of_paddedValid hm hΛ (by omega : j < m) hval
    have hstepF := (hvalF.2 hu).2
    have hprod0 : 0 ≤ (pathState m Λ u).curProd := by linarith [(pathState_inv hm hΛ u).2.1]
    have hM := curProd_mul_two_B_le_M_max hm hΛ hu
    have hB0 : (0 : ℝ) ≤ (B_max m hm Λ : ℝ) := Nat.cast_nonneg _
    have hM0 : 0 ≤ M_max m hm Λ := by linarith [one_le_M_max hm hΛ]
    calc sortedHalfWidth K ⟨start, hstart_lt⟩
        ≤ (pathState m Λ u).curProd * sortedHalfWidth K ⟨j, by omega⟩ := hrat
      _ ≤ (pathState m Λ u).curProd * (2 * (threshBOf m Λ (pathState m Λ u) j : ℝ) * h) :=
          mul_le_mul_of_nonneg_left hstepF hprod0
      _ = ((pathState m Λ u).curProd * (2 * (threshBOf m Λ (pathState m Λ u) j : ℝ))) * h := by ring
      _ ≤ M_max m hm Λ * h := mul_le_mul_of_nonneg_right hM hh0
      _ = M_max m hm Λ * 1 * h := by ring
      _ ≤ M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM0) hh0
  set pT := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K
  have hpT := evalTree_true_proj_block hm hΛ hlen hKbox hvalT (by rwa [hstart_eq])
  have hpT_mem : pT ∈ K_u.carrier := hpT.1
  have hpT_E : projVec E pT = (chosenDesign m hm Λ hΛ E.card hE_pos).eval (projCC E K_u) :=
    projVec_eval_congr hm hΛ (by rwa [hstart_eq]) hE_pos (by rw [hstart_eq]) hpT.2
  -- Show `pF` lies in `closedEucBall pT ((m + 3/2 + 1/m) * h)` via `adaptive_decision_tree_mem`!
  rw [eucNorm_sub_rev]
  change PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) K ∈
    closedEucBall pT (((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * h)
  refine PolynomialCore.adaptive_decision_tree_mem (cutWeight m hm Λ) (leafSelector m hm Λ hΛ)
    (closedEucBall pT (((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * h)) (convex_closedEucBall _ _) K
    (fun v => cutWeight_bounds hm Λ v K) rem (false :: u) ?_
  intro C hreach
  have hpropsF := leaf_under_u_props hm hΛ
    (by simp only [List.length_cons]; omega : rem + (false :: u).length = m - 1) hKbox hvalF hreach
  have hslice_F_eq : prefixSlice hm hΛ (false :: u) K = K_u := by
    simp only [K_u, prefixSlice, prefixBlocks, parsePath, Bool.false_eq_true, reduceIte]
  have hpC_mem : leafSelector m hm Λ hΛ C K ∈ K_u.carrier := hslice_F_eq ▸ hpropsF.1
  obtain ⟨i_C, hi1, hi2, hprojB', _⟩ := hpropsF.2
  simp only [List.length_cons] at hi1
  set B' := rankBlock K (start, i_C)
  have hB'_eq : rankBlock K ((parsePath (false :: u)).2, i_C) = B' := by
    simp [parsePath, hstart_eq, B']
  have hB'_card : B'.card = i_C - start := rankBlock_card K (by omega) hi2
  have hB'_pos : 1 ≤ B'.card := by omega
  have hE_sub_B' : E ⊆ B' := fun i hi => by
    have h1 := (rankBlock_mem_iff K (start, j + 1) i).mp hi
    exact (rankBlock_mem_iff K (start, i_C) i).mpr ⟨h1.1, by omega⟩
  have hB'_sub_tail : B' ⊆ N_tail := fun i hi =>
    (tailSet_mem_iff K start i).mpr ((rankBlock_mem_iff K (start, i_C) i).mp hi).1
  set pC := leafSelector m hm Λ hΛ C K
  have hpC_B' : projVec B' pC = (chosenDesign m hm Λ hΛ B'.card hB'_pos).eval (projCC B' K_u) := by
    have h1 := hprojB' (by rwa [hB'_eq])
    rw [hslice_F_eq] at h1
    exact projVec_eval_congr hm hΛ (by rwa [hB'_eq]) hB'_pos hB'_eq h1
  -- Split `Finset.univ` orthogonally: `(Finset.univ \ N_tail)`, `E`, `(N_tail \ E)`!
  have hpref_zero : projVec (Finset.univ \ N_tail) (pC - pT) = 0 :=
    prefixSlice_eq_outside_tail hm hΛ (by omega) hKbox hval hpC_mem hpT_mem
  have hKu_sub_K : K_u.carrier ⊆ K.carrier := sliceBlocks_carrier_subset _ _ _
  -- Bound on `E`: `≤ √(m * (m - 1)) * h + h / m`
  have hE_diff : eucNorm (projVec E (pC - pT)) ≤
      Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h + h / (m : ℝ) := by
    set qE := (chosenDesign m hm Λ hΛ E.card hE_pos).eval (projCC E K_u)
    set qB' := (chosenDesign m hm Λ hΛ B'.card hB'_pos).eval (projCC B' K_u)
    have hE_pC : projVec E pC = projVec E (liftVec B' qB' 0) := by
      funext r
      have hrE : E.orderEmbOfFin rfl r ∈ E := Finset.orderEmbOfFin_mem E rfl r
      have hrB' : E.orderEmbOfFin rfl r ∈ B' := hE_sub_B' hrE
      have h1 := congrFun (liftVec_projVec_self B' pC) (E.orderEmbOfFin rfl r)
      simp only [projVec] at h1 ⊢
      rw [hpC_B'] at h1
      unfold liftVec at h1 ⊢
      rw [dif_pos hrB'] at h1 ⊢
      exact h1.symm
    have herrE := design_err_of_scale hm hΛ hKu_sub_K hstart_lt hE_pos hE_sub hh0 hscale
    have herrB' := design_err_of_scale hm hΛ hKu_sub_K hstart_lt hB'_pos hB'_sub_tail hh0 hscale
    have hB'E_sub : B' \ E ⊆ tailSet K (j + 1) := fun i hi => by
      obtain ⟨hiB', hiE⟩ := Finset.mem_sdiff.mp hi
      have h1 := (rankBlock_mem_iff K (start, i_C) i).mp hiB'
      have h2 := mt (rankBlock_mem_iff K (start, j + 1) i).mpr hiE
      exact (tailSet_mem_iff K (j + 1) i).mpr (by omega)
    have hdisc := steinerPoint_projCC_sub_discrepancy hE_sub_B' K_u (coordMid K)
      (mul_nonneg (Real.sqrt_nonneg _) hh0) (tail_circ_of_rank hKu_sub_K hu hB'E_sub)
    have hcard_B'E : ((B' \ E).card : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : (B' \ E).card + E.card = B'.card := Finset.card_sdiff_add_card_eq_card hE_sub_B'
      have h2 : B'.card ≤ m := by simpa using Finset.card_le_univ B'
      have h3 : (B' \ E).card + 1 ≤ m := by omega
      have h4 : ((B' \ E).card : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h3
      linarith
    have hcard_B' : (B'.card : ℝ) ≤ (m : ℝ) := by
      have : B'.card ≤ m := by simpa using Finset.card_le_univ B'
      exact_mod_cast this
    have hdisc_le : steinerConst B'.card * (Real.sqrt (B' \ E).card * h) ≤
        Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h1 : steinerConst B'.card ≤ Real.sqrt m :=
        le_trans (steinerConst_le_sqrt B'.card) (Real.sqrt_le_sqrt hcard_B')
      have h2 : Real.sqrt (B' \ E).card ≤ Real.sqrt ((m : ℝ) - 1) := Real.sqrt_le_sqrt hcard_B'E
      calc steinerConst B'.card * (Real.sqrt (B' \ E).card * h)
          = (steinerConst B'.card * Real.sqrt (B' \ E).card) * h := by ring
        _ ≤ (Real.sqrt m * Real.sqrt ((m : ℝ) - 1)) * h :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh0
        _ = Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    have hlift_diff : eucNorm (projVec E (liftVec B' qB' 0) -
        projVec E (liftVec B' (steinerPoint (projCC B' K_u)) 0)) ≤ h / (2 * (m : ℝ)) := by
      have heq : projVec E (liftVec B' qB' 0) -
          projVec E (liftVec B' (steinerPoint (projCC B' K_u)) 0) =
          projVec E (liftVec B' (qB' - steinerPoint (projCC B' K_u)) 0) := by
        funext r
        have hrB' : E.orderEmbOfFin rfl r ∈ B' := hE_sub_B' (Finset.orderEmbOfFin_mem E rfl r)
        simp only [projVec, Pi.sub_apply, liftVec, dif_pos hrB']
      rw [heq]
      have hle : eucNorm (projVec E (liftVec B' (qB' - steinerPoint (projCC B' K_u)) 0)) ≤
          eucNorm (qB' - steinerPoint (projCC B' K_u)) := by
        unfold eucNorm; apply Real.sqrt_le_sqrt
        rw [eucNormSq_projVec]
        calc ∑ i ∈ E, (liftVec B' (qB' - steinerPoint (projCC B' K_u)) 0 i) ^ 2
            ≤ ∑ i ∈ B', (liftVec B' (qB' - steinerPoint (projCC B' K_u)) 0 i) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hE_sub_B' fun _ _ _ => sq_nonneg _
          _ = eucNormSq (projVec B' (liftVec B' (qB' - steinerPoint (projCC B' K_u)) 0)) :=
              (eucNormSq_projVec _ _).symm
          _ = eucNormSq (qB' - steinerPoint (projCC B' K_u)) := by rw [projVec_liftVec]
      exact le_trans hle herrB'
    have hdiff_E : projVec E (pC - pT) = projVec E (liftVec B' qB' 0) - qE := by
      have : projVec E (pC - pT) = projVec E pC - projVec E pT := rfl
      rw [this, hE_pC, hpT_E]
    rw [hdiff_E]
    have ht1 := eucNorm_sub_le_trans (projVec E (liftVec B' qB' 0))
      (projVec E (liftVec B' (steinerPoint (projCC B' K_u)) 0)) qE
    have ht2 := eucNorm_sub_le_trans (projVec E (liftVec B' (steinerPoint (projCC B' K_u)) 0))
      (steinerPoint (projCC E K_u)) qE
    rw [eucNorm_sub_rev (steinerPoint (projCC E K_u)) qE] at ht2
    have hsum_err : h / (2 * (m : ℝ)) + h / (2 * (m : ℝ)) = h / (m : ℝ) := by ring
    linarith
  -- Bound on `N_tail \ E = tailSet K (j + 1)`: `≤ 2 * √(m - 1) * h`
  have hF_diff : eucNorm (projVec (N_tail \ E) (pC - pT)) ≤ 2 * Real.sqrt ((m : ℝ) - 1) * h := by
    have hNE_sub : N_tail \ E ⊆ tailSet K (j + 1) := fun i hi => by
      obtain ⟨hiN, hiE⟩ := Finset.mem_sdiff.mp hi
      have h1 := (tailSet_mem_iff K start i).mp hiN
      have h2 := mt (rankBlock_mem_iff K (start, j + 1) i).mpr hiE
      exact (tailSet_mem_iff K (j + 1) i).mpr (by omega)
    have hcard_NE : ((N_tail \ E).card : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : (N_tail \ E).card + E.card = N_tail.card := Finset.card_sdiff_add_card_eq_card hE_sub
      have h2 : N_tail.card ≤ m := by simpa using Finset.card_le_univ N_tail
      have h3 : (N_tail \ E).card + 1 ≤ m := by omega
      have h4 : ((N_tail \ E).card : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h3
      linarith
    have hsq : eucNormSq (projVec (N_tail \ E) (pC - pT)) ≤ (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2 := by
      rw [eucNormSq_projVec]
      calc ∑ i ∈ N_tail \ E, (pC i - pT i) ^ 2
          ≤ ∑ _i ∈ N_tail \ E, (2 * h) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h1 := abs_sub_le_two_halfWidth K i (hKu_sub_K hpC_mem) (hKu_sub_K hpT_mem)
            have hrank := (tailSet_mem_iff K (j + 1) i).mp (hNE_sub hi)
            have hanti : halfWidth K i ≤ h := by
              have := sortedHalfWidth_antitone K (show (⟨j + 1, hu⟩ : Fin m) ≤ (sortedOrder K).symm i from hrank)
              simpa [sortedHalfWidth, h] using this
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = ((N_tail \ E).card : ℝ) * (2 * h) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m : ℝ) - 1) * (2 * h) ^ 2 := mul_le_mul_of_nonneg_right hcard_NE (sq_nonneg _)
        _ = (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2 := by
            have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              linarith
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hm1]; ring
    rw [eucNorm, ← Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hh0)]
    exact Real.sqrt_le_sqrt hsq
  -- Orthogonal combination: `eucNorm (pC - pT) ≤ √((m-1)(m+4)) * h + h / m ≤ (m + 3/2 + 1/m) * h`!
  change eucNorm (pC - pT) ≤ ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * h
  have hnorm_split : eucNormSq (pC - pT) =
      eucNormSq (projVec E (pC - pT)) + eucNormSq (projVec (N_tail \ E) (pC - pT)) := by
    have hsp := eucNormSq_split_three N_tail E hE_sub (pC - pT)
    rw [hpref_zero, eucNormSq_zero, zero_add] at hsp
    exact hsp
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsq_step : eucNormSq (pC - pT) ≤
      (Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h + h / (m : ℝ)) ^ 2 +
      (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2 := by
    rw [hnorm_split, ← eucNorm_sq (projVec E _), ← eucNorm_sq (projVec (N_tail \ E) _)]
    exact add_le_add (pow_le_pow_left₀ (eucNorm_nonneg _) hE_diff 2)
      (pow_le_pow_left₀ (eucNorm_nonneg _) hF_diff 2)
  have hmain_sq : (Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h) ^ 2 +
      (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2 ≤ (((m : ℝ) + 3 / 2) * h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt hm1]
    have hpoly : (m : ℝ) * ((m : ℝ) - 1) + 4 * ((m : ℝ) - 1) ≤ ((m : ℝ) + 3 / 2) ^ 2 := by
      linarith [show ((m : ℝ) + 3 / 2) ^ 2 - ((m : ℝ) * ((m : ℝ) - 1) + 4 * ((m : ℝ) - 1)) = 25 / 4 by ring]
    calc (m : ℝ) * ((m : ℝ) - 1) * h ^ 2 + 2 ^ 2 * ((m : ℝ) - 1) * h ^ 2
        = ((m : ℝ) * ((m : ℝ) - 1) + 4 * ((m : ℝ) - 1)) * h ^ 2 := by ring
      _ ≤ ((m : ℝ) + 3 / 2) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg h)
      _ = (((m : ℝ) + 3 / 2) * h) ^ 2 := by ring
  calc eucNorm (pC - pT) = Real.sqrt (eucNormSq (pC - pT)) := rfl
    _ ≤ Real.sqrt ((Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h + h / (m : ℝ)) ^ 2 +
          (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2) := Real.sqrt_le_sqrt hsq_step
    _ ≤ Real.sqrt ((Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) * h) ^ 2 +
          (2 * Real.sqrt ((m : ℝ) - 1) * h) ^ 2) + h / (m : ℝ) :=
        sqrt_add_sq_add_le (by positivity) (by positivity) (by positivity)
    _ ≤ ((m : ℝ) + 3 / 2) * h + h / (m : ℝ) := by
        apply add_le_add_right
        conv_rhs => rw [← Real.sqrt_sq (mul_nonneg (by positivity) hh0)]
        exact Real.sqrt_le_sqrt hmain_sq
    _ = ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * h := by ring

end SmallPerturbationCrossTerm

section LargePerturbationLemmaJ2

/-- Appendix J.3(a): General point-to-reference bound on `prefixSlice u M`. -/
private lemma large_leaf_to_ref {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {u : List Bool} (hu : u.length + 1 < m) {N : Finset (Fin m)}
    {M : CompactConvex m} {RefM : Fin m → ℝ}
    (hMbox : InBoxClass m Λ M) (hvalM : PaddedValid Λ u M)
    (hNM : tailSet M (pathState m Λ u).start = N)
    (hRefM_mem : RefM ∈ (prefixSlice hm hΛ u M).carrier)
    (hRefM_proj : projVec N RefM = steinerPoint (projCC N (prefixSlice hm hΛ u M)))
    (hMscale : sortedHalfWidth M ⟨(pathState m Λ u).start,
      lt_of_le_of_lt (pathState_inv hm hΛ u).1 (by omega)⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ)
    {p : Fin m → ℝ} {i_C : ℕ} (hi1 : u.length + 1 ≤ i_C) (hi2 : i_C ≤ m)
    (hpC_mem : p ∈ (prefixSlice hm hΛ u M).carrier)
    (hpC_B' : ∀ hB' : 1 ≤ (rankBlock M ((pathState m Λ u).start, i_C)).card,
      projVec (rankBlock M ((pathState m Λ u).start, i_C)) p =
        (chosenDesign m hm Λ hΛ _ hB').eval
          (projCC (rankBlock M ((pathState m Λ u).start, i_C)) (prefixSlice hm hΛ u M))) :
    eucNorm (p - RefM) ≤
      Real.sqrt 3 * (m : ℝ) * (if h : i_C < m then sortedHalfWidth M ⟨i_C, h⟩ else 0) +
        δ / (2 * (m : ℝ)) := by
  set start := (pathState m Λ u).start
  have hstart_le : start ≤ u.length := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set M_u := prefixSlice hm hΛ u M
  have hMu_sub : M_u.carrier ⊆ M.carrier := sliceBlocks_carrier_subset _ _ _
  set B' := rankBlock M (start, i_C)
  have hB'_card : B'.card = i_C - start := rankBlock_card M (by omega) hi2
  have hB'_pos : 1 ≤ B'.card := by omega
  have hB'_sub_tail : B' ⊆ tailSet M start := fun i hi =>
    (tailSet_mem_iff M start i).mpr ((rankBlock_mem_iff M (start, i_C) i).mp hi).1
  have hB'_sub_N : B' ⊆ N := hNM ▸ hB'_sub_tail
  set h_t := if h : i_C < m then sortedHalfWidth M ⟨i_C, h⟩ else 0
  have hht0 : 0 ≤ h_t := by
    dsimp [h_t]; split_ifs
    · exact sortedHalfWidth_nonneg M _
    · exact le_rfl
  have hpref0 : projVec (Finset.univ \ N) (p - RefM) = 0 := by
    rw [← hNM]
    exact prefixSlice_eq_outside_tail hm hΛ (by omega) hMbox hvalM hpC_mem hRefM_mem
  have herrB' := design_err_of_scale hm hΛ hMu_sub hstart_lt hB'_pos hB'_sub_tail hδ.le hMscale
  have hB'_diff : eucNorm (projVec B' (p - RefM)) ≤
      (m : ℝ) * h_t + δ / (2 * (m : ℝ)) := by
    have hcirc_NB' : ∀ x ∈ M_u.carrier, eucNorm (projVec (N \ B') (x - coordMid M)) ≤ Real.sqrt m * h_t := by
      intro x hx
      by_cases hltm : i_C < m
      · have hht_eq : h_t = sortedHalfWidth M ⟨i_C, hltm⟩ := dif_pos hltm
        rw [hht_eq]
        have hsub_t : N \ B' ⊆ tailSet M i_C := fun i hi => by
          obtain ⟨hiN, hiB'⟩ := Finset.mem_sdiff.mp hi
          rw [← hNM] at hiN
          have h1 := (tailSet_mem_iff M start i).mp hiN
          have h2 := mt (rankBlock_mem_iff M (start, i_C) i).mpr hiB'
          exact (tailSet_mem_iff M i_C i).mpr (by omega)
        have h1 := tail_circ_of_rank hMu_sub hltm hsub_t x hx
        have hcard : ((N \ B').card : ℝ) ≤ (m : ℝ) := by
          have : (N \ B').card ≤ m := by simpa using Finset.card_le_univ (N \ B')
          exact_mod_cast this
        exact le_trans h1 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard)
          (sortedHalfWidth_nonneg M _))
      · have hiCm : i_C = m := by omega
        have hempty : N \ B' = ∅ := by
          ext i; simp only [Finset.mem_sdiff, Finset.not_mem_empty, iff_false, not_and, not_not]
          intro hiN; rw [← hNM] at hiN
          exact (rankBlock_mem_iff M (start, i_C) i).mpr
            ⟨(tailSet_mem_iff M start i).mp hiN, hiCm ▸ ((sortedOrder M).symm i).isLt⟩
        rw [hempty, eucNorm, eucNormSq_projVec]
        simp only [Finset.sum_empty, Real.sqrt_zero]
        exact mul_nonneg (Real.sqrt_nonneg m) hht0
    have hdisc := steinerPoint_projCC_sub_discrepancy hB'_sub_N M_u (coordMid M)
      (mul_nonneg (Real.sqrt_nonneg m) hht0) hcirc_NB'
    have hN_card : (N.card : ℝ) ≤ (m : ℝ) := by
      have : N.card ≤ m := by simpa using Finset.card_le_univ N
      exact_mod_cast this
    have hcN : steinerConst N.card ≤ Real.sqrt m :=
      le_trans (steinerConst_le_sqrt N.card) (Real.sqrt_le_sqrt hN_card)
    have hdisc_le : steinerConst N.card * (Real.sqrt m * h_t) ≤ (m : ℝ) * h_t := by
      calc steinerConst N.card * (Real.sqrt m * h_t)
          ≤ Real.sqrt m * (Real.sqrt m * h_t) :=
            mul_le_mul_of_nonneg_right hcN (mul_nonneg (Real.sqrt_nonneg m) hht0)
        _ = (Real.sqrt m * Real.sqrt m) * h_t := by ring
        _ = (m : ℝ) * h_t := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
    have hRefB' : projVec B' RefM = projVec B' (liftVec N (steinerPoint (projCC N M_u)) 0) := by
      funext r
      have hrN : B'.orderEmbOfFin rfl r ∈ N := hB'_sub_N (Finset.orderEmbOfFin_mem B' rfl r)
      have h1 := congrFun (liftVec_projVec_self N RefM) (B'.orderEmbOfFin rfl r)
      simp only [projVec] at h1 ⊢
      rw [hRefM_proj] at h1
      unfold liftVec at h1 ⊢
      rw [dif_pos hrN] at h1 ⊢
      exact h1.symm
    have hdiff_eq : projVec B' (p - RefM) =
        (chosenDesign m hm Λ hΛ B'.card hB'_pos).eval (projCC B' M_u) -
          projVec B' (liftVec N (steinerPoint (projCC N M_u)) 0) := by
      have : projVec B' (p - RefM) = projVec B' p - projVec B' RefM := rfl
      rw [this, hpC_B' hB'_pos, hRefB']
    rw [hdiff_eq]
    have htr := eucNorm_sub_le_trans ((chosenDesign m hm Λ hΛ B'.card hB'_pos).eval (projCC B' M_u))
      (steinerPoint (projCC B' M_u)) (projVec B' (liftVec N (steinerPoint (projCC N M_u)) 0))
    rw [eucNorm_sub_rev (steinerPoint (projCC B' M_u))] at htr
    linarith
  have hNB'_diff : eucNorm (projVec (N \ B') (p - RefM)) ≤ 2 * Real.sqrt m * h_t := by
    by_cases hltm : i_C < m
    · have hht_eq : h_t = sortedHalfWidth M ⟨i_C, hltm⟩ := dif_pos hltm
      rw [hht_eq]
      have hsub_t : N \ B' ⊆ tailSet M i_C := fun i hi => by
        obtain ⟨hiN, hiB'⟩ := Finset.mem_sdiff.mp hi
        rw [← hNM] at hiN
        have h1 := (tailSet_mem_iff M start i).mp hiN
        have h2 := mt (rankBlock_mem_iff M (start, i_C) i).mpr hiB'
        exact (tailSet_mem_iff M i_C i).mpr (by omega)
      exact eucDiamLe_projCC_of_tail hMu_sub hltm hsub_t
        (projVec (N \ B') p) ⟨_, hpC_mem, rfl⟩
        (projVec (N \ B') RefM) ⟨_, hRefM_mem, rfl⟩
    · have hiCm : i_C = m := by omega
      have hempty : N \ B' = ∅ := by
        ext i; simp only [Finset.mem_sdiff, Finset.not_mem_empty, iff_false, not_and, not_not]
        intro hiN; rw [← hNM] at hiN
        exact (rankBlock_mem_iff M (start, i_C) i).mpr
          ⟨(tailSet_mem_iff M start i).mp hiN, hiCm ▸ ((sortedOrder M).symm i).isLt⟩
      rw [hempty, eucNorm, eucNormSq_projVec]
      simp only [Finset.sum_empty, Real.sqrt_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) hht0
  have hsp := eucNormSq_split_three N B' hB'_sub_N (p - RefM)
  rw [hpref0, eucNormSq_zero, zero_add] at hsp
  have hsq_le : eucNormSq (p - RefM) ≤
      ((m : ℝ) * h_t + δ / (2 * (m : ℝ))) ^ 2 + (2 * Real.sqrt m * h_t) ^ 2 := by
    rw [hsp, ← eucNorm_sq (projVec B' _), ← eucNorm_sq (projVec (N \ B') _)]
    exact add_le_add (pow_le_pow_left₀ (eucNorm_nonneg _) hB'_diff 2)
      (pow_le_pow_left₀ (eucNorm_nonneg _) hNB'_diff 2)
  have h3m : ((m : ℝ) * h_t) ^ 2 + (2 * Real.sqrt m * h_t) ^ 2 ≤ (Real.sqrt 3 * (m : ℝ) * h_t) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hpoly : (m : ℝ) ^ 2 + 4 * (m : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
      have : 0 ≤ 2 * (m : ℝ) * ((m : ℝ) - 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    calc (m : ℝ) ^ 2 * h_t ^ 2 + 2 ^ 2 * (m : ℝ) * h_t ^ 2
        = ((m : ℝ) ^ 2 + 4 * (m : ℝ)) * h_t ^ 2 := by ring
      _ ≤ (3 * (m : ℝ) ^ 2) * h_t ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg h_t)
      _ = 3 * (m : ℝ) ^ 2 * h_t ^ 2 := by ring
  calc eucNorm (p - RefM)
      = Real.sqrt (eucNormSq (p - RefM)) := rfl
    _ ≤ Real.sqrt (((m : ℝ) * h_t + δ / (2 * (m : ℝ))) ^ 2 + (2 * Real.sqrt m * h_t) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ ≤ Real.sqrt (((m : ℝ) * h_t) ^ 2 + (2 * Real.sqrt m * h_t) ^ 2) + δ / (2 * (m : ℝ)) :=
        sqrt_add_sq_add_le (by positivity) (by positivity) (by positivity)
    _ ≤ Real.sqrt 3 * (m : ℝ) * h_t + δ / (2 * (m : ℝ)) := by
        apply add_le_add_right
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * (m : ℝ) * h_t)]
        exact Real.sqrt_le_sqrt h3m

/-- Appendix J.3(b): When `χ_u(M) < 1`, the no-cut branch `Z(M)` lies within `(3/10 + 1/(2m)) δ` of `RefM`. -/
private lemma large_Z_to_ref {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {rem : ℕ} {u : List Bool} (hlen : rem + 1 + u.length = m - 1) {N : Finset (Fin m)}
    {M : CompactConvex m} {RefM : Fin m → ℝ}
    (hMbox : InBoxClass m Λ M) (hvalM : PaddedValid Λ u M)
    (hNM : tailSet M (pathState m Λ u).start = N)
    (hRefM_mem : RefM ∈ (prefixSlice hm hΛ u M).carrier)
    (hRefM_proj : projVec N RefM = steinerPoint (projCC N (prefixSlice hm hΛ u M)))
    (h5δ : sortedHalfWidth M ⟨u.length + 1, by omega⟩ < 5 * δ)
    (hchi_lt1 : cutWeight m hm Λ u M < 1) :
    eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) M -
      RefM) ≤ ((3 / 10 : ℝ) + 1 / (2 * (m : ℝ))) * δ := by
  have hu : u.length + 1 < m := by omega
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_eq : (parsePath u).2 = start := (pathState_parsePath m Λ u).2.symm
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hvalF := paddedValid_false_of_chi_lt_one hm hΛ hvalM hchi_lt1
  have hMscale : sortedHalfWidth M ⟨start, hstart_lt⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by
    have hrat := curBlock_ratio_of_paddedValid hm hΛ (by omega : j < m) hvalM
    have hprodM := curProd_le_M_max hm hΛ (by omega : j < m)
    have hB_ge1 : (1 : ℝ) ≤ 2 * (B_max m hm Λ : ℝ) := by
      have : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
      linarith
    have hM_le : (pathState m Λ u).curProd ≤ M_max m hm Λ :=
      le_trans hprodM (pow_le_pow_right₀ hB_ge1 (by omega))
    have hBle : (threshBOf m Λ (pathState m Λ u) j : ℝ) ≤ (B_max m hm Λ : ℝ) := by
      exact_mod_cast threshBOf_le_B_max hm Λ (by omega)
    have hlo_pos : 0 < sortedHalfWidth M ⟨j + 1, hu⟩ := (hvalF.2 hu).1
    have hhi_lt : sortedHalfWidth M ⟨j, by omega⟩ < (threshBOf m Λ (pathState m Λ u) j : ℝ) *
        sortedHalfWidth M ⟨j + 1, hu⟩ := by
      by_contra hge; push_neg at hge
      have h1 : (threshAOf m Λ (pathState m Λ u) j : ℝ) * (2 : ℝ) ^ J_nat m *
          sortedHalfWidth M ⟨j + 1, hu⟩ ≤ sortedHalfWidth M ⟨j, by omega⟩ := by
        have heq : (threshAOf m Λ (pathState m Λ u) j : ℝ) * (2 : ℝ) ^ J_nat m =
            (threshBOf m Λ (pathState m Λ u) j : ℝ) := by
          unfold threshBOf; push_cast; ring
        rw [heq]; exact hge
      have hchi1 := PolynomialCore.octaveChi_eq_one_of_ge
        (threshAOf m Λ (pathState m Λ u) j : ℝ) (threshAOf_pos hm hΛ u)
        (J_nat m) (one_le_J_nat hm) hlo_pos h1
      unfold cutWeight at hchi_lt1; rw [dif_pos hu] at hchi_lt1; linarith
    have hhi_5B : sortedHalfWidth M ⟨j, by omega⟩ ≤ (5 * (B_max m hm Λ : ℝ) + 1) * δ := by
      have hB0 : (0 : ℝ) ≤ (B_max m hm Λ : ℝ) := Nat.cast_nonneg _
      have : (threshBOf m Λ (pathState m Λ u) j : ℝ) * sortedHalfWidth M ⟨j + 1, hu⟩ ≤
          (B_max m hm Λ : ℝ) * (5 * δ) :=
        mul_le_mul hBle h5δ.le hlo_pos.le hB0
      linarith
    calc sortedHalfWidth M ⟨start, hstart_lt⟩
        ≤ (pathState m Λ u).curProd * sortedHalfWidth M ⟨j, by omega⟩ := hrat
      _ ≤ M_max m hm Λ * ((5 * (B_max m hm Λ : ℝ) + 1) * δ) :=
          mul_le_mul hM_le hhi_5B (sortedHalfWidth_nonneg M _) (by linarith [one_le_M_max hm hΛ])
      _ = M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by ring
  change PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) M ∈
    closedEucBall RefM (((3 / 10 : ℝ) + 1 / (2 * (m : ℝ))) * δ)
  refine PolynomialCore.adaptive_decision_tree_mem (cutWeight m hm Λ) (leafSelector m hm Λ hΛ)
    (closedEucBall RefM (((3 / 10 : ℝ) + 1 / (2 * (m : ℝ))) * δ)) (convex_closedEucBall _ _) M
    (fun v => cutWeight_bounds hm Λ v M) rem (false :: u) ?_
  intro C hreach
  have hpropsF := leaf_under_u_props hm hΛ
    (by simp only [List.length_cons]; omega : rem + (false :: u).length = m - 1) hMbox hvalF hreach
  have hslice_eq : prefixSlice hm hΛ (false :: u) M = prefixSlice hm hΛ u M := by
    simp only [prefixSlice, prefixBlocks, parsePath, Bool.false_eq_true, reduceIte]
  obtain ⟨i_C, hi1, hi2, hprojB', hcutC⟩ := hpropsF.2
  simp only [List.length_cons] at hi1
  have hB'_eq : rankBlock M ((parsePath (false :: u)).2, i_C) = rankBlock M (start, i_C) := by
    simp [parsePath, hstart_eq]
  have hpC_B' : ∀ hB' : 1 ≤ (rankBlock M (start, i_C)).card,
      projVec (rankBlock M (start, i_C)) (leafSelector m hm Λ hΛ C M) =
        (chosenDesign m hm Λ hΛ _ hB').eval
          (projCC (rankBlock M (start, i_C)) (prefixSlice hm hΛ u M)) := fun hB' => by
    have h1 := hprojB' (by rwa [hB'_eq])
    rw [hslice_eq] at h1
    exact projVec_eval_congr hm hΛ (by rwa [hB'_eq]) hB' hB'_eq h1
  have hbase := large_leaf_to_ref hm hΛ hδ hu hMbox hvalM hNM hRefM_mem hRefM_proj hMscale
    (by omega) hi2 (hslice_eq ▸ hpropsF.1) hpC_B'
  change eucNorm (leafSelector m hm Λ hΛ C M - RefM) ≤ ((3 / 10 : ℝ) + 1 / (2 * (m : ℝ))) * δ
  refine le_trans hbase ?_
  have hterm_le : Real.sqrt 3 * (m : ℝ) *
      (if h : i_C < m then sortedHalfWidth M ⟨i_C, h⟩ else 0) ≤ (3 / 10 : ℝ) * δ := by
    split_ifs with hltm
    · rcases hcutC hltm with hz | ⟨v, hv_len, hvA⟩
      · rw [hz, mul_zero]; positivity
      · have hA48 := threshAOf_ge_48_m_sqrt hm hΛ v
        have hanti : sortedHalfWidth M ⟨i_C - 1, by omega⟩ ≤ sortedHalfWidth M ⟨j + 1, hu⟩ :=
          sortedHalfWidth_antitone M (by show j + 1 ≤ i_C - 1; omega)
        have h48_lt : 48 * (m : ℝ) * Real.sqrt m * sortedHalfWidth M ⟨i_C, hltm⟩ < 5 * δ := by
          have h1 := mul_le_mul_of_nonneg_right hA48 (sortedHalfWidth_nonneg M ⟨i_C, hltm⟩)
          linarith
        have hrt3 : Real.sqrt 3 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
        have hrtm : 1 ≤ Real.sqrt m := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have h1 : Real.sqrt 3 * (m : ℝ) * sortedHalfWidth M ⟨i_C, hltm⟩ ≤
            (2 / 48 : ℝ) * (48 * (m : ℝ) * Real.sqrt m * sortedHalfWidth M ⟨i_C, hltm⟩) := by
          have hnn : 0 ≤ (m : ℝ) * sortedHalfWidth M ⟨i_C, hltm⟩ :=
            mul_nonneg hm_pos.le (sortedHalfWidth_nonneg M _)
          have : Real.sqrt 3 ≤ 2 * Real.sqrt m := by linarith
          have h2 := mul_le_mul_of_nonneg_right this hnn
          linarith
        linarith
    · rw [mul_zero]; positivity
  linarith [show δ / (2 * (m : ℝ)) = (1 / (2 * (m : ℝ))) * δ by ring]

/-- Appendix J.3(d) swap helper: when `E_A` and `E_B` swap across rank `j`, the design
evaluation on `E_A` agrees with `steinerPoint (projCC G A_u)` on `G = E_A ∩ E_B`. -/
private lemma large_Y_to_stG {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {u : List Bool} (hu : u.length + 1 < m) {N G : Finset (Fin m)}
    {A B : CompactConvex m} {E_A E_B : Finset (Fin m)}
    (hNA : tailSet A (pathState m Λ u).start = N) (hNB : tailSet B (pathState m Λ u).start = N)
    (hEB_def : E_B = rankBlock B ((pathState m Λ u).start, u.length + 1))
    (hGA : G ⊆ E_A) (hinter : E_A ∩ E_B = G) (hEAN : E_A ⊆ N)
    (hHAB : EucHausdorffOn N (prefixSlice hm hΛ u A) (prefixSlice hm hΛ u B) (Real.exp 1 * δ))
    (hAscale : sortedHalfWidth A ⟨(pathState m Λ u).start,
      lt_of_le_of_lt (pathState_inv hm hΛ u).1 (by omega)⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ)
    (hBtiny : sortedHalfWidth B ⟨u.length + 1, hu⟩ < δ / (8 * (m : ℝ) * Real.sqrt m))
    {YA : Fin m → ℝ} (hEA_pos : 1 ≤ E_A.card)
    (hYA_proj : projVec E_A YA = (chosenDesign m hm Λ hΛ E_A.card hEA_pos).eval
      (projCC E_A (prefixSlice hm hΛ u A))) :
    eucNorm (projVec G YA - steinerPoint (projCC G (prefixSlice hm hΛ u A))) ≤
      (286 / 100 : ℝ) * Real.sqrt m * δ + δ / (2 * (m : ℝ)) := by
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have he : Real.exp 1 ≤ 279 / 100 := exp_one_le_279_div_100
  set A_u := prefixSlice hm hΛ u A
  set B_u := prefixSlice hm hΛ u B
  have hAu_sub : A_u.carrier ⊆ A.carrier := sliceBlocks_carrier_subset _ _ _
  have hBu_sub : B_u.carrier ⊆ B.carrier := sliceBlocks_carrier_subset _ _ _
  have hEA_tail : E_A ⊆ tailSet A start := hNA.symm ▸ hEAN
  have herrA := design_err_of_scale hm hΛ hAu_sub hstart_lt hEA_pos hEA_tail hδ.le hAscale
  have hcirc_F : ∀ x ∈ A_u.carrier,
      eucNorm (projVec (E_A \ G) (x - coordMid B)) ≤ (286 / 100 : ℝ) * δ := by
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hHAB.1 (projVec N x) ⟨x, hx, rfl⟩
    have hxy_F : eucNorm (projVec (E_A \ G) (x - y)) ≤ Real.exp 1 * δ := by
      have hsub_FN : E_A \ G ⊆ N := Finset.Subset.trans Finset.sdiff_subset hEAN
      have hle : eucNorm (projVec (E_A \ G) (x - y)) ≤ eucNorm (projVec N (x - y)) := by
        unfold eucNorm; apply Real.sqrt_le_sqrt
        rw [eucNormSq_projVec, eucNormSq_projVec]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_FN fun _ _ _ => sq_nonneg _
      exact le_trans hle hxy
    have hF_sub_Btail : E_A \ G ⊆ tailSet B (j + 1) := fun i hi => by
      obtain ⟨hiEA, hiG⟩ := Finset.mem_sdiff.mp hi
      have hiN : i ∈ N := hEAN hiEA
      have hiB_start : i ∈ tailSet B start := hNB.symm ▸ hiN
      have hi_not_EB : i ∉ E_B := by
        intro hiEB
        exact hiG (hinter ▸ Finset.mem_inter.mpr ⟨hiEA, hiEB⟩)
      have h1 := (tailSet_mem_iff B start i).mp hiB_start
      have h2 := mt (rankBlock_mem_iff B (start, j + 1) i).mpr (hEB_def ▸ hi_not_EB)
      exact (tailSet_mem_iff B (j + 1) i).mpr (by omega)
    have hy_circ := tail_circ_of_rank hBu_sub hu hF_sub_Btail y hy
    have hF_card : ((E_A \ G).card : ℝ) ≤ (m : ℝ) := by
      have : (E_A \ G).card ≤ m := by simpa using Finset.card_le_univ (E_A \ G)
      exact_mod_cast this
    have hy_tiny : eucNorm (projVec (E_A \ G) (y - coordMid B)) ≤ (1 / 16 : ℝ) * δ := by
      calc eucNorm (projVec (E_A \ G) (y - coordMid B))
          ≤ Real.sqrt (E_A \ G).card * sortedHalfWidth B ⟨j + 1, hu⟩ := hy_circ
        _ ≤ Real.sqrt m * (δ / (8 * (m : ℝ) * Real.sqrt m)) :=
            mul_le_mul (Real.sqrt_le_sqrt hF_card) hBtiny.le (sortedHalfWidth_nonneg B _)
              (Real.sqrt_nonneg m)
        _ = δ / (8 * (m : ℝ)) := by
            have hrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hrt_ne, hm_pos.ne']; ring
        _ ≤ (1 / 16 : ℝ) * δ := by
            rw [div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_right hm2 hδ.le]
    have htr := eucNorm_sub_le_trans (projVec (E_A \ G) x) (projVec (E_A \ G) y)
      (projVec (E_A \ G) (coordMid B))
    have e1 : projVec (E_A \ G) (x - coordMid B) = projVec (E_A \ G) x - projVec (E_A \ G) (coordMid B) := rfl
    have e2 : projVec (E_A \ G) (x - y) = projVec (E_A \ G) x - projVec (E_A \ G) y := rfl
    have e3 : projVec (E_A \ G) (y - coordMid B) = projVec (E_A \ G) y - projVec (E_A \ G) (coordMid B) := rfl
    rw [e1]; rw [e2] at hxy_F; rw [e3] at hy_tiny
    have heδ : Real.exp 1 * δ ≤ (279 / 100 : ℝ) * δ := mul_le_mul_of_nonneg_right he hδ.le
    linarith [htr, hxy_F, hy_tiny, heδ]
  have hdisc := steinerPoint_projCC_sub_discrepancy hGA A_u (coordMid B) (by positivity) hcirc_F
  have hEA_card : (E_A.card : ℝ) ≤ (m : ℝ) := by
    have : E_A.card ≤ m := by simpa using Finset.card_le_univ E_A
    exact_mod_cast this
  have hcEA : steinerConst E_A.card ≤ Real.sqrt m :=
    le_trans (steinerConst_le_sqrt E_A.card) (Real.sqrt_le_sqrt hEA_card)
  have hYA_G : projVec G YA = projVec G (liftVec E_A ((chosenDesign m hm Λ hΛ E_A.card hEA_pos).eval
      (projCC E_A A_u)) 0) := by
    funext r
    have hrEA : G.orderEmbOfFin rfl r ∈ E_A := hGA (Finset.orderEmbOfFin_mem G rfl r)
    have h1 := congrFun (liftVec_projVec_self E_A YA) (G.orderEmbOfFin rfl r)
    simp only [projVec] at h1 ⊢
    rw [hYA_proj] at h1
    unfold liftVec at h1 ⊢
    rw [dif_pos hrEA] at h1 ⊢
    exact h1.symm
  have hlift_err : eucNorm (projVec G YA -
      projVec G (liftVec E_A (steinerPoint (projCC E_A A_u)) 0)) ≤ δ / (2 * (m : ℝ)) := by
    rw [hYA_G]
    set d := (chosenDesign m hm Λ hΛ E_A.card hEA_pos).eval (projCC E_A A_u) -
      steinerPoint (projCC E_A A_u)
    have heq : projVec G (liftVec E_A ((chosenDesign m hm Λ hΛ E_A.card hEA_pos).eval
        (projCC E_A A_u)) 0) -
        projVec G (liftVec E_A (steinerPoint (projCC E_A A_u)) 0) =
        projVec G (liftVec E_A d 0) := by
      funext r
      have hrEA : G.orderEmbOfFin rfl r ∈ E_A := hGA (Finset.orderEmbOfFin_mem G rfl r)
      simp only [d, projVec, Pi.sub_apply, liftVec, dif_pos hrEA]
    rw [heq]
    have hle : eucNorm (projVec G (liftVec E_A d 0)) ≤ eucNorm d := by
      unfold eucNorm; apply Real.sqrt_le_sqrt
      rw [eucNormSq_projVec]
      calc ∑ i ∈ G, (liftVec E_A d 0 i) ^ 2
          ≤ ∑ i ∈ E_A, (liftVec E_A d 0 i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hGA fun _ _ _ => sq_nonneg _
        _ = eucNormSq (projVec E_A (liftVec E_A d 0)) := (eucNormSq_projVec _ _).symm
        _ = eucNormSq d := by rw [projVec_liftVec]
    exact le_trans hle herrA
  have htr := eucNorm_sub_le_trans (projVec G YA)
    (projVec G (liftVec E_A (steinerPoint (projCC E_A A_u)) 0)) (steinerPoint (projCC G A_u))
  have hdisc2 : steinerConst E_A.card * ((286 / 100 : ℝ) * δ) ≤ (286 / 100 : ℝ) * Real.sqrt m * δ := by
    have h1 := mul_le_mul_of_nonneg_right hcEA (by positivity : 0 ≤ (286 / 100 : ℝ) * δ)
    linarith [h1]
  linarith [htr, hlift_err, hdisc, hdisc2]

/-- Appendix J.3(d): Direct self-comparison of the cut-at-`j` branch when both `χ_K, χ_L > 0`. -/
private lemma large_Y_diff {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {rem : ℕ} {u : List Bool} (hlen : rem + 1 + u.length = m - 1)
    {K L : CompactConvex m} (hKbox : InBoxClass m Λ K) (hLbox : InBoxClass m Λ L)
    (hH : EucHausdorffLe K L δ) (hvalK : PaddedValid Λ u K) (hvalL : PaddedValid Λ u L)
    (hN_eq : tailSet L (pathState m Λ u).start = tailSet K (pathState m Λ u).start)
    (hH_tail : EucHausdorffOn (tailSet K (pathState m Λ u).start)
      (prefixSlice hm hΛ u K) (prefixSlice hm hΛ u L) (Real.exp 1 * δ))
    (hpref_sq : ∀ xK ∈ (prefixSlice hm hΛ u K).carrier, ∀ xL ∈ (prefixSlice hm hΛ u L).carrier,
      eucNormSq (projVec (Finset.univ \ tailSet K (pathState m Λ u).start) (xK - xL)) ≤
        (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2)
    (hKL_5δ : sortedHalfWidth K ⟨u.length + 1, by omega⟩ < 5 * δ ∧
      sortedHalfWidth L ⟨u.length + 1, by omega⟩ < 5 * δ)
    (hchiK_pos : 0 < cutWeight m hm Λ u K) (hchiL_pos : 0 < cutWeight m hm Λ u L) :
    eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K -
      PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) L) ≤
      ((212 / 10 : ℝ) * Real.sqrt m + 33 / 10) * δ := by
  have hu : u.length + 1 < m := by omega
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_eq : (parsePath u).2 = start := (pathState_parsePath m Λ u).2.symm
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have he : Real.exp 1 ≤ 279 / 100 := exp_one_le_279_div_100
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set N := tailSet K start
  set K_u := prefixSlice hm hΛ u K
  set L_u := prefixSlice hm hΛ u L
  have hKu_sub : K_u.carrier ⊆ K.carrier := sliceBlocks_carrier_subset _ _ _
  have hLu_sub : L_u.carrier ⊆ L.carrier := sliceBlocks_carrier_subset _ _ _
  set YK := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K
  set YL := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) L
  have hvalKT := paddedValid_true_of_chi_pos hm hΛ hvalK hchiK_pos
  have hvalLT := paddedValid_true_of_chi_pos hm hΛ hvalL hchiL_pos
  set EK := rankBlock K (start, j + 1)
  set EL := rankBlock L (start, j + 1)
  have hEK_card : EK.card = j + 1 - start := rankBlock_card K (by omega) (by omega)
  have hEL_card : EL.card = j + 1 - start := rankBlock_card L (by omega) (by omega)
  have hEK_pos : 1 ≤ EK.card := by omega
  have hEL_pos : 1 ≤ EL.card := by omega
  have hEK_sub_N : EK ⊆ N := fun i hi =>
    (tailSet_mem_iff K start i).mpr ((rankBlock_mem_iff K (start, j + 1) i).mp hi).1
  have hEL_sub_N : EL ⊆ N := fun i hi =>
    hN_eq ▸ (tailSet_mem_iff L start i).mpr ((rankBlock_mem_iff L (start, j + 1) i).mp hi).1
  have hpYK := evalTree_true_proj_block hm hΛ (rem := rem) (by omega) hKbox hvalKT (by rwa [hstart_eq])
  have hpYL := evalTree_true_proj_block hm hΛ (rem := rem) (by omega) hLbox hvalLT (by rwa [hstart_eq])
  have hYK_mem : YK ∈ K_u.carrier := hpYK.1
  have hYL_mem : YL ∈ L_u.carrier := hpYL.1
  have hEK_eq : rankBlock K ((parsePath u).2, u.length + 1) = EK := by rw [hstart_eq]
  have hEL_eq : rankBlock L ((parsePath u).2, u.length + 1) = EL := by rw [hstart_eq]
  have hYK_proj : projVec EK YK = (chosenDesign m hm Λ hΛ EK.card hEK_pos).eval (projCC EK K_u) :=
    projVec_eval_congr hm hΛ (by rwa [hEK_eq]) hEK_pos hEK_eq hpYK.2
  have hYL_proj : projVec EL YL = (chosenDesign m hm Λ hΛ EL.card hEL_pos).eval (projCC EL L_u) :=
    projVec_eval_congr hm hΛ (by rwa [hEL_eq]) hEL_pos hEL_eq hpYL.2
  set G := EK ∩ EL
  have hG_sub_EK : G ⊆ EK := Finset.inter_subset_left
  have hG_sub_EL : G ⊆ EL := Finset.inter_subset_right
  have hG_sub_N : G ⊆ N := Finset.Subset.trans hG_sub_EK hEK_sub_N
  have hQ_width : ∀ t ∈ N \ G, halfWidth L t < 6 * δ := by
    intro t ht
    obtain ⟨htN, htG⟩ := Finset.mem_sdiff.mp ht
    have hnot : t ∉ EK ∨ t ∉ EL := by
      by_contra hboth; push_neg at hboth
      exact htG (Finset.mem_inter.mpr hboth)
    rcases hnot with htEK | htEL
    · have hrankK : j + 1 ≤ ((sortedOrder K).symm t).val := by
        have h1 := (tailSet_mem_iff K start t).mp htN
        have h2 := mt (rankBlock_mem_iff K (start, j + 1) t).mpr htEK
        omega
      have hKt : halfWidth K t ≤ sortedHalfWidth K ⟨j + 1, hu⟩ := by
        have := sortedHalfWidth_antitone K (show (⟨j + 1, hu⟩ : Fin m) ≤ (sortedOrder K).symm t from hrankK)
        simpa [sortedHalfWidth] using this
      have hd := (abs_le.mp (abs_halfWidth_sub_le hH t)).1
      linarith [hKL_5δ.1]
    · have htNL : t ∈ tailSet L start := hN_eq.symm ▸ htN
      have hrankL : j + 1 ≤ ((sortedOrder L).symm t).val := by
        have h1 := (tailSet_mem_iff L start t).mp htNL
        have h2 := mt (rankBlock_mem_iff L (start, j + 1) t).mpr htEL
        omega
      have hLt : halfWidth L t ≤ sortedHalfWidth L ⟨j + 1, hu⟩ := by
        have := sortedHalfWidth_antitone L (show (⟨j + 1, hu⟩ : Fin m) ≤ (sortedOrder L).symm t from hrankL)
        simpa [sortedHalfWidth] using this
      linarith [hKL_5δ.2]
  have hQ_diff : eucNorm (projVec (N \ G) (YK - YL)) ≤ (12 * Real.sqrt m + Real.exp 1) * δ := by
    obtain ⟨_, ⟨yL, hyL, rfl⟩, hdist⟩ := hH_tail.1 (projVec N YK) ⟨YK, hYK_mem, rfl⟩
    have hYK_yL : eucNorm (projVec (N \ G) (YK - yL)) ≤ Real.exp 1 * δ := by
      have hle : eucNorm (projVec (N \ G) (YK - yL)) ≤ eucNorm (projVec N (YK - yL)) := by
        unfold eucNorm; apply Real.sqrt_le_sqrt
        rw [eucNormSq_projVec, eucNormSq_projVec]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
      exact le_trans hle hdist
    have hyL_YL : eucNorm (projVec (N \ G) (yL - YL)) ≤ 12 * Real.sqrt m * δ := by
      have hsq : eucNormSq (projVec (N \ G) (yL - YL)) ≤ (12 * Real.sqrt m * δ) ^ 2 := by
        rw [eucNormSq_projVec]
        calc ∑ i ∈ N \ G, (yL i - YL i) ^ 2
            ≤ ∑ _i ∈ N \ G, (12 * δ) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have h1 := abs_sub_le_two_halfWidth L i (hLu_sub hyL) (hLu_sub hYL_mem)
              have h2 := hQ_width i hi
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
          _ = ((N \ G).card : ℝ) * (12 * δ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * (12 * δ) ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              have : (N \ G).card ≤ m := by simpa using Finset.card_le_univ (N \ G)
              exact_mod_cast this
          _ = (12 * Real.sqrt m * δ) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
      rw [eucNorm, ← Real.sqrt_sq (by positivity : 0 ≤ 12 * Real.sqrt m * δ)]
      exact Real.sqrt_le_sqrt hsq
    have htr := eucNorm_sub_le_trans (projVec (N \ G) YK) (projVec (N \ G) yL) (projVec (N \ G) YL)
    change eucNorm (projVec (N \ G) YK - projVec (N \ G) yL) ≤ Real.exp 1 * δ at hYK_yL
    change eucNorm (projVec (N \ G) yL - projVec (N \ G) YL) ≤ 12 * Real.sqrt m * δ at hyL_YL
    change eucNorm (projVec (N \ G) YK - projVec (N \ G) YL) ≤ (12 * Real.sqrt m + Real.exp 1) * δ
    linarith [htr, hYK_yL, hyL_YL]
  have hG_diff : eucNorm (projVec G (YK - YL)) ≤ (851 / 100 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ) := by
    by_cases hswap : EK = EL
    · have hGE : G = EK := by simp [G, hswap]
      have hG_pos : 1 ≤ G.card := by rw [hGE]; exact hEK_pos
      have hYK_G : projVec G YK = (chosenDesign m hm Λ hΛ G.card hG_pos).eval (projCC G K_u) :=
        projVec_eval_congr hm hΛ hEK_pos hG_pos hGE.symm hYK_proj
      have hYL_G : projVec G YL = (chosenDesign m hm Λ hΛ G.card hG_pos).eval (projCC G L_u) :=
        projVec_eval_congr hm hΛ hEL_pos hG_pos (hGE.trans hswap).symm hYL_proj
      have hH_G : EucHausdorffLe (projCC G K_u) (projCC G L_u) (Real.exp 1 * δ) :=
        eucHausdorffOn_subset hG_sub_N hH_tail
      have hlip := (chosenDesign m hm Λ hΛ G.card hG_pos).eval_lipschitz
        (mul_nonneg he0 hδ.le) (designTol_pos hm hΛ).le hH_G
      have hdiff_G : projVec G (YK - YL) = projVec G YK - projVec G YL := rfl
      rw [hdiff_G, hYK_G, hYL_G]
      have hG_card : (G.card : ℝ) ≤ (m : ℝ) := by
        have : G.card ≤ m := by simpa using Finset.card_le_univ G
        exact_mod_cast this
      have hcG : steinerConst G.card ≤ Real.sqrt m :=
        le_trans (steinerConst_le_sqrt G.card) (Real.sqrt_le_sqrt hG_card)
      have hηG : (G.card : ℝ) * designTol m hm Λ ≤ 1 / (m : ℝ) := by
        calc (G.card : ℝ) * designTol m hm Λ
            ≤ (m : ℝ) * (1 / ((m : ℝ) ^ 2)) :=
              mul_le_mul hG_card (designTol_le_inv_sq hm Λ) (designTol_pos hm hΛ).le hm_pos.le
          _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
      have h1m : (1 / (m : ℝ)) * Real.exp 1 ≤ (279 / 200 : ℝ) * Real.sqrt m := by
        have hrt : 1 ≤ Real.sqrt m := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have h12 : 1 / (m : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hm2
        calc (1 / (m : ℝ)) * Real.exp 1
            ≤ (1 / 2 : ℝ) * (279 / 100 : ℝ) := mul_le_mul h12 he he0 (by norm_num)
          _ = (279 / 200 : ℝ) * 1 := by ring
          _ ≤ (279 / 200 : ℝ) * Real.sqrt m := mul_le_mul_of_nonneg_left hrt (by norm_num)
      have htot : (steinerConst G.card + (G.card : ℝ) * designTol m hm Λ) * Real.exp 1 ≤
          (851 / 100 : ℝ) * Real.sqrt m := by
        have h1 : steinerConst G.card * Real.exp 1 ≤ Real.sqrt m * (279 / 100 : ℝ) :=
          mul_le_mul hcG he he0 (Real.sqrt_nonneg m)
        have h2 : ((G.card : ℝ) * designTol m hm Λ) * Real.exp 1 ≤ (1 / (m : ℝ)) * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hηG he0
        linarith [Real.sqrt_nonneg m]
      have h0 : 0 ≤ δ / (m : ℝ) := by positivity
      calc eucNorm ((chosenDesign m hm Λ hΛ G.card hG_pos).eval (projCC G K_u) -
            (chosenDesign m hm Λ hΛ G.card hG_pos).eval (projCC G L_u))
          ≤ (steinerConst G.card + (G.card : ℝ) * designTol m hm Λ) * (Real.exp 1 * δ) := hlip
        _ = ((steinerConst G.card + (G.card : ℝ) * designTol m hm Λ) * Real.exp 1) * δ := by ring
        _ ≤ (851 / 100 : ℝ) * Real.sqrt m * δ := mul_le_mul_of_nonneg_right htot hδ.le
        _ ≤ (851 / 100 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ) := by linarith
    · have hswap_bounds : ∀ (A B : CompactConvex m),
          EucHausdorffLe A B δ → PaddedValid Λ (true :: u) A →
          tailSet A start = N → tailSet B start = N →
          sortedHalfWidth B ⟨j + 1, hu⟩ < 5 * δ →
          rankBlock A (start, j + 1) ≠ rankBlock B (start, j + 1) →
          sortedHalfWidth A ⟨j, by omega⟩ < 6 * δ ∧
          sortedHalfWidth A ⟨j + 1, hu⟩ < δ / (8 * (m : ℝ) * Real.sqrt m) := by
        intro A B hAB hvalAT hNA hNB hB5 hne
        have hcard_eq : (rankBlock A (start, j + 1)).card = (rankBlock B (start, j + 1)).card := by
          rw [rankBlock_card A (by omega) (by omega), rankBlock_card B (by omega) (by omega)]
        have hex_t : ∃ t ∈ rankBlock A (start, j + 1), t ∉ rankBlock B (start, j + 1) := by
          by_contra hnot; push_neg at hnot
          exact hne (Finset.eq_of_subset_of_card_le hnot hcard_eq.ge)
        obtain ⟨t, htA, htB⟩ := hex_t
        have hAj_le : sortedHalfWidth A ⟨j, by omega⟩ ≤ halfWidth A t := by
          have h1 := (rankBlock_mem_iff A (start, j + 1) t).mp htA
          have := sortedHalfWidth_antitone A (show (sortedOrder A).symm t ≤ ⟨j, by omega⟩ by
            show ((sortedOrder A).symm t).val ≤ j; omega)
          simpa [sortedHalfWidth] using this
        have htB_tail : j + 1 ≤ ((sortedOrder B).symm t).val := by
          have h1 : t ∈ tailSet B start := by
            rw [hNB, ← hNA]; exact (tailSet_mem_iff A start t).mpr ((rankBlock_mem_iff A (start, j + 1) t).mp htA).1
          have h2 := (tailSet_mem_iff B start t).mp h1
          have h3 := mt (rankBlock_mem_iff B (start, j + 1) t).mpr htB
          omega
        have hBt_le : halfWidth B t ≤ sortedHalfWidth B ⟨j + 1, hu⟩ := by
          have := sortedHalfWidth_antitone B (show (⟨j + 1, hu⟩ : Fin m) ≤ (sortedOrder B).symm t from htB_tail)
          simpa [sortedHalfWidth] using this
        have hdt := (abs_le.mp (abs_halfWidth_sub_le hAB t)).2
        have hAj6 : sortedHalfWidth A ⟨j, by omega⟩ < 6 * δ := by linarith
        refine ⟨hAj6, ?_⟩
        have hcut := hvalAT.2 hu
        simp only [reduceIte] at hcut
        rcases hcut with hz | hA_lt
        · rw [hz]; positivity
        · have hA48 := threshAOf_ge_48_m_sqrt hm hΛ u
          have h1 : 48 * (m : ℝ) * Real.sqrt m * sortedHalfWidth A ⟨j + 1, hu⟩ < 6 * δ := by
            have := mul_le_mul_of_nonneg_right hA48 (sortedHalfWidth_nonneg A ⟨j + 1, hu⟩)
            linarith
          rw [lt_div_iff₀ (by positivity)]
          linarith
      obtain ⟨hKj6, hKj1_tiny⟩ := hswap_bounds K L hH hvalKT rfl hN_eq hKL_5δ.2 hswap
      obtain ⟨hLj6, hLj1_tiny⟩ := hswap_bounds L K hH.symm hvalLT hN_eq rfl hKL_5δ.1 (Ne.symm hswap)
      have hscale_of_6 : ∀ (M : CompactConvex m), PaddedValid Λ u M →
          sortedHalfWidth M ⟨j, by omega⟩ < 6 * δ →
          sortedHalfWidth M ⟨start, hstart_lt⟩ ≤ M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by
        intro M hvalM hM6
        have hrat := curBlock_ratio_of_paddedValid hm hΛ (by omega : j < m) hvalM
        have hprodM := curProd_le_M_max hm hΛ (by omega : j < m)
        have hB_ge1 : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
        have hM_le : (pathState m Λ u).curProd ≤ M_max m hm Λ :=
          le_trans hprodM (pow_le_pow_right₀ (by linarith) (by omega))
        have h6_le : 6 * δ ≤ (5 * (B_max m hm Λ : ℝ) + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
        calc sortedHalfWidth M ⟨start, hstart_lt⟩
            ≤ (pathState m Λ u).curProd * sortedHalfWidth M ⟨j, by omega⟩ := hrat
          _ ≤ M_max m hm Λ * ((5 * (B_max m hm Λ : ℝ) + 1) * δ) :=
              mul_le_mul hM_le (le_trans hM6.le h6_le) (sortedHalfWidth_nonneg M _)
                (by linarith [one_le_M_max hm hΛ])
          _ = M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by ring
      have hKscale := hscale_of_6 K hvalK hKj6
      have hLscale := hscale_of_6 L hvalL hLj6
      have hK_G := large_Y_to_stG hm hΛ hδ hu rfl hN_eq rfl hG_sub_EK rfl hEK_sub_N hH_tail
        hKscale hLj1_tiny hEK_pos hYK_proj
      have hL_G := large_Y_to_stG hm hΛ hδ hu hN_eq rfl rfl hG_sub_EL (Finset.inter_comm EL EK)
        hEL_sub_N hH_tail.symm hLscale hKj1_tiny hEL_pos hYL_proj
      have hstG_lip := steinerPoint_lipschitz (mul_nonneg he0 hδ.le) (eucHausdorffOn_subset hG_sub_N hH_tail)
      have hG_card : (G.card : ℝ) ≤ (m : ℝ) := by
        have : G.card ≤ m := by simpa using Finset.card_le_univ G
        exact_mod_cast this
      have hcG : steinerConst G.card ≤ Real.sqrt m :=
        le_trans (steinerConst_le_sqrt G.card) (Real.sqrt_le_sqrt hG_card)
      have hstG_le : eucNorm (steinerPoint (projCC G K_u) - steinerPoint (projCC G L_u)) ≤
          (279 / 100 : ℝ) * Real.sqrt m * δ := by
        have h1 : steinerConst G.card * (Real.exp 1 * δ) ≤ Real.sqrt m * ((279 / 100 : ℝ) * δ) :=
          mul_le_mul hcG (mul_le_mul_of_nonneg_right he hδ.le) (mul_nonneg he0 hδ.le) (Real.sqrt_nonneg m)
        linarith
      have hdiff_G : projVec G (YK - YL) = projVec G YK - projVec G YL := rfl
      rw [hdiff_G]
      have ht1 := eucNorm_sub_le_trans (projVec G YK) (steinerPoint (projCC G K_u)) (projVec G YL)
      have ht2 := eucNorm_sub_le_trans (steinerPoint (projCC G K_u)) (steinerPoint (projCC G L_u)) (projVec G YL)
      rw [eucNorm_sub_rev (steinerPoint (projCC G L_u))] at ht2
      have hsum_err : δ / (2 * (m : ℝ)) + δ / (2 * (m : ℝ)) = δ / (m : ℝ) := by ring
      linarith
  have hsp := eucNormSq_split_three N G hG_sub_N (YK - YL)
  have hpref_Y := hpref_sq YK hYK_mem YL hYL_mem
  have hPG_sq : eucNormSq (projVec (Finset.univ \ N) (YK - YL)) + eucNormSq (projVec G (YK - YL)) ≤
      ((851 / 100 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ)) ^ 2 +
      (Real.sqrt (12 * (m : ℝ)) * δ) ^ 2 := by
    have h1 : eucNormSq (projVec (Finset.univ \ N) (YK - YL)) ≤ (Real.sqrt (12 * (m : ℝ)) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hm_pos.le)]
      have he12 : (Real.exp 1) ^ 2 * (3 / 2 : ℝ) ≤ 12 := by
        have hsqe : (Real.exp 1) ^ 2 ≤ (279 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ he0 he 2
        linarith only [hsqe]
      have hmd : 0 ≤ (m : ℝ) * δ ^ 2 := mul_nonneg hm_pos.le (sq_nonneg δ)
      calc eucNormSq (projVec (Finset.univ \ N) (YK - YL))
          ≤ (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2 := hpref_Y
        _ = ((Real.exp 1) ^ 2 * (3 / 2 : ℝ)) * ((m : ℝ) * δ ^ 2) := by ring
        _ ≤ 12 * ((m : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_right he12 hmd
        _ = 12 * (m : ℝ) * δ ^ 2 := by ring
    have h2 : eucNormSq (projVec G (YK - YL)) ≤
        ((851 / 100 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ)) ^ 2 := by
      rw [← eucNorm_sq]; exact pow_le_pow_left₀ (eucNorm_nonneg _) hG_diff 2
    linarith only [h1, h2]
  have hPG_norm : Real.sqrt (eucNormSq (projVec (Finset.univ \ N) (YK - YL)) +
      eucNormSq (projVec G (YK - YL))) ≤ (92 / 10 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ) := by
    have h92 : ((851 / 100 : ℝ) * Real.sqrt m * δ) ^ 2 + (Real.sqrt (12 * (m : ℝ)) * δ) ^ 2 ≤
        ((92 / 10 : ℝ) * Real.sqrt m * δ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hm_pos.le),
        mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hnum : (851 / 100 : ℝ) ^ 2 + 12 ≤ (92 / 10 : ℝ) ^ 2 := by norm_num
      have hmd : 0 ≤ (m : ℝ) * δ ^ 2 := mul_nonneg hm_pos.le (sq_nonneg δ)
      calc (851 / 100 : ℝ) ^ 2 * (m : ℝ) * δ ^ 2 + 12 * (m : ℝ) * δ ^ 2
          = ((851 / 100 : ℝ) ^ 2 + 12) * ((m : ℝ) * δ ^ 2) := by ring
        _ ≤ (92 / 10 : ℝ) ^ 2 * ((m : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_right hnum hmd
        _ = (92 / 10 : ℝ) ^ 2 * (m : ℝ) * δ ^ 2 := by ring
    have ha0 : 0 ≤ (851 / 100 : ℝ) * Real.sqrt m * δ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) hδ.le
    have hb0 : 0 ≤ Real.sqrt (12 * (m : ℝ)) * δ := mul_nonneg (Real.sqrt_nonneg _) hδ.le
    have hc0 : 0 ≤ δ / (m : ℝ) := div_nonneg hδ.le hm_pos.le
    calc Real.sqrt (eucNormSq (projVec (Finset.univ \ N) (YK - YL)) +
          eucNormSq (projVec G (YK - YL)))
        ≤ Real.sqrt (((851 / 100 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ)) ^ 2 +
            (Real.sqrt (12 * (m : ℝ)) * δ) ^ 2) := Real.sqrt_le_sqrt hPG_sq
      _ ≤ Real.sqrt (((851 / 100 : ℝ) * Real.sqrt m * δ) ^ 2 +
            (Real.sqrt (12 * (m : ℝ)) * δ) ^ 2) + δ / (m : ℝ) :=
          sqrt_add_sq_add_le ha0 hb0 hc0
      _ ≤ (92 / 10 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ) := by
          apply add_le_add_right
          conv_rhs => rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg m)) hδ.le)]
          exact Real.sqrt_le_sqrt h92
  have hadd_sqrt : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    intro a b ha hb
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    apply Real.sqrt_le_sqrt
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have h0 : 0 ≤ 2 * Real.sqrt a * Real.sqrt b :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)
    linarith only [h0]
  have hδm : δ / (m : ℝ) ≤ (1 / 2 : ℝ) * δ := by
    rw [div_le_iff₀ hm_pos]
    have h0 := mul_le_mul_of_nonneg_right hm2 hδ.le
    linarith only [h0]
  have heδ : Real.exp 1 * δ ≤ (279 / 100 : ℝ) * δ := mul_le_mul_of_nonneg_right he hδ.le
  calc eucNorm (YK - YL) = Real.sqrt (eucNormSq (YK - YL)) := rfl
    _ = Real.sqrt ((eucNormSq (projVec (Finset.univ \ N) (YK - YL)) +
          eucNormSq (projVec G (YK - YL))) + eucNormSq (projVec (N \ G) (YK - YL))) := by rw [hsp]
    _ ≤ Real.sqrt (eucNormSq (projVec (Finset.univ \ N) (YK - YL)) +
          eucNormSq (projVec G (YK - YL))) + eucNorm (projVec (N \ G) (YK - YL)) :=
        hadd_sqrt _ _ (add_nonneg (eucNormSq_nonneg _) (eucNormSq_nonneg _)) (eucNormSq_nonneg _)
    _ ≤ ((92 / 10 : ℝ) * Real.sqrt m * δ + δ / (m : ℝ)) +
          (12 * Real.sqrt m + Real.exp 1) * δ := add_le_add hPG_norm hQ_diff
    _ ≤ ((212 / 10 : ℝ) * Real.sqrt m + 33 / 10) * δ := by linarith only [hδm, heδ, hδ]

/-- Appendix J.3(f): Octave-weighted cross term `(χ_K - χ_L) * ‖Y(K) - RefK‖ ≤ (3/2) * δ`. -/
private lemma large_YK_RefK_cross {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {rem : ℕ} {u : List Bool} (hlen : rem + 1 + u.length = m - 1)
    {K L : CompactConvex m} {RefK : Fin m → ℝ}
    (hKbox : InBoxClass m Λ K) (hH : EucHausdorffLe K L δ)
    (hvalK : PaddedValid Λ u K) (hvalL : PaddedValid Λ u L)
    (hRefK_mem : RefK ∈ (prefixSlice hm hΛ u K).carrier)
    (hRefK_proj : projVec (tailSet K (pathState m Λ u).start) RefK =
      steinerPoint (projCC (tailSet K (pathState m Λ u).start) (prefixSlice hm hΛ u K)))
    (hKL_5δ : sortedHalfWidth K ⟨u.length + 1, by omega⟩ < 5 * δ ∧
      sortedHalfWidth L ⟨u.length + 1, by omega⟩ < 5 * δ)
    (hw_lt : cutWeight m hm Λ u L < cutWeight m hm Λ u K) :
    (cutWeight m hm Λ u K - cutWeight m hm Λ u L) *
      eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K - RefK) ≤
      (3 / 2 : ℝ) * δ := by
  have hu : u.length + 1 < m := by omega
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_eq : (parsePath u).2 = start := (pathState_parsePath m Λ u).2.symm
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set wK := cutWeight m hm Λ u K
  set wL := cutWeight m hm Λ u L
  set YK := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K
  have hwK0 : 0 ≤ wK := (cutWeight_bounds hm Λ u K).1
  have hwK1 : wK ≤ 1 := (cutWeight_bounds hm Λ u K).2
  have hwL0 : 0 ≤ wL := (cutWeight_bounds hm Λ u L).1
  have hwK_pos : 0 < wK := lt_of_le_of_lt hwL0 hw_lt
  have hwL_lt1 : wL < 1 := lt_of_lt_of_le hw_lt hwK1
  have hvalKT := paddedValid_true_of_chi_pos hm hΛ hvalK hwK_pos
  have hvalLF := paddedValid_false_of_chi_lt_one hm hΛ hvalL hwL_lt1
  have hLlo_pos : 0 < sortedHalfWidth L ⟨j + 1, hu⟩ := (hvalLF.2 hu).1
  have hLhi_lt : sortedHalfWidth L ⟨j, by omega⟩ <
      (threshBOf m Λ (pathState m Λ u) j : ℝ) * sortedHalfWidth L ⟨j + 1, hu⟩ := by
    by_contra hge; push_neg at hge
    have h1 : (threshAOf m Λ (pathState m Λ u) j : ℝ) * (2 : ℝ) ^ J_nat m *
        sortedHalfWidth L ⟨j + 1, hu⟩ ≤ sortedHalfWidth L ⟨j, by omega⟩ := by
      have heqB : (threshAOf m Λ (pathState m Λ u) j : ℝ) * (2 : ℝ) ^ J_nat m =
          (threshBOf m Λ (pathState m Λ u) j : ℝ) := by
        unfold threshBOf; push_cast; ring
      rw [heqB]; exact hge
    have hchi1 := PolynomialCore.octaveChi_eq_one_of_ge
      (threshAOf m Λ (pathState m Λ u) j : ℝ) (threshAOf_pos hm hΛ u)
      (J_nat m) (one_le_J_nat hm) hLlo_pos h1
    have : wL = 1 := by dsimp [wL, cutWeight]; rw [dif_pos hu]; exact hchi1
    linarith
  have hKscale : sortedHalfWidth K ⟨start, hstart_lt⟩ ≤
      M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by
    have hrat := curBlock_ratio_of_paddedValid hm hΛ (by omega : j < m) hvalK
    have hprodM := curProd_le_M_max hm hΛ (by omega : j < m)
    have hB_ge1 : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
    have hM_le : (pathState m Λ u).curProd ≤ M_max m hm Λ :=
      le_trans hprodM (pow_le_pow_right₀ (by linarith) (by omega))
    have hBle : (threshBOf m Λ (pathState m Λ u) j : ℝ) ≤ (B_max m hm Λ : ℝ) := by
      exact_mod_cast threshBOf_le_B_max hm Λ (by omega)
    have hB0 : (0 : ℝ) ≤ (B_max m hm Λ : ℝ) := Nat.cast_nonneg _
    have hL5B : sortedHalfWidth L ⟨j, by omega⟩ ≤ 5 * (B_max m hm Λ : ℝ) * δ := by
      have := mul_le_mul hBle hKL_5δ.2.le hLlo_pos.le hB0; linarith
    have hd := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨j, by omega⟩)).2
    have hK5B : sortedHalfWidth K ⟨j, by omega⟩ ≤ (5 * (B_max m hm Λ : ℝ) + 1) * δ := by linarith
    calc sortedHalfWidth K ⟨start, hstart_lt⟩
        ≤ (pathState m Λ u).curProd * sortedHalfWidth K ⟨j, by omega⟩ := hrat
      _ ≤ M_max m hm Λ * ((5 * (B_max m hm Λ : ℝ) + 1) * δ) :=
          mul_le_mul hM_le hK5B (sortedHalfWidth_nonneg K _) (by linarith [one_le_M_max hm hΛ])
      _ = M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) * δ := by ring
  have hYK_to_RefK : eucNorm (YK - RefK) ≤
      Real.sqrt 3 * (m : ℝ) * sortedHalfWidth K ⟨j + 1, hu⟩ + δ / (2 * (m : ℝ)) := by
    have hEK_pos' : 1 ≤ (rankBlock K (start, j + 1)).card := by
      rw [rankBlock_card K (by omega) (by omega)]; omega
    have hEK_eq : rankBlock K ((parsePath u).2, u.length + 1) = rankBlock K (start, j + 1) := by
      rw [hstart_eq]
    have hpYK := evalTree_true_proj_block hm hΛ (rem := rem) (by omega) hKbox hvalKT (by rwa [hEK_eq])
    have hYK_proj' : projVec (rankBlock K (start, j + 1)) YK =
        (chosenDesign m hm Λ hΛ (rankBlock K (start, j + 1)).card hEK_pos').eval
          (projCC (rankBlock K (start, j + 1)) (prefixSlice hm hΛ u K)) :=
      projVec_eval_congr hm hΛ (by rwa [hEK_eq]) hEK_pos' hEK_eq hpYK.2
    have hbase : eucNorm (YK - RefK) ≤
        Real.sqrt 3 * (m : ℝ) * (if h : j + 1 < m then sortedHalfWidth K ⟨j + 1, h⟩ else 0) +
          δ / (2 * (m : ℝ)) :=
      large_leaf_to_ref hm hΛ hδ hu hKbox hvalK rfl hRefK_mem hRefK_proj
        hKscale le_rfl (by omega) hpYK.1 (fun _ => hYK_proj')
    rwa [dif_pos hu] at hbase
  set hK_lo := sortedHalfWidth K ⟨j + 1, hu⟩
  set hK_hi := sortedHalfWidth K ⟨j, by omega⟩
  set hL_lo := sortedHalfWidth L ⟨j + 1, hu⟩
  set hL_hi := sortedHalfWidth L ⟨j, by omega⟩
  have hw_sub0 : 0 ≤ wK - wL := sub_nonneg.mpr hw_lt.le
  have hw_sub1 : wK - wL ≤ 1 := by linarith
  have hrt3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have h12m : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ2m : δ / (2 * (m : ℝ)) ≤ (1 / 4 : ℝ) * δ := by
    rw [show δ / (2 * (m : ℝ)) = (1 / (2 * (m : ℝ))) * δ by ring]
    exact mul_le_mul_of_nonneg_right h12m hδ.le
  by_cases hsmall : hK_lo ≤ δ / (8 * (m : ℝ))
  · have htermA : Real.sqrt 3 * (m : ℝ) * hK_lo ≤ (1 / 4 : ℝ) * δ := by
      calc Real.sqrt 3 * (m : ℝ) * hK_lo
          ≤ 2 * (m : ℝ) * (δ / (8 * (m : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hrt3 hm_pos.le) hsmall
              (sortedHalfWidth_nonneg K _) (by positivity)
        _ = (1 / 4 : ℝ) * δ := by field_simp [hm_pos.ne']; ring
    have hnorm_le : eucNorm (YK - RefK) ≤ (1 / 2 : ℝ) * δ := by linarith
    have hmul := mul_le_mul hw_sub1 hnorm_le (eucNorm_nonneg _) zero_le_one
    linarith
  · push_neg at hsmall
    have hKlo_pos : 0 < hK_lo := lt_trans (by positivity) hsmall
    set A : ℝ := (threshAOf m Λ (pathState m Λ u) j : ℝ)
    have hA_pos : 0 < A := threshAOf_pos hm hΛ u
    have hA48 : 48 * (m : ℝ) * Real.sqrt m ≤ A := threshAOf_ge_48_m_sqrt hm hΛ u
    have hcutK : A * hK_lo < hK_hi := by
      have h1 := hvalKT.2 hu; simp only [reduceIte] at h1
      exact h1.resolve_left hKlo_pos.ne'
    have hrtm : (7 / 5 : ℝ) ≤ Real.sqrt m := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hrtmδ : (7 / 5 : ℝ) * δ ≤ Real.sqrt m * δ := mul_le_mul_of_nonneg_right hrtm hδ.le
    have hKhi_gt : 6 * δ < hK_hi := by
      have hδ8m : 0 ≤ δ / (8 * (m : ℝ)) := by positivity
      have h1 : 48 * (m : ℝ) * Real.sqrt m * (δ / (8 * (m : ℝ))) < A * hK_lo :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA48 hδ8m)
          (mul_lt_mul_of_pos_left hsmall hA_pos)
      have h2 : 48 * (m : ℝ) * Real.sqrt m * (δ / (8 * (m : ℝ))) = 6 * Real.sqrt m * δ := by
        field_simp [hm_pos.ne']; ring
      linarith
    have hLhi_gt : hK_hi / 2 < hL_hi := by
      have hd := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨j, by omega⟩)).2
      linarith
    have hLhi_pos : 0 < hL_hi := by linarith
    have hLlo_le : hL_lo ≤ hK_lo + δ := by
      have hd := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨j + 1, hu⟩)).1
      linarith
    set qK := hK_hi / hK_lo
    set qL := hL_hi / hL_lo
    have hqL_pos : 0 < qL := div_pos hLhi_pos hLlo_pos
    have hwK_eq : wK = PolynomialCore.octaveChi A (J_nat m) hK_hi hK_lo := by
      dsimp [wK, cutWeight, A, hK_hi, hK_lo]; rw [dif_pos hu]
    have hwL_eq : wL = PolynomialCore.octaveChi A (J_nat m) hL_hi hL_lo := by
      dsimp [wL, cutWeight, A, hL_hi, hL_lo]; rw [dif_pos hu]
    have hq_le : qL ≤ qK := by
      by_contra hgt; push_neg at hgt
      have hle := octaveChi_mono_ratio A hA_pos (J_nat m) hKlo_pos hLlo_pos hgt.le
      linarith
    have hrat_le : qK / qL ≤ 2 * (1 + δ / hK_lo) := by
      have h1 : hK_hi / hL_hi ≤ 2 := by rw [div_le_iff₀ hLhi_pos]; linarith
      have h2 : hL_lo / hK_lo ≤ 1 + δ / hK_lo := by
        rw [div_le_iff₀ hKlo_pos]; field_simp [hKlo_pos.ne']; linarith
      have hsplit : qK / qL = (hK_hi / hL_hi) * (hL_lo / hK_lo) := by
        dsimp [qK, qL]; rw [div_div_div_eq, div_mul_div_comm, mul_comm hK_lo hL_hi]
      rw [hsplit]
      exact mul_le_mul h1 h2 (div_nonneg hLlo_pos.le hKlo_pos.le) (by norm_num)
    have hlog_sub := octaveChi_sub_le_log A hA_pos (J_nat m) (one_le_J_nat hm)
      hLlo_pos hKlo_pos hqL_pos hq_le
    have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) half_le_log_two
    have hδh_nn : 0 ≤ δ / hK_lo := div_nonneg hδ.le hKlo_pos.le
    have hlog_rat : Real.log (qK / qL) / Real.log 2 + 2 ≤ 3 + 2 * (δ / hK_lo) := by
      have hqK_pos : 0 < qK := lt_of_lt_of_le hqL_pos hq_le
      have h1 : Real.log (qK / qL) ≤ Real.log (2 * (1 + δ / hK_lo)) :=
        Real.log_le_log (div_pos hqK_pos hqL_pos) hrat_le
      have h2 : Real.log (2 * (1 + δ / hK_lo)) = Real.log 2 + Real.log (1 + δ / hK_lo) :=
        Real.log_mul (by norm_num) (by linarith only [hδh_nn])
      have h3 : Real.log (1 + δ / hK_lo) ≤ δ / hK_lo := by
        have h0 := Real.log_le_sub_one_of_pos (by linarith only [hδh_nn] : 0 < 1 + δ / hK_lo)
        linarith only [h0]
      have h4 : (δ / hK_lo) / Real.log 2 ≤ 2 * (δ / hK_lo) := by
        rw [div_le_iff₀ hlog2_pos]
        have h0 := mul_le_mul_of_nonneg_left half_le_log_two hδh_nn
        linarith only [h0]
      have h5 : Real.log (qK / qL) / Real.log 2 ≤ 1 + (δ / hK_lo) / Real.log 2 := by
        rw [div_le_iff₀ hlog2_pos, add_mul, one_mul, div_mul_cancel₀ _ hlog2_pos.ne']
        linarith only [h1, h2, h3]
      linarith only [h4, h5]
    have hrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have h24_pos : 0 < 24 * (m : ℝ) * Real.sqrt m := mul_pos (mul_pos (by norm_num) hm_pos) hrt_pos
    have hnum_nn : 0 ≤ 3 + 2 * (δ / hK_lo) := by linarith only [hδh_nn]
    have hw_num : wK - wL ≤ (3 + 2 * (δ / hK_lo)) / (24 * (m : ℝ) * Real.sqrt m) := by
      have hJ_ge := J_nat_ge_24_mul_sqrt hm
      calc wK - wL
          ≤ (Real.log (qK / qL) / Real.log 2 + 2) / (J_nat m : ℝ) := by
            rwa [hwK_eq, hwL_eq]
        _ ≤ (3 + 2 * (δ / hK_lo)) / (J_nat m : ℝ) :=
            div_le_div_of_nonneg_right hlog_rat (Nat.cast_nonneg _)
        _ ≤ (3 + 2 * (δ / hK_lo)) / (24 * (m : ℝ) * Real.sqrt m) :=
            div_le_div_of_nonneg_left hnum_nn h24_pos hJ_ge
    have hcross_main : (wK - wL) * (Real.sqrt 3 * (m : ℝ) * hK_lo) ≤ (5 / 4 : ℝ) * δ := by
      have h1 : (wK - wL) * (Real.sqrt 3 * (m : ℝ) * hK_lo) ≤
          ((3 + 2 * (δ / hK_lo)) / (24 * (m : ℝ) * Real.sqrt m)) *
            (2 * (m : ℝ) * hK_lo) :=
        mul_le_mul hw_num
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrt3 hm_pos.le) hKlo_pos.le)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hm_pos.le) hKlo_pos.le)
          (div_nonneg hnum_nn h24_pos.le)
      have h2 : ((3 + 2 * (δ / hK_lo)) / (24 * (m : ℝ) * Real.sqrt m)) * (2 * (m : ℝ) * hK_lo) =
          (3 * hK_lo + 2 * δ) / (12 * Real.sqrt m) := by
        field_simp [hm_pos.ne', hrt_pos.ne', hKlo_pos.ne']; ring
      have h3 : (3 * hK_lo + 2 * δ) / (12 * Real.sqrt m) ≤ (5 / 4 : ℝ) * δ := by
        rw [div_le_iff₀ (mul_pos (by norm_num) hrt_pos)]
        have h15 : (5 / 4 : ℝ) * δ * (12 * Real.sqrt m) = 15 * (Real.sqrt m * δ) := by ring
        linarith only [hKL_5δ.1, hrtmδ, hδ, h15]
      linarith only [h1, h2, h3]
    have hcross_err : (wK - wL) * (δ / (2 * (m : ℝ))) ≤ (1 / 4 : ℝ) * δ := by
      have h0 := mul_le_mul hw_sub1 hδ2m (div_nonneg hδ.le (mul_nonneg (by norm_num) hm_pos.le)) zero_le_one
      linarith only [h0]
    have hmul_le : (wK - wL) * eucNorm (YK - RefK) ≤
        (wK - wL) * (Real.sqrt 3 * (m : ℝ) * hK_lo) + (wK - wL) * (δ / (2 * (m : ℝ))) := by
      have h0 := mul_le_mul_of_nonneg_left hYK_to_RefK hw_sub0
      linarith only [h0]
    linarith only [hmul_le, hcross_main, hcross_err]

/-- **Appendix J.3 (Lemma J.2 — Large-perturbation bound):**
At node `u` of length `j < m - 1` (`rem + 1 + u.length = m - 1`), under `PaddedValid` for `K, L`
and `SmallPrefixCuts Λ δ u K L`, if `¬ (4 * δ ≤ h_K(j+1) ∧ 4 * δ ≤ h_L(j+1))`, then
`eucNorm (S_u(K) - S_u(L)) ≤ (26.5 * √m + 5.5) * δ`. -/
theorem large_perturbation_bound {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {rem : ℕ} {u : List Bool} (hlen : rem + 1 + u.length = m - 1)
    {K L : CompactConvex m} (hKbox : InBoxClass m Λ K) (hLbox : InBoxClass m Λ L)
    (hH : EucHausdorffLe K L δ)
    (hvalK : PaddedValid Λ u K) (hvalL : PaddedValid Λ u L)
    (hpref : SmallPrefixCuts Λ δ u K L)
    (hlarge : ¬ (4 * δ ≤ sortedHalfWidth K ⟨u.length + 1, by omega⟩ ∧
      4 * δ ≤ sortedHalfWidth L ⟨u.length + 1, by omega⟩)) :
    eucNorm
      (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u K -
       PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u L) ≤
      ((53 / 2 : ℝ) * Real.sqrt m + 11 / 2) * δ := by
  suffices hsym : ∀ (A B : CompactConvex m),
      InBoxClass m Λ A → InBoxClass m Λ B → EucHausdorffLe A B δ →
      PaddedValid Λ u A → PaddedValid Λ u B → SmallPrefixCuts Λ δ u A B →
      ¬ (4 * δ ≤ sortedHalfWidth A ⟨u.length + 1, by omega⟩ ∧
        4 * δ ≤ sortedHalfWidth B ⟨u.length + 1, by omega⟩) →
      cutWeight m hm Λ u B ≤ cutWeight m hm Λ u A →
      eucNorm
        (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u A -
         PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u B) ≤
        ((53 / 2 : ℝ) * Real.sqrt m + 11 / 2) * δ by
    rcases le_total (cutWeight m hm Λ u L) (cutWeight m hm Λ u K) with h | h
    · exact hsym K L hKbox hLbox hH hvalK hvalL hpref hlarge h
    · rw [eucNorm_sub_rev]
      exact hsym L K hLbox hKbox hH.symm hvalL hvalK (smallPrefixCuts_symm hpref)
        (fun ⟨h1, h2⟩ => hlarge ⟨h2, h1⟩) h
  clear K L hKbox hLbox hH hvalK hvalL hpref hlarge
  intro K L hKbox hLbox hH hvalK hvalL hpref hlarge hchi_le
  have hu : u.length + 1 < m := by omega
  set j := u.length
  set start := (pathState m Λ u).start
  have hstart_eq : (parsePath u).2 = start := (pathState_parsePath m Λ u).2.symm
  have hstart_le : start ≤ j := (pathState_inv hm hΛ u).1
  have hstart_lt : start < m := by omega
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have he : Real.exp 1 ≤ 279 / 100 := exp_one_le_279_div_100
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hKL_5δ : sortedHalfWidth K ⟨j + 1, hu⟩ < 5 * δ ∧ sortedHalfWidth L ⟨j + 1, hu⟩ < 5 * δ := by
    have hd := abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨j + 1, hu⟩)
    rw [not_and_or, not_le, not_le] at hlarge
    rcases hlarge with hK4 | hL4
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  set N := tailSet K start
  have hN_eq : tailSet L start = N := (smallPrefixCuts_tailSet_eq hpref).symm
  set K_u := prefixSlice hm hΛ u K
  set L_u := prefixSlice hm hΛ u L
  have hprop := prefix_slice_prop hm hΛ hδ.le (by omega : j < m) hKbox hLbox hH hvalK hvalL hpref
  have hH_tail : EucHausdorffOn N K_u L_u (Real.exp 1 * δ) := hprop.1
  have hpref_sq : ∀ xK ∈ K_u.carrier, ∀ xL ∈ L_u.carrier,
      eucNormSq (projVec (Finset.univ \ N) (xK - xL)) ≤
        (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2 := hprop.2
  obtain ⟨xK0, hxK0⟩ := K_u.nonempty
  obtain ⟨xL0, hxL0⟩ := L_u.nonempty
  set RefK : Fin m → ℝ := liftVec N (steinerPoint (projCC N K_u)) xK0
  set RefL : Fin m → ℝ := liftVec N (steinerPoint (projCC N L_u)) xL0
  have hRefK_mem : RefK ∈ K_u.carrier := by
    obtain ⟨x, hxKu, hx_proj⟩ := steinerPoint_mem (projCC N K_u)
    have hxeq : RefK = x := by
      funext i
      by_cases hiN : i ∈ N
      · have h1 := congrFun (projVec_liftVec N (steinerPoint (projCC N K_u)) xK0)
          ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)
        have h2 := congrFun hx_proj ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)
        have hidx : N.orderEmbOfFin rfl ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩) = i := by
          change ((N.orderIsoOfFin rfl) ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)).val = i; simp
        simpa [RefK, projVec, hidx] using h1.trans h2.symm
      · have hzero : projVec (Finset.univ \ N) (xK0 - x) = 0 :=
          prefixSlice_eq_outside_tail hm hΛ (by omega) hKbox hvalK hxK0 hxKu
        have hiS : i ∈ Finset.univ \ N := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiN⟩
        have h1 := congrFun hzero (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩)
        have hidx : (Finset.univ \ N).orderEmbOfFin rfl
            (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩) = i := by
          change (((Finset.univ \ N).orderIsoOfFin rfl)
            (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩)).val = i; simp
        simp only [projVec, Pi.sub_apply, Pi.zero_apply, hidx] at h1
        dsimp only [RefK]
        rw [liftVec_apply_not_mem N _ xK0 hiN]
        linarith
    rwa [hxeq]
  have hRefL_mem : RefL ∈ L_u.carrier := by
    obtain ⟨y, hyLu, hy_proj⟩ := steinerPoint_mem (projCC N L_u)
    have hyeq : RefL = y := by
      funext i
      by_cases hiN : i ∈ N
      · have h1 := congrFun (projVec_liftVec N (steinerPoint (projCC N L_u)) xL0)
          ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)
        have h2 := congrFun hy_proj ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)
        have hidx : N.orderEmbOfFin rfl ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩) = i := by
          change ((N.orderIsoOfFin rfl) ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)).val = i; simp
        simpa [RefL, projVec, hidx] using h1.trans h2.symm
      · have hzero := prefixSlice_eq_outside_tail hm hΛ (by omega) hLbox hvalL hxL0 hyLu
        rw [hN_eq] at hzero
        have hiS : i ∈ Finset.univ \ N := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiN⟩
        have h1 := congrFun hzero (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩)
        have hidx : (Finset.univ \ N).orderEmbOfFin rfl
            (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩) = i := by
          change (((Finset.univ \ N).orderIsoOfFin rfl)
            (((Finset.univ \ N).orderIsoOfFin rfl).symm ⟨i, hiS⟩)).val = i; simp
        simp only [projVec, Pi.sub_apply, Pi.zero_apply, hidx] at h1
        dsimp only [RefL]
        rw [liftVec_apply_not_mem N _ xL0 hiN]
        linarith
    rwa [hyeq]
  have hRef_diff : eucNorm (RefK - RefL) ≤ (442 / 100 : ℝ) * Real.sqrt m * δ := by
    have hsq1 := hpref_sq RefK hRefK_mem RefL hRefL_mem
    have htail_lip := steinerPoint_lipschitz (mul_nonneg he0 hδ.le) hH_tail
    have hN_card : (N.card : ℝ) ≤ (m : ℝ) := by
      have : N.card ≤ m := by simpa using Finset.card_le_univ N
      exact_mod_cast this
    have hcN : steinerConst N.card ≤ Real.sqrt m :=
      le_trans (steinerConst_le_sqrt N.card) (Real.sqrt_le_sqrt hN_card)
    have hproj_Ref : projVec N (RefK - RefL) =
        steinerPoint (projCC N K_u) - steinerPoint (projCC N L_u) := by
      have : projVec N (RefK - RefL) = projVec N RefK - projVec N RefL := rfl
      rw [this, projVec_liftVec, projVec_liftVec]
    have htail_sq : eucNormSq (projVec N (RefK - RefL)) ≤ (Real.exp 1) ^ 2 * (m : ℝ) * δ ^ 2 := by
      rw [hproj_Ref, ← eucNorm_sq]
      calc eucNorm (steinerPoint (projCC N K_u) - steinerPoint (projCC N L_u)) ^ 2
          ≤ (Real.sqrt m * (Real.exp 1 * δ)) ^ 2 :=
            pow_le_pow_left₀ (eucNorm_nonneg _)
              (le_trans htail_lip (mul_le_mul_of_nonneg_right hcN (mul_nonneg he0 hδ.le))) 2
        _ = (Real.exp 1) ^ 2 * (m : ℝ) * δ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
    have htot_sq : eucNormSq (RefK - RefL) ≤ ((442 / 100 : ℝ) * Real.sqrt m * δ) ^ 2 := by
      have hsp := eucNormSq_split_three N N Finset.Subset.rfl (RefK - RefL)
      rw [Finset.sdiff_self] at hsp
      have h0 : eucNormSq (projVec ∅ (RefK - RefL)) = 0 := by rw [eucNormSq_projVec]; simp
      rw [h0, add_zero] at hsp
      rw [hsp, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have he2 : (Real.exp 1) ^ 2 * (5 / 2 : ℝ) ≤ (442 / 100 : ℝ) ^ 2 := by
        have : (Real.exp 1) ^ 2 ≤ (279 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ he0 he 2
        linarith
      have hmd : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
      calc eucNormSq (projVec (Finset.univ \ N) (RefK - RefL)) + eucNormSq (projVec N (RefK - RefL))
          ≤ (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2 +
            (Real.exp 1) ^ 2 * (m : ℝ) * δ ^ 2 := add_le_add hsq1 htail_sq
        _ = ((Real.exp 1) ^ 2 * (5 / 2 : ℝ)) * ((m : ℝ) * δ ^ 2) := by ring
        _ ≤ (442 / 100 : ℝ) ^ 2 * ((m : ℝ) * δ ^ 2) := mul_le_mul_of_nonneg_right he2 hmd
        _ = (442 / 100 : ℝ) ^ 2 * (m : ℝ) * δ ^ 2 := by ring
    rw [eucNorm, ← Real.sqrt_sq (by positivity : 0 ≤ (442 / 100 : ℝ) * Real.sqrt m * δ)]
    exact Real.sqrt_le_sqrt htot_sq
  set YK := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) K
  set YL := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) L
  set ZK := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) K
  set ZL := PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) L
  set M_bound : ℝ := ((212 / 10 : ℝ) * Real.sqrt m + 33 / 10) * δ
  set wK := cutWeight m hm Λ u K
  set wL := cutWeight m hm Λ u L
  have hwK0 : 0 ≤ wK := (cutWeight_bounds hm Λ u K).1
  have hwK1 : wK ≤ 1 := (cutWeight_bounds hm Λ u K).2
  have hwL0 : 0 ≤ wL := (cutWeight_bounds hm Λ u L).1
  have hwL1 : wL ≤ 1 := (cutWeight_bounds hm Λ u L).2
  have hrt0 : 0 ≤ Real.sqrt m * δ := by positivity
  have hsplit_eq :
      PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u K -
      PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u L =
      wL • (YK - YL) + (1 - wK) • (ZK - ZL) + (wK - wL) • (YK - ZL) := by
    dsimp only [PolynomialCore.evalTree, wK, wL, YK, YL, ZK, ZL]
    module
  have hterm1 : eucNorm (wL • (YK - YL)) ≤ wL * M_bound := by
    rw [eucNorm_smul, abs_of_nonneg hwL0]
    by_cases h0 : wL = 0
    · simp [h0]
    · have hwL_pos : 0 < wL := lt_of_le_of_ne hwL0 (Ne.symm h0)
      have hwK_pos : 0 < wK := lt_of_lt_of_le hwL_pos hchi_le
      exact mul_le_mul_of_nonneg_left
        (large_Y_diff hm hΛ hδ hlen hKbox hLbox hH hvalK hvalL hN_eq hH_tail hpref_sq hKL_5δ
          hwK_pos hwL_pos) hwL0
  have hterm2 : eucNorm ((1 - wK) • (ZK - ZL)) ≤ (1 - wK) * M_bound := by
    rw [eucNorm_smul, abs_of_nonneg (sub_nonneg.mpr hwK1)]
    by_cases h1 : wK = 1
    · simp [h1]
    · have hwK_lt : wK < 1 := lt_of_le_of_ne hwK1 h1
      have hwL_lt : wL < 1 := lt_of_le_of_lt hchi_le hwK_lt
      have hZK := large_Z_to_ref hm hΛ hδ hlen hKbox hvalK rfl hRefK_mem (projVec_liftVec _ _ _) hKL_5δ.1 hwK_lt
      have hZL := large_Z_to_ref hm hΛ hδ hlen hLbox hvalL hN_eq hRefL_mem (projVec_liftVec _ _ _) hKL_5δ.2 hwL_lt
      have ht1 := eucNorm_sub_le_trans ZK RefK ZL
      have ht2 := eucNorm_sub_le_trans RefK RefL ZL
      rw [eucNorm_sub_rev RefL ZL] at ht2
      have h12m : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h12mδ : (1 / (2 * (m : ℝ))) * δ ≤ (1 / 4 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right h12m hδ.le
      have hZ_le_M : eucNorm (ZK - ZL) ≤ M_bound := by
        dsimp [M_bound]; linarith
      exact mul_le_mul_of_nonneg_left hZ_le_M (sub_nonneg.mpr hwK1)
  have hterm3 : eucNorm ((wK - wL) • (YK - ZL)) ≤ (wK - wL) * M_bound + (3 / 2 : ℝ) * δ := by
    rw [eucNorm_smul, abs_of_nonneg (sub_nonneg.mpr hchi_le)]
    by_cases heq : wK = wL
    · simp [heq]; positivity
    · have hw_lt : wL < wK := lt_of_le_of_ne hchi_le (Ne.symm heq)
      have hwK_pos : 0 < wK := lt_of_le_of_lt hwL0 hw_lt
      have hwL_lt1 : wL < 1 := lt_of_lt_of_le hw_lt hwK1
      have hZL := large_Z_to_ref hm hΛ hδ hlen hLbox hvalL hN_eq hRefL_mem (projVec_liftVec _ _ _) hKL_5δ.2 hwL_lt1
      have h12m : 1 / (2 * (m : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h12mδ : (1 / (2 * (m : ℝ))) * δ ≤ (1 / 4 : ℝ) * δ :=
        mul_le_mul_of_nonneg_right h12m hδ.le
      have hRefZL_le_M : eucNorm (RefK - RefL) + eucNorm (ZL - RefL) ≤ M_bound := by
        dsimp [M_bound]; linarith
      have hYK_RefK_cross : (wK - wL) * eucNorm (YK - RefK) ≤ (3 / 2 : ℝ) * δ :=
        large_YK_RefK_cross hm hΛ hδ hlen hKbox hH hvalK hvalL hRefK_mem (projVec_liftVec _ _ _)
          hKL_5δ hw_lt
      have ht1 := eucNorm_sub_le_trans YK RefK ZL
      have ht2 := eucNorm_sub_le_trans RefK RefL ZL
      rw [eucNorm_sub_rev RefL ZL] at ht2
      have h1 : (wK - wL) * eucNorm (YK - ZL) ≤
          (wK - wL) * (eucNorm (YK - RefK) + (eucNorm (RefK - RefL) + eucNorm (ZL - RefL))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hchi_le)
      have h2 : (wK - wL) * (eucNorm (RefK - RefL) + eucNorm (ZL - RefL)) ≤ (wK - wL) * M_bound :=
        mul_le_mul_of_nonneg_left hRefZL_le_M (sub_nonneg.mpr hchi_le)
      linarith
  calc eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u K -
        PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (rem + 1) u L)
      = eucNorm (wL • (YK - YL) + (1 - wK) • (ZK - ZL) + (wK - wL) • (YK - ZL)) := by rw [hsplit_eq]
    _ ≤ eucNorm (wL • (YK - YL) + (1 - wK) • (ZK - ZL)) + eucNorm ((wK - wL) • (YK - ZL)) :=
        eucNorm_add_le _ _
    _ ≤ (eucNorm (wL • (YK - YL)) + eucNorm ((1 - wK) • (ZK - ZL))) +
        eucNorm ((wK - wL) • (YK - ZL)) := add_le_add_right (eucNorm_add_le _ _) _
    _ ≤ (wL * M_bound + (1 - wK) * M_bound) + ((wK - wL) * M_bound + (3 / 2 : ℝ) * δ) :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = M_bound + (3 / 2 : ℝ) * δ := by ring
    _ ≤ ((53 / 2 : ℝ) * Real.sqrt m + 11 / 2) * δ := by
        dsimp [M_bound]; linarith

end LargePerturbationLemmaJ2

section MainTheorem4

private def TreeInv (m : ℕ) (Λ δ : ℝ) (rem : ℕ) (u : List Bool) (K L : CompactConvex m) : Prop :=
  rem + u.length = m - 1 ∧
  InBoxClass m Λ K ∧
  InBoxClass m Λ L ∧
  EucHausdorffLe K L δ ∧
  PaddedValid Λ u K ∧
  PaddedValid Λ u L ∧
  SmallPrefixCuts Λ δ u K L

private lemma paddedValid_false_of_other_chi_lt_one {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ)
    (hδ : 0 < δ) {u : List Bool} (hu : u.length + 1 < m) {A B : CompactConvex m}
    (hH : EucHausdorffLe A B δ) (hvalA : PaddedValid Λ u A) (hvalB : PaddedValid Λ u B)
    (hsmallA : 4 * δ ≤ sortedHalfWidth A ⟨u.length + 1, hu⟩)
    (hchiB : cutWeight m hm Λ u B < 1) :
    PaddedValid Λ (false :: u) A := by
  refine ⟨hvalA, fun hu' => ?_⟩
  simp only [Bool.false_eq_true, reduceIte]
  have hAlo_pos : 0 < sortedHalfWidth A ⟨u.length + 1, hu'⟩ := by linarith
  refine ⟨hAlo_pos, ?_⟩
  have hvalBF := paddedValid_false_of_chi_lt_one hm hΛ hvalB hchiB
  have hBlo_pos : 0 < sortedHalfWidth B ⟨u.length + 1, hu'⟩ := (hvalBF.2 hu').1
  have hBhi_lt : sortedHalfWidth B ⟨u.length, by omega⟩ <
      (threshBOf m Λ (pathState m Λ u) u.length : ℝ) * sortedHalfWidth B ⟨u.length + 1, hu'⟩ := by
    by_contra hge; push_neg at hge
    have h1 : (threshAOf m Λ (pathState m Λ u) u.length : ℝ) * (2 : ℝ) ^ J_nat m *
        sortedHalfWidth B ⟨u.length + 1, hu'⟩ ≤ sortedHalfWidth B ⟨u.length, by omega⟩ := by
      have heq : (threshAOf m Λ (pathState m Λ u) u.length : ℝ) * (2 : ℝ) ^ J_nat m =
          (threshBOf m Λ (pathState m Λ u) u.length : ℝ) := by
        unfold threshBOf; push_cast; ring
      rw [heq]; exact hge
    have hchi1 := PolynomialCore.octaveChi_eq_one_of_ge
      (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (threshAOf_pos hm hΛ u)
      (J_nat m) (one_le_J_nat hm) hBlo_pos h1
    unfold cutWeight at hchiB; rw [dif_pos hu'] at hchiB; linarith
  have hd_hi := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨u.length, by omega⟩)).2
  have hd_lo := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨u.length + 1, hu'⟩)).1
  have hB_ge1 : (1 : ℝ) ≤ (threshBOf m Λ (pathState m Λ u) u.length : ℝ) := by
    have hA1 : (1 : ℝ) ≤ (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
      have hpos : 0 < threshAOf m Λ (pathState m Λ u) u.length := by
        exact_mod_cast threshAOf_pos hm hΛ u
      exact_mod_cast hpos
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ J_nat m := one_le_pow₀ (by norm_num)
    have hBeq : (threshBOf m Λ (pathState m Λ u) u.length : ℝ) =
        (threshAOf m Λ (pathState m Λ u) u.length : ℝ) * (2 : ℝ) ^ J_nat m := by
      unfold threshBOf; push_cast; ring
    rw [hBeq]; exact one_le_mul_of_one_le_of_one_le hA1 h2
  have hBlo_le : sortedHalfWidth B ⟨u.length + 1, hu'⟩ ≤
      (5 / 4 : ℝ) * sortedHalfWidth A ⟨u.length + 1, hu'⟩ := by linarith
  have h1 : (threshBOf m Λ (pathState m Λ u) u.length : ℝ) * sortedHalfWidth B ⟨u.length + 1, hu'⟩ ≤
      (threshBOf m Λ (pathState m Λ u) u.length : ℝ) *
        ((5 / 4 : ℝ) * sortedHalfWidth A ⟨u.length + 1, hu'⟩) :=
    mul_le_mul_of_nonneg_left hBlo_le (by linarith)
  have h2 : (1 / 4 : ℝ) * sortedHalfWidth A ⟨u.length + 1, hu'⟩ ≤
      (3 / 4 : ℝ) * (threshBOf m Λ (pathState m Λ u) u.length : ℝ) *
        sortedHalfWidth A ⟨u.length + 1, hu'⟩ :=
    mul_le_mul_of_nonneg_right (by linarith) hAlo_pos.le
  linarith

/-- **Theorem 4(ii) (Sharp `O(√m)` Euclidean Lipschitz bound — Theorem 11.1(ii) / Appendix J):**
For every `m ≥ 2`, `Λ ≥ 1`, and `K, L ∈ 𝒦_box(Λ)` with Euclidean Hausdorff distance `≤ δ`,
`‖frameAlignedSelector K - frameAlignedSelector L‖_2 ≤ (27 √m + 6) · δ`, independent of `Λ`. -/
theorem theorem_4_frame_aligned_lipschitz {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ)
    (hδ : 0 ≤ δ) {K L : CompactConvex m}
    (hKbox : InBoxClass m Λ K) (hLbox : InBoxClass m Λ L)
    (hH : EucHausdorffLe K L δ) :
    eucNorm (frameAlignedSelector m hm Λ hΛ K - frameAlignedSelector m hm Λ hΛ L) ≤
      (27 * Real.sqrt m + 6) * δ := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hcarrier : K.carrier = L.carrier := by
      ext x; constructor <;> intro hx
      · obtain ⟨y, hy, hxy⟩ := hH.1 x hx
        have heq : x = y := by
          rw [← sub_eq_zero]
          exact eucNorm_eq_zero.mp (le_antisymm hxy (eucNorm_nonneg _))
        rwa [heq]
      · obtain ⟨y, hy, hxy⟩ := hH.2 x hx
        have heq : x = y := by
          rw [← sub_eq_zero]
          rw [eucNorm_sub_rev] at hxy
          exact eucNorm_eq_zero.mp (le_antisymm hxy (eucNorm_nonneg _))
        rwa [heq]
    have hKL : K = L := by
      cases K; cases L; simp only [CompactConvex.mk.injEq]; exact hcarrier
    subst hKL
    simp [eucNorm_zero]
  have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set C_leaf : ℝ := (53 / 2 : ℝ) * Real.sqrt m + 11 / 2
  set step_err : ℝ := 8 * ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) / (J_nat m : ℝ)
  have hstep_nn : 0 ≤ step_err := by dsimp [step_err]; positivity
  -- Run the Euclidean backward-induction engine from `(m - 1, [])`!
  have hmain := evalTree_eucNorm_lipschitz
    (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (TreeInv m Λ δ)
    C_leaf step_err δ hδ hstep_nn (fun u M => cutWeight_bounds hm Λ u M)
    (by
      -- Base case `rem = 0`: `u.length = m - 1`, same full flag → Theorem 9.5 (`≤ 16 √m δ ≤ C_leaf δ`)!
      intro u A B ⟨hulen, hAbox, hBbox, hAB, hvalA, hvalB, hpref⟩
      have hu_eq : u.length = m - 1 := by omega
      obtain ⟨hadmA, hmultiA⟩ := leaf_admissible_and_inMultiLevel hm hΛ hu_eq hAbox hvalA
      obtain ⟨hadmB, hmultiB⟩ := leaf_admissible_and_inMultiLevel hm hΛ hu_eq hBbox hvalB
      have hB_list : (specsOfLeaf Λ u A).map BlockSpec.B = (specsOfLeaf Λ u B).map BlockSpec.B := by
        unfold specsOfLeaf leafBlocks
        simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def,
          blockSpecOfInfo]
        congr 1
        · exact List.map_congr_left fun b hb => (hpref b hb).2
        · congr 1
          have htail := smallPrefixCuts_tailSet_eq hpref
          have hrk : ∀ (M : CompactConvex m), rankBlock M ((pathState m Λ u).start, m) =
              tailSet M (pathState m Λ u).start := fun M => by
            ext i
            simp only [rankBlock_mem_iff, tailSet_mem_iff, Fin.isLt, and_true]
          rw [hrk A, hrk B, htail]
      have hΛ_list : (specsOfLeaf Λ u A).map BlockSpec.Λ = (specsOfLeaf Λ u B).map BlockSpec.Λ := by
        unfold specsOfLeaf leafBlocks
        simp [List.map_append, List.map_singleton, List.map_map, Function.comp_def, blockSpecOfInfo]
      have hlip := fixedFlagSelector_lipschitz hm (designTol_pos hm hΛ).le
        (chosenDesign m hm Λ hΛ) hδ hB_list hΛ_list hadmA hadmB hmultiA hmultiB hAB
      have hselA : leafSelector m hm Λ hΛ u A =
          fixedFlagSelector (chosenDesign m hm Λ hΛ) ((specsOfLeaf Λ u A).map BlockSpec.B) A := by
        unfold leafSelector; rw [specsOfLeaf_blocks]
      have hselB : leafSelector m hm Λ hΛ u B =
          fixedFlagSelector (chosenDesign m hm Λ hΛ) ((specsOfLeaf Λ u A).map BlockSpec.B) B := by
        unfold leafSelector; rw [hB_list, specsOfLeaf_blocks]
      rw [hselA, hselB]
      refine le_trans hlip ?_
      dsimp [C_leaf]
      have hrt : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
      nlinarith)
    (by
      -- Inductive step `rem + 1`: large regime → Lemma J.2; small regime → Appendix H.2 + octave stability!
      intro rem u A B ⟨hlen, hAbox, hBbox, hAB, hvalA, hvalB, hpref⟩
      have hu : u.length + 1 < m := by omega
      by_cases hsmall : 4 * δ ≤ sortedHalfWidth A ⟨u.length + 1, hu⟩ ∧
          4 * δ ≤ sortedHalfWidth B ⟨u.length + 1, hu⟩
      · refine Or.inr ?_
        have hstep_dir : ∀ (X Y : CompactConvex m),
            InBoxClass m Λ X → InBoxClass m Λ Y → EucHausdorffLe X Y δ →
            PaddedValid Λ u X → PaddedValid Λ u Y → SmallPrefixCuts Λ δ u X Y →
            4 * δ ≤ sortedHalfWidth X ⟨u.length + 1, hu⟩ →
            4 * δ ≤ sortedHalfWidth Y ⟨u.length + 1, hu⟩ →
            cutWeight m hm Λ u Y ≤ cutWeight m hm Λ u X →
            (0 < cutWeight m hm Λ u Y → TreeInv m Λ δ rem (true :: u) X Y) ∧
            (cutWeight m hm Λ u Y < 1 → TreeInv m Λ δ rem (false :: u) X Y) ∧
            (cutWeight m hm Λ u X - cutWeight m hm Λ u Y) *
              eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) X -
                PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) X) ≤
              step_err * δ := by
          intro X Y hXbox hYbox hXY hvalX hvalY hprefXY hsmX hsmY hchi_le
          refine ⟨fun hpos => ?_, fun hlt1 => ?_, ?_⟩
          · have hposX : 0 < cutWeight m hm Λ u X := lt_of_lt_of_le hpos hchi_le
            exact ⟨by simp only [List.length_cons]; omega, hXbox, hYbox, hXY,
              paddedValid_true_of_chi_pos hm hΛ hvalX hposX,
              paddedValid_true_of_chi_pos hm hΛ hvalY hpos,
              smallPrefixCuts_true hm hΛ hδpos hu hXY hprefXY hsmX hsmY hposX⟩
          · exact ⟨by simp only [List.length_cons]; omega, hXbox, hYbox, hXY,
              paddedValid_false_of_other_chi_lt_one hm hΛ hδpos hu hXY hvalX hvalY hsmX hlt1,
              paddedValid_false_of_chi_lt_one hm hΛ hvalY hlt1,
              smallPrefixCuts_false hprefXY⟩
          · by_cases heq : cutWeight m hm Λ u X = cutWeight m hm Λ u Y
            · simp [heq]; positivity
            · have hlt : cutWeight m hm Λ u Y < cutWeight m hm Λ u X :=
                lt_of_le_of_ne hchi_le (Ne.symm heq)
              have hposX : 0 < cutWeight m hm Λ u X :=
                lt_of_le_of_lt (cutWeight_bounds hm Λ u Y).1 hlt
              have hlt1Y : cutWeight m hm Λ u Y < 1 :=
                lt_of_lt_of_le hlt (cutWeight_bounds hm Λ u X).2
              have hvalXT := paddedValid_true_of_chi_pos hm hΛ hvalX hposX
              have hvalXF := paddedValid_false_of_other_chi_lt_one hm hΛ hδpos hu hXY hvalX hvalY hsmX hlt1Y
              have hcross := small_perturbation_cross_term hm hΛ (rem := rem) (by omega) hXbox hvalXT hvalXF
              set hX_hi := sortedHalfWidth X ⟨u.length, by omega⟩
              set hX_lo := sortedHalfWidth X ⟨u.length + 1, hu⟩
              set hY_hi := sortedHalfWidth Y ⟨u.length, by omega⟩
              set hY_lo := sortedHalfWidth Y ⟨u.length + 1, hu⟩
              have hXlo_pos : 0 < hX_lo := by linarith
              have hYlo_pos : 0 < hY_lo := by linarith
              have hXle : hX_lo ≤ hX_hi := sortedHalfWidth_antitone X (by show u.length ≤ u.length + 1; omega)
              have hYle : hY_lo ≤ hY_hi := sortedHalfWidth_antitone Y (by show u.length ≤ u.length + 1; omega)
              have hvar := PolynomialCore.octaveChi_variation_le
                (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (threshAOf_pos hm hΛ u)
                (J_nat m) (one_le_J_nat hm) hδ hXlo_pos hYlo_pos hXle hYle
                (abs_sortedHalfWidth_sub_le hXY ⟨u.length, by omega⟩)
                (abs_sortedHalfWidth_sub_le hXY ⟨u.length + 1, hu⟩)
                (by linarith) (by linarith)
              have hchi_diff : cutWeight m hm Λ u X - cutWeight m hm Λ u Y ≤
                  (8 / (J_nat m : ℝ)) * δ / hX_lo := by
                have h1X : cutWeight m hm Λ u X =
                    PolynomialCore.octaveChi (threshAOf m Λ (pathState m Λ u) u.length : ℝ)
                      (J_nat m) hX_hi hX_lo := by
                  unfold cutWeight; rw [dif_pos hu]
                have h1Y : cutWeight m hm Λ u Y =
                    PolynomialCore.octaveChi (threshAOf m Λ (pathState m Λ u) u.length : ℝ)
                      (J_nat m) hY_hi hY_lo := by
                  unfold cutWeight; rw [dif_pos hu]
                rw [h1X, h1Y]
                exact le_trans (le_abs_self _) hvar
              calc (cutWeight m hm Λ u X - cutWeight m hm Λ u Y) *
                    eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (true :: u) X -
                      PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem (false :: u) X)
                  ≤ ((8 / (J_nat m : ℝ)) * δ / hX_lo) * (((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) * hX_lo) :=
                    mul_le_mul hchi_diff hcross (eucNorm_nonneg _) (by positivity)
                _ = step_err * δ := by
                    dsimp [step_err]
                    have hJ_ne : (J_nat m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := one_le_J_nat hm; omega)
                    field_simp [hXlo_pos.ne', hJ_ne, hm_pos.ne']; ring
        exact ⟨hstep_dir A B hAbox hBbox hAB hvalA hvalB hpref hsmall.1 hsmall.2,
          hstep_dir B A hBbox hAbox hAB.symm hvalB hvalA (smallPrefixCuts_symm hpref) hsmall.2 hsmall.1⟩
      · exact Or.inl (large_perturbation_bound hm hΛ hδpos hlen hAbox hBbox hAB hvalA hvalB hpref hsmall))
    (m - 1) [] K L ⟨by simp only [List.length_nil]; omega, hKbox, hLbox, hH, trivial, trivial, smallPrefixCuts_nil Λ δ K L⟩
  change eucNorm (PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (m - 1) [] K -
    PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (m - 1) [] L) ≤
    (27 * Real.sqrt m + 6) * δ
  refine le_trans hmain (mul_le_mul_of_nonneg_right ?_ hδ)
  -- Verify `C_leaf + (m - 1) * step_err ≤ 27 √m + 6`!
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hm1_cast]
  have hJ_ge := J_nat_ge_24_mul_sqrt hm
  have hrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hrtm_ge1 : 1 ≤ Real.sqrt m := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hprod_le : ((m : ℝ) - 1) * ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) ≤ (m : ℝ) ^ 2 + (1 / 2 : ℝ) * (m : ℝ) := by
    have heq : ((m : ℝ) - 1) * ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) =
        (m : ℝ) ^ 2 + (1 / 2 : ℝ) * (m : ℝ) - 1 / 2 - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    rw [heq]
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hstep_tot : ((m : ℝ) - 1) * step_err ≤ (1 / 3 : ℝ) * Real.sqrt m + 1 / (6 * Real.sqrt m) := by
    dsimp [step_err]
    calc ((m : ℝ) - 1) * (8 * ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)) / (J_nat m : ℝ))
        = (8 * (((m : ℝ) - 1) * ((m : ℝ) + 3 / 2 + 1 / (m : ℝ)))) / (J_nat m : ℝ) := by ring
      _ ≤ (8 * ((m : ℝ) ^ 2 + (1 / 2 : ℝ) * (m : ℝ))) / (J_nat m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ (8 * ((m : ℝ) ^ 2 + (1 / 2 : ℝ) * (m : ℝ))) / (24 * (m : ℝ) * Real.sqrt m) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_ge
      _ = (1 / 3 : ℝ) * Real.sqrt m + 1 / (6 * Real.sqrt m) := by
          have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          field_simp [hm_pos.ne', hrtm_pos.ne']
          nlinarith [hsq]
  have hinv_rt : 1 / (6 * Real.sqrt m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  dsimp [C_leaf]
  linarith

/-- **Theorem 4(ii) headline bound (`≤ 34 √m`):**
`27 √m + 6 ≤ 34 √m` for all `m ≥ 2`, so `frameAlignedSelector` is `34 √m`-Lipschitz on `𝒦_box(Λ)`. -/
theorem theorem_4_frame_aligned_lipschitz_34 {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ)
    (hδ : 0 ≤ δ) {K L : CompactConvex m}
    (hKbox : InBoxClass m Λ K) (hLbox : InBoxClass m Λ L)
    (hH : EucHausdorffLe K L δ) :
    eucNorm (frameAlignedSelector m hm Λ hΛ K - frameAlignedSelector m hm Λ hΛ L) ≤
      (34 * Real.sqrt m) * δ := by
  refine le_trans (theorem_4_frame_aligned_lipschitz hm hΛ hδ hKbox hLbox hH) ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrt : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- **Non-Archimedean real closed field constant check (Appendix J review note):**
Over arbitrary real closed fields where the design-error term adds up to `2 / m` (up to `1` at `m = 2`),
the total Lipschitz constant is bounded by `27 √m + 7 ≤ 34 √m` for all `m ≥ 2`. -/
theorem theorem_4_non_archimedean_constant_le_34_sqrt_m {m : ℕ} (hm : 2 ≤ m) :
    (2684 / 100 : ℝ) * Real.sqrt m + 562 / 100 + 2 / (m : ℝ) ≤ 27 * Real.sqrt m + 7 ∧
    27 * Real.sqrt m + 7 ≤ 34 * Real.sqrt m := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2m : 2 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact hm2
  have hrt : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  constructor <;> linarith

end MainTheorem4

end FrameAligned
end DefinableSelector
