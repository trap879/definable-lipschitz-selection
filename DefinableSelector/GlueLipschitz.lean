import DefinableSelector.EuclideanGeometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Gluing selectors along the width ratios: the Lipschitz half of the adaptive tree

The tree of Theorem 13.1 mixes, at each ratio position `j`, a step that cuts at `j` with the rest,
by a weight `χ_j` depending on `q_j = a/b` (`a = ρ_{j+1}`, `b = ρ_{j+2}`). Its Lipschitz proof needs
three facts, isolated here as statements about numbers and vectors.

* `cutW_lip` (**Cases I/II**): the cut weight `χ = clamp((q - A)/((λ-1)A))`, with `χ = 1` when
  `b = 0 < a`, satisfies `|χ(a,b) - χ(a',b')| · a ≤ C_χ δ` whenever `|a - a'|, |b - b'| ≤ δ`.
  The weight may jump when the widths are comparable to `δ`, but then it is multiplied by a
  quantity of size `a ≲ δ`. When the widths are large it is either saturated for both bodies or
  `q` is bounded and the ratio moves by `O(δ/b)`. The weight is semialgebraic (no logarithm).
* `prodW_lip`: the first-cut weights `w_j = χ_j ∏_{i<j} (1 - χ_i)` move by at most
  `∑_{i ≤ j} |Δχ_i|`, and `sum_w_add_rest`: they and the no-cut weight sum to `1`.
* `glue_bound` (**the cross term**): if the reference point `s` (the Steiner point) is
  `c`-Lipschitz, each step is `C`-Lipschitz between bodies where both its weights are positive,
  each step is within `e_j` of `s` where its weight is positive, and `|Δw_j| e_j ≤ W δ`, then
  `s + ∑ w_j (x_j - s)` is `(c + (C + c) + N W)`-Lipschitz. Steps of weight zero may be
  arbitrary.

`level_glue` combines them: with proximity `e_j ≤ E ρ_{j+1}` and the cut weights of the widths,
the glued selector is Lipschitz with a constant depending only on the thresholds.
-/

open Finset

namespace DefinableSelector
namespace GlueLipschitz

open EuclideanGeometry

/-! ### The cut weight -/

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

lemma clamp01_mem (x : ℝ) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_lip (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  rw [abs_le]
  have hx := le_abs_self (x - y)
  have hy := neg_abs_le (x - y)
  constructor <;>
  · simp only [max_def, min_def]
    split_ifs <;> linarith

/-- **The cut weight** of the widths `a ≥ b ≥ 0` at threshold `A` and window `λ`. -/
noncomputable def cutW (A lam a b : ℝ) : ℝ :=
  if b = 0 then (if a = 0 then 0 else 1) else clamp01 ((a / b - A) / ((lam - 1) * A))

lemma cutW_mem (A lam a b : ℝ) : 0 ≤ cutW A lam a b ∧ cutW A lam a b ≤ 1 := by
  unfold cutW
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact clamp01_mem _

lemma clamp01_of_ge {x : ℝ} (h : 1 ≤ x) : clamp01 x = 1 := by
  unfold clamp01; rw [min_eq_left h, max_eq_right zero_le_one]

lemma clamp01_of_le {x : ℝ} (h : x ≤ 0) : clamp01 x = 0 := by
  unfold clamp01; rw [max_eq_left (le_trans (min_le_right _ _) h)]

/-- Above `λA` the weight is `1`. -/
lemma cutW_eq_one {A lam a b : ℝ} (hA : 0 < A) (hlam : 1 < lam) (hb : 0 < b)
    (h : lam * A ≤ a / b) : cutW A lam a b = 1 := by
  unfold cutW
  rw [if_neg hb.ne']
  apply clamp01_of_ge
  rw [le_div_iff₀ (by nlinarith)]
  linarith

/-- A positive weight means the ratio is above the threshold (or the next width vanishes). -/
lemma cutW_pos {A lam a b : ℝ} (hA : 0 < A) (hlam : 1 < lam) (hb : 0 ≤ b)
    (h : 0 < cutW A lam a b) : (b = 0 ∧ a ≠ 0) ∨ (0 < b ∧ A < a / b) := by
  unfold cutW at h
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · left
    rw [if_pos hb0.symm] at h
    refine ⟨hb0.symm, fun ha => ?_⟩
    rw [if_pos ha] at h; exact lt_irrefl 0 h
  · right
    refine ⟨hb0, ?_⟩
    rw [if_neg hb0.ne'] at h
    by_contra hle
    push_neg at hle
    rw [clamp01_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))] at h
    exact lt_irrefl 0 h

/-- A weight below one means the ratio is below `λA` (or both widths vanish). -/
lemma cutW_lt_one {A lam a b : ℝ} (hA : 0 < A) (hlam : 1 < lam) (hb : 0 ≤ b)
    (h : cutW A lam a b < 1) : (b = 0 ∧ a = 0) ∨ (0 < b ∧ a / b < lam * A) := by
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · left
    refine ⟨hb0.symm, ?_⟩
    by_contra ha
    unfold cutW at h
    rw [if_pos hb0.symm, if_neg ha] at h
    exact lt_irrefl 1 h
  · right
    refine ⟨hb0, ?_⟩
    by_contra hle
    push_neg at hle
    rw [cutW_eq_one hA hlam hb0 hle] at h
    exact lt_irrefl 1 h

/-- The constant of `cutW_lip`. -/
noncomputable def Cchi (A lam : ℝ) : ℝ := 4 + 4 * lam * A + 6 * lam * (1 + 3 * lam * A) / (lam - 1)

lemma Cchi_nonneg {A lam : ℝ} (hA : 0 < A) (hlam : 1 < lam) : 0 ≤ Cchi A lam := by
  unfold Cchi
  have : 0 < lam - 1 := by linarith
  have : 0 < lam := by linarith
  positivity

set_option maxHeartbeats 1000000 in
/-- **The cut weight is Lipschitz after multiplying by the width** (Cases I/II of Theorem 13.1). -/
theorem cutW_lip {A lam a b a' b' δ : ℝ} (hA : 0 < A) (hlam : 1 < lam) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hδ : 0 ≤ δ) (h1 : |a - a'| ≤ δ) (h2 : |b - b'| ≤ δ) :
    |cutW A lam a b - cutW A lam a' b'| * a ≤ Cchi A lam * δ := by
  have hl1 : 0 < lam - 1 := by linarith
  have hlam0 : 0 < lam := by linarith
  have hC4 : 4 * δ ≤ Cchi A lam * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold Cchi
    have : 0 ≤ 6 * lam * (1 + 3 * lam * A) / (lam - 1) := by positivity
    nlinarith
  have hC4l : 4 * lam * A * δ ≤ Cchi A lam * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    unfold Cchi
    have : 0 ≤ 6 * lam * (1 + 3 * lam * A) / (lam - 1) := by positivity
    linarith
  have hd1 : |cutW A lam a b - cutW A lam a' b'| ≤ 1 := by
    have := cutW_mem A lam a b; have := cutW_mem A lam a' b'
    rw [abs_le]; constructor <;> linarith
  rw [abs_le] at h1 h2
  -- Case: `a ≤ 4δ`
  by_cases hsmall : a ≤ 4 * δ
  · calc |cutW A lam a b - cutW A lam a' b'| * a ≤ 1 * a := mul_le_mul_of_nonneg_right hd1 ha
      _ ≤ 4 * δ := by linarith
      _ ≤ Cchi A lam * δ := hC4
  push_neg at hsmall
  have ha0 : 0 < a := by linarith
  have ha'lo : 3 * a / 4 < a' := by linarith
  have ha'0 : 0 < a' := by linarith
  by_cases hbsmall : b ≤ 2 * δ
  · -- the next widths are comparable to `δ`
    by_cases hbig : 4 * lam * A * δ ≤ a
    · -- both weights saturate
      have hb'le : b' ≤ 3 * δ := by linarith
      have e1 : cutW A lam a b = 1 := by
        rcases eq_or_lt_of_le hb with hb0 | hb0
        · unfold cutW; rw [if_pos hb0.symm, if_neg ha0.ne']
        · apply cutW_eq_one hA hlam hb0
          rw [le_div_iff₀ hb0]
          nlinarith
      have e2 : cutW A lam a' b' = 1 := by
        rcases eq_or_lt_of_le hb' with hb0 | hb0
        · unfold cutW; rw [if_pos hb0.symm, if_neg ha'0.ne']
        · apply cutW_eq_one hA hlam hb0
          rw [le_div_iff₀ hb0]
          nlinarith
      rw [e1, e2, sub_self, abs_zero, zero_mul]
      exact mul_nonneg (Cchi_nonneg hA hlam) hδ
    · push_neg at hbig
      calc |cutW A lam a b - cutW A lam a' b'| * a ≤ 1 * a := mul_le_mul_of_nonneg_right hd1 ha
        _ ≤ 4 * lam * A * δ := by linarith
        _ ≤ Cchi A lam * δ := hC4l
  push_neg at hbsmall
  have hb0 : 0 < b := by linarith
  have hb'lo : b / 2 < b' := by linarith
  have hb'0 : 0 < b' := by linarith
  set q := a / b with hq
  set q' := a' / b' with hq'
  have hq0 : 0 ≤ q := div_nonneg ha hb
  by_cases hqbig : 3 * lam * A ≤ q
  · -- both weights saturate
    have hqq : q / 2 ≤ q' := by
      rw [hq, hq', div_div, div_le_div_iff₀ (by positivity) hb'0]
      have hb'up : b' ≤ 3 * b / 2 := by linarith
      nlinarith
    have e1 : cutW A lam a b = 1 := cutW_eq_one hA hlam hb0 (by nlinarith)
    have e2 : cutW A lam a' b' = 1 := cutW_eq_one hA hlam hb'0 (by nlinarith)
    rw [e1, e2, sub_self, abs_zero, zero_mul]
    exact mul_nonneg (Cchi_nonneg hA hlam) hδ
  push_neg at hqbig
  -- the ratio moves by `O(δ / b)`
  have hdq : |q - q'| ≤ 2 * (1 + q) * δ / b := by
    have e : q - q' = ((a - a') * b + a * (b' - b)) / (b * b') := by
      rw [hq, hq']; field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos hb0 hb'0), div_le_div_iff₀ (mul_pos hb0 hb'0) hb0]
    have t1 : |(a - a') * b + a * (b' - b)| ≤ δ * b + a * δ := by
      calc |(a - a') * b + a * (b' - b)| ≤ |(a - a') * b| + |a * (b' - b)| := abs_add _ _
        _ = |a - a'| * b + a * |b' - b| := by
            rw [abs_mul, abs_mul, abs_of_pos hb0, abs_of_nonneg ha]
        _ ≤ δ * b + a * δ := by
            have : |a - a'| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
            have : |b' - b| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
            have := mul_le_mul_of_nonneg_left this ha
            nlinarith
    have hqb : a = q * b := by rw [hq]; field_simp
    calc |(a - a') * b + a * (b' - b)| * b ≤ (δ * b + a * δ) * b :=
          mul_le_mul_of_nonneg_right t1 hb0.le
      _ = (1 + q) * δ * b * b := by rw [hqb]; ring
      _ ≤ (1 + q) * δ * b * (2 * b') := by
          have : 0 ≤ (1 + q) * δ * b := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
      _ = 2 * (1 + q) * δ * (b * b') := by ring
  have hdχ : |cutW A lam a b - cutW A lam a' b'| ≤ |q - q'| / ((lam - 1) * A) := by
    unfold cutW
    rw [if_neg hb0.ne', if_neg hb'0.ne']
    refine (clamp01_lip _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hl1 hA)]
    apply le_of_eq; congr 1; ring_nf
  have hqb : a = q * b := by rw [hq]; field_simp
  calc |cutW A lam a b - cutW A lam a' b'| * a
      ≤ |q - q'| / ((lam - 1) * A) * a := mul_le_mul_of_nonneg_right hdχ ha
    _ ≤ 2 * (1 + q) * δ / b / ((lam - 1) * A) * a := by
        apply mul_le_mul_of_nonneg_right _ ha
        exact div_le_div_of_nonneg_right hdq (mul_pos hl1 hA).le
    _ = 2 * q * (1 + q) * δ / ((lam - 1) * A) := by
        rw [hqb]; field_simp; ring
    _ ≤ 2 * (3 * lam * A) * (1 + 3 * lam * A) * δ / ((lam - 1) * A) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hl1 hA).le
        have h3 : q ≤ 3 * lam * A := hqbig.le
        have : 2 * q * (1 + q) ≤ 2 * (3 * lam * A) * (1 + 3 * lam * A) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hδ
    _ = 6 * lam * (1 + 3 * lam * A) / (lam - 1) * δ := by field_simp; ring
    _ ≤ Cchi A lam * δ := by
        apply mul_le_mul_of_nonneg_right _ hδ
        unfold Cchi
        have : 0 ≤ lam * A := by positivity
        linarith

/-! ### First-cut weights -/

/-- The weight of cutting first at `j`: `χ_j ∏_{i<j} (1 - χ_i)`. -/
noncomputable def wt (χ : ℕ → ℝ) (j : ℕ) : ℝ := (∏ i ∈ range j, (1 - χ i)) * χ j

/-- The weight of not cutting before `N`. -/
noncomputable def rest (χ : ℕ → ℝ) (N : ℕ) : ℝ := ∏ i ∈ range N, (1 - χ i)

lemma sum_wt_add_rest (χ : ℕ → ℝ) (N : ℕ) : ∑ j ∈ range N, wt χ j + rest χ N = 1 := by
  induction N with
  | zero => simp [rest]
  | succ N ih =>
      rw [sum_range_succ, rest, prod_range_succ]
      rw [rest] at ih
      have hw : wt χ N = (∏ i ∈ range N, (1 - χ i)) * χ N := rfl
      rw [hw]
      have e : (∏ i ∈ range N, (1 - χ i)) * χ N + (∏ i ∈ range N, (1 - χ i)) * (1 - χ N) =
          ∏ i ∈ range N, (1 - χ i) := by ring
      linarith

lemma prod_mem (χ : ℕ → ℝ) (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) (N : ℕ) :
    0 ≤ ∏ i ∈ range N, (1 - χ i) ∧ ∏ i ∈ range N, (1 - χ i) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [prod_range_succ]
      have h := hχ N
      exact ⟨mul_nonneg ih.1 (by linarith), by nlinarith [ih.1, ih.2]⟩

lemma wt_nonneg (χ : ℕ → ℝ) (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) (j : ℕ) : 0 ≤ wt χ j :=
  mul_nonneg (prod_mem χ hχ j).1 (hχ j).1

lemma rest_nonneg (χ : ℕ → ℝ) (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) (N : ℕ) : 0 ≤ rest χ N :=
  (prod_mem χ hχ N).1

lemma prod_lip (χ χ' : ℕ → ℝ) (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) (hχ' : ∀ i, 0 ≤ χ' i ∧ χ' i ≤ 1)
    (N : ℕ) : |∏ i ∈ range N, (1 - χ i) - ∏ i ∈ range N, (1 - χ' i)| ≤
      ∑ i ∈ range N, |χ i - χ' i| := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [prod_range_succ, prod_range_succ, sum_range_succ]
      set P := ∏ i ∈ range N, (1 - χ i)
      set P' := ∏ i ∈ range N, (1 - χ' i)
      have hP := prod_mem χ hχ N
      have hP' := prod_mem χ' hχ' N
      have e : P * (1 - χ N) - P' * (1 - χ' N) = (P - P') * (1 - χ N) + P' * (χ' N - χ N) := by ring
      rw [e]
      have h1 : |(P - P') * (1 - χ N)| ≤ |P - P'| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ N).2)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hχ N).1])
      have h2 : |P' * (χ' N - χ N)| ≤ |χ N - χ' N| := by
        rw [abs_mul, abs_of_nonneg hP'.1, abs_sub_comm]
        exact mul_le_of_le_one_left (abs_nonneg _) hP'.2
      calc |(P - P') * (1 - χ N) + P' * (χ' N - χ N)| ≤ |(P - P') * (1 - χ N)| + |P' * (χ' N - χ N)| :=
            abs_add _ _
        _ ≤ ∑ i ∈ range N, |χ i - χ' i| + |χ N - χ' N| := by linarith

/-- The first-cut weights move by at most the total movement of the cut weights up to `j`. -/
lemma wt_lip (χ χ' : ℕ → ℝ) (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) (hχ' : ∀ i, 0 ≤ χ' i ∧ χ' i ≤ 1)
    (j : ℕ) : |wt χ j - wt χ' j| ≤ ∑ i ∈ range (j + 1), |χ i - χ' i| := by
  unfold wt
  rw [sum_range_succ]
  set P := ∏ i ∈ range j, (1 - χ i)
  set P' := ∏ i ∈ range j, (1 - χ' i)
  have hP' := prod_mem χ' hχ' j
  have e : P * χ j - P' * χ' j = (P - P') * χ j + P' * (χ j - χ' j) := by ring
  rw [e]
  have h1 : |(P - P') * χ j| ≤ |P - P'| := by
    rw [abs_mul, abs_of_nonneg (hχ j).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hχ j).2
  have h2 : |P' * (χ j - χ' j)| ≤ |χ j - χ' j| := by
    rw [abs_mul, abs_of_nonneg hP'.1]; exact mul_le_of_le_one_left (abs_nonneg _) hP'.2
  have h3 := prod_lip χ χ' hχ hχ' j
  calc |(P - P') * χ j + P' * (χ j - χ' j)| ≤ |(P - P') * χ j| + |P' * (χ j - χ' j)| := abs_add _ _
    _ ≤ _ := by linarith

/-! ### The gluing bound -/

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The cross-term bound.** -/
theorem glue_bound (N : ℕ) (sK sL : Fin m → ℝ) (xK xL : ℕ → Fin m → ℝ) (wK wL eK eL : ℕ → ℝ)
    {c C W δ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (hw0K : ∀ j, 0 ≤ wK j) (hw0L : ∀ j, 0 ≤ wL j) (hsumK : ∑ j ∈ range N, wK j ≤ 1)
    (hs : eucNorm (sK - sL) ≤ c * δ)
    (hboth : ∀ j < N, 0 < wK j → 0 < wL j → eucNorm (xK j - xL j) ≤ C * δ)
    (hproxK : ∀ j < N, 0 < wK j → eucNorm (xK j - sK) ≤ eK j)
    (hproxL : ∀ j < N, 0 < wL j → eucNorm (xL j - sL) ≤ eL j)
    (hWK : ∀ j < N, 0 < wK j → |wK j - wL j| * eK j ≤ W * δ)
    (hWL : ∀ j < N, 0 < wL j → |wK j - wL j| * eL j ≤ W * δ) :
    eucNorm ((sK + ∑ j ∈ range N, wK j • (xK j - sK)) -
      (sL + ∑ j ∈ range N, wL j • (xL j - sL))) ≤ (c + (C + c) + N * W) * δ := by
  have e : (sK + ∑ j ∈ range N, wK j • (xK j - sK)) - (sL + ∑ j ∈ range N, wL j • (xL j - sL)) =
      (sK - sL) + ∑ j ∈ range N, (wK j • (xK j - sK) - wL j • (xL j - sL)) := by
    rw [sum_sub_distrib]; abel
  rw [e]
  have hterm : ∀ j ∈ range N, eucNorm (wK j • (xK j - sK) - wL j • (xL j - sL)) ≤
      wK j * ((C + c) * δ) + W * δ := by
    intro j hj
    have hjN := mem_range.mp hj
    have hWδ : 0 ≤ W * δ := mul_nonneg hW hδ
    rcases eq_or_lt_of_le (hw0K j) with hK0 | hKp <;> rcases eq_or_lt_of_le (hw0L j) with hL0 | hLp
    · rw [← hK0, ← hL0, zero_smul, zero_smul, sub_zero, eucNorm_zero]; linarith
    · rw [← hK0, zero_smul, zero_sub, eucNorm_neg, eucNorm_smul, abs_of_pos hLp]
      have := hWL j hjN hLp
      rw [← hK0, zero_sub, abs_neg, abs_of_pos hLp] at this
      have h2 := mul_le_mul_of_nonneg_left (hproxL j hjN hLp) hLp.le
      nlinarith
    · rw [← hL0, zero_smul, sub_zero, eucNorm_smul, abs_of_pos hKp]
      have := hWK j hjN hKp
      rw [← hL0, sub_zero, abs_of_pos hKp] at this
      have h2 := mul_le_mul_of_nonneg_left (hproxK j hjN hKp) hKp.le
      have h3 : 0 ≤ wK j * ((C + c) * δ) := by positivity
      nlinarith
    · have e2 : wK j • (xK j - sK) - wL j • (xL j - sL) =
          wK j • ((xK j - xL j) - (sK - sL)) + (wK j - wL j) • (xL j - sL) := by
        simp only [smul_sub, sub_smul]; abel
      rw [e2]
      refine (eucNorm_add_le _ _).trans ?_
      rw [eucNorm_smul, eucNorm_smul, abs_of_pos hKp]
      have t1 : eucNorm ((xK j - xL j) - (sK - sL)) ≤ C * δ + c * δ :=
        (eucNorm_sub_le _ _).trans (add_le_add (hboth j hjN hKp hLp) hs)
      have t2 := mul_le_mul_of_nonneg_left t1 hKp.le
      have t3 : |wK j - wL j| * eucNorm (xL j - sL) ≤ W * δ :=
        (mul_le_mul_of_nonneg_left (hproxL j hjN hLp) (abs_nonneg _)).trans (hWL j hjN hLp)
      nlinarith
  calc eucNorm ((sK - sL) + ∑ j ∈ range N, (wK j • (xK j - sK) - wL j • (xL j - sL)))
      ≤ eucNorm (sK - sL) + eucNorm (∑ j ∈ range N, (wK j • (xK j - sK) - wL j • (xL j - sL))) :=
        eucNorm_add_le _ _
    _ ≤ c * δ + ∑ j ∈ range N, (wK j * ((C + c) * δ) + W * δ) := by
        gcongr
        · exact (eucNorm_sum_le _ _).trans (sum_le_sum hterm)
    _ = c * δ + (∑ j ∈ range N, wK j) * ((C + c) * δ) + N * (W * δ) := by
        rw [sum_add_distrib, sum_mul, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ c * δ + 1 * ((C + c) * δ) + N * (W * δ) := by
        have : 0 ≤ (C + c) * δ := by positivity
        nlinarith
    _ = (c + (C + c) + N * W) * δ := by ring

/-! ### The level estimate -/

/-- The cut weights of a width sequence `ρ` (`ρ i = ρ_{i+1}`) at thresholds `A`. -/
noncomputable def chiSeq (A : ℕ → ℝ) (lam : ℝ) (ρ : ℕ → ℝ) (i : ℕ) : ℝ := cutW (A i) lam (ρ i) (ρ (i + 1))

lemma chiSeq_mem (A : ℕ → ℝ) (lam : ℝ) (ρ : ℕ → ℝ) (i : ℕ) :
    0 ≤ chiSeq A lam ρ i ∧ chiSeq A lam ρ i ≤ 1 := cutW_mem _ _ _ _

/-- **The weights move little against the widths:** `|Δw_j| ρ_j ≤ (j+1) max_{i≤j} C_χ(A_i) δ`. -/
theorem wt_width_lip {A : ℕ → ℝ} {lam : ℝ} (hA : ∀ i, 0 < A i) (hlam : 1 < lam)
    {ρ ρ' : ℕ → ℝ} (hρ : Antitone ρ) (hρ0 : ∀ i, 0 ≤ ρ i) (hρ0' : ∀ i, 0 ≤ ρ' i) {δ : ℝ}
    (hδ : 0 ≤ δ) (hH : ∀ i, |ρ i - ρ' i| ≤ δ) (j : ℕ) {Cm : ℝ} (hCm : ∀ i ≤ j, Cchi (A i) lam ≤ Cm) :
    |wt (chiSeq A lam ρ) j - wt (chiSeq A lam ρ') j| * ρ j ≤ (j + 1) * Cm * δ := by
  have h := wt_lip (chiSeq A lam ρ) (chiSeq A lam ρ') (chiSeq_mem A lam ρ) (chiSeq_mem A lam ρ') j
  have hterm : ∀ i ∈ range (j + 1), |chiSeq A lam ρ i - chiSeq A lam ρ' i| * ρ j ≤ Cm * δ := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 := cutW_lip (hA i) hlam (hρ0 i) (hρ0 (i + 1)) (hρ0' i) (hρ0' (i + 1)) hδ (hH i)
      (hH (i + 1))
    calc |chiSeq A lam ρ i - chiSeq A lam ρ' i| * ρ j
        ≤ |chiSeq A lam ρ i - chiSeq A lam ρ' i| * ρ i :=
          mul_le_mul_of_nonneg_left (hρ hij) (abs_nonneg _)
      _ ≤ Cchi (A i) lam * δ := h1
      _ ≤ Cm * δ := mul_le_mul_of_nonneg_right (hCm i hij) hδ
  calc |wt (chiSeq A lam ρ) j - wt (chiSeq A lam ρ') j| * ρ j
      ≤ (∑ i ∈ range (j + 1), |chiSeq A lam ρ i - chiSeq A lam ρ' i|) * ρ j :=
        mul_le_mul_of_nonneg_right h (hρ0 j)
    _ = ∑ i ∈ range (j + 1), |chiSeq A lam ρ i - chiSeq A lam ρ' i| * ρ j := sum_mul _ _ _
    _ ≤ ∑ _i ∈ range (j + 1), Cm * δ := sum_le_sum hterm
    _ = (j + 1) * Cm * δ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **The Lipschitz half for one level of the tree.** The selector
`s + ∑_{j<N} w_j (x_j - s)`, with the first-cut weights of the widths, is Lipschitz with a constant
depending only on the thresholds, once the reference point is `c`-Lipschitz, the steps are
`C`-Lipschitz where both weights are positive, and each step lies within `E ρ_j` of the reference
point where its weight is positive. -/
theorem level_glue (N : ℕ) {A : ℕ → ℝ} {lam : ℝ} (hA : ∀ i, 0 < A i) (hlam : 1 < lam)
    {ρ ρ' : ℕ → ℝ} (hρ : Antitone ρ) (hρ' : Antitone ρ') (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ0' : ∀ i, 0 ≤ ρ' i) {δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ i, |ρ i - ρ' i| ≤ δ)
    {Cm : ℝ} (hCm : ∀ i < N, Cchi (A i) lam ≤ Cm) (hCm0 : 0 ≤ Cm)
    (sK sL : Fin m → ℝ) (xK xL : ℕ → Fin m → ℝ) {c C E : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hs : eucNorm (sK - sL) ≤ c * δ)
    (hboth : ∀ j < N, 0 < wt (chiSeq A lam ρ) j → 0 < wt (chiSeq A lam ρ') j →
      eucNorm (xK j - xL j) ≤ C * δ)
    (hproxK : ∀ j < N, 0 < wt (chiSeq A lam ρ) j → eucNorm (xK j - sK) ≤ E * ρ j)
    (hproxL : ∀ j < N, 0 < wt (chiSeq A lam ρ') j → eucNorm (xL j - sL) ≤ E * ρ' j) :
    eucNorm ((sK + ∑ j ∈ range N, wt (chiSeq A lam ρ) j • (xK j - sK)) -
      (sL + ∑ j ∈ range N, wt (chiSeq A lam ρ') j • (xL j - sL))) ≤
      (c + (C + c) + N * (E * (N * Cm))) * δ := by
  have hwK := wt_nonneg (chiSeq A lam ρ) (chiSeq_mem A lam ρ)
  have hwL := wt_nonneg (chiSeq A lam ρ') (chiSeq_mem A lam ρ')
  have hsum : ∑ j ∈ range N, wt (chiSeq A lam ρ) j ≤ 1 := by
    have := sum_wt_add_rest (chiSeq A lam ρ) N
    have := rest_nonneg (chiSeq A lam ρ) (chiSeq_mem A lam ρ) N
    linarith
  have hHs : ∀ i, |ρ' i - ρ i| ≤ δ := fun i => by rw [abs_sub_comm]; exact hH i
  refine glue_bound N sK sL xK xL _ _ (fun j => E * ρ j) (fun j => E * ρ' j) hc hC
    (mul_nonneg hE (mul_nonneg (Nat.cast_nonneg N) hCm0)) hδ hwK hwL hsum hs hboth hproxK hproxL
    (fun j hj _ => ?_) (fun j hj _ => ?_)
  · have h := wt_width_lip hA hlam hρ hρ0 hρ0' hδ hH j (Cm := Cm) (fun i hi => hCm i (by omega))
    have hj1 : ((j : ℝ) + 1) ≤ N := by exact_mod_cast hj
    calc |wt (chiSeq A lam ρ) j - wt (chiSeq A lam ρ') j| * (E * ρ j)
        = E * (|wt (chiSeq A lam ρ) j - wt (chiSeq A lam ρ') j| * ρ j) := by ring
      _ ≤ E * ((j + 1) * Cm * δ) := mul_le_mul_of_nonneg_left h hE
      _ ≤ E * (N * Cm * δ) := by
          apply mul_le_mul_of_nonneg_left _ hE
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 hCm0) hδ
      _ = E * (N * Cm) * δ := by ring
  · have h := wt_width_lip hA hlam hρ' hρ0' hρ0 hδ hHs j (Cm := Cm) (fun i hi => hCm i (by omega))
    have hj1 : ((j : ℝ) + 1) ≤ N := by exact_mod_cast hj
    rw [abs_sub_comm]
    calc |wt (chiSeq A lam ρ') j - wt (chiSeq A lam ρ) j| * (E * ρ' j)
        = E * (|wt (chiSeq A lam ρ') j - wt (chiSeq A lam ρ) j| * ρ' j) := by ring
      _ ≤ E * ((j + 1) * Cm * δ) := mul_le_mul_of_nonneg_left h hE
      _ ≤ E * (N * Cm * δ) := by
          apply mul_le_mul_of_nonneg_left _ hE
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 hCm0) hδ
      _ = E * (N * Cm) * δ := by ring

set_option maxHeartbeats 1000000 in
/-- **The level estimate with position-dependent proximity.** As `level_glue`, but step `j` lies
within `E_j ρ_j` of the reference point, and only the products `C_χ(A_i) E_j` with `i ≤ j` enter:
the weight of position `j` depends on the cut weights of positions `i ≤ j` only. -/
theorem level_glue_pair (N : ℕ) {A : ℕ → ℝ} {lam : ℝ} (hA : ∀ i, 0 < A i) (hlam : 1 < lam)
    {ρ ρ' : ℕ → ℝ} (hρ : Antitone ρ) (hρ' : Antitone ρ') (hρ0 : ∀ i, 0 ≤ ρ i)
    (hρ0' : ∀ i, 0 ≤ ρ' i) {δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ i, |ρ i - ρ' i| ≤ δ)
    (E : ℕ → ℝ) (hE : ∀ j, 0 ≤ E j) {W0 : ℝ} (hW0 : 0 ≤ W0)
    (hpair : ∀ i j, i ≤ j → j < N → Cchi (A i) lam * E j ≤ W0)
    (sK sL : Fin m → ℝ) (xK xL : ℕ → Fin m → ℝ) {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hs : eucNorm (sK - sL) ≤ c * δ)
    (hboth : ∀ j < N, 0 < wt (chiSeq A lam ρ) j → 0 < wt (chiSeq A lam ρ') j →
      eucNorm (xK j - xL j) ≤ C * δ)
    (hproxK : ∀ j < N, 0 < wt (chiSeq A lam ρ) j → eucNorm (xK j - sK) ≤ E j * ρ j)
    (hproxL : ∀ j < N, 0 < wt (chiSeq A lam ρ') j → eucNorm (xL j - sL) ≤ E j * ρ' j) :
    eucNorm ((sK + ∑ j ∈ range N, wt (chiSeq A lam ρ) j • (xK j - sK)) -
      (sL + ∑ j ∈ range N, wt (chiSeq A lam ρ') j • (xL j - sL))) ≤
      (c + (C + c) + N * (N * W0)) * δ := by
  have hwK := wt_nonneg (chiSeq A lam ρ) (chiSeq_mem A lam ρ)
  have hwL := wt_nonneg (chiSeq A lam ρ') (chiSeq_mem A lam ρ')
  have hsum : ∑ j ∈ range N, wt (chiSeq A lam ρ) j ≤ 1 := by
    have := sum_wt_add_rest (chiSeq A lam ρ) N
    have := rest_nonneg (chiSeq A lam ρ) (chiSeq_mem A lam ρ) N
    linarith
  have hHs : ∀ i, |ρ' i - ρ i| ≤ δ := fun i => by rw [abs_sub_comm]; exact hH i
  -- one side
  have side : ∀ {σ σ' : ℕ → ℝ}, Antitone σ → (∀ i, 0 ≤ σ i) → (∀ i, 0 ≤ σ' i) →
      (∀ i, |σ i - σ' i| ≤ δ) → ∀ j < N,
      |wt (chiSeq A lam σ) j - wt (chiSeq A lam σ') j| * (E j * σ j) ≤ N * W0 * δ := by
    intro σ σ' hσ hσ0 hσ0' hHσ j hj
    have h := wt_lip (chiSeq A lam σ) (chiSeq A lam σ') (chiSeq_mem A lam σ)
      (chiSeq_mem A lam σ') j
    have hterm : ∀ i ∈ range (j + 1),
        |chiSeq A lam σ i - chiSeq A lam σ' i| * (E j * σ j) ≤ W0 * δ := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have h1 := cutW_lip (hA i) hlam (hσ0 i) (hσ0 (i + 1)) (hσ0' i) (hσ0' (i + 1)) hδ (hHσ i)
        (hHσ (i + 1))
      calc |chiSeq A lam σ i - chiSeq A lam σ' i| * (E j * σ j)
          = E j * (|chiSeq A lam σ i - chiSeq A lam σ' i| * σ j) := by ring
        _ ≤ E j * (|chiSeq A lam σ i - chiSeq A lam σ' i| * σ i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hσ hij) (abs_nonneg _)) (hE j)
        _ ≤ E j * (Cchi (A i) lam * δ) := mul_le_mul_of_nonneg_left h1 (hE j)
        _ = (Cchi (A i) lam * E j) * δ := by ring
        _ ≤ W0 * δ := mul_le_mul_of_nonneg_right (hpair i j hij hj) hδ
    have hj1 : ((j : ℝ) + 1) ≤ N := by exact_mod_cast hj
    have hEσ : 0 ≤ E j * σ j := mul_nonneg (hE j) (hσ0 j)
    calc |wt (chiSeq A lam σ) j - wt (chiSeq A lam σ') j| * (E j * σ j)
        ≤ (∑ i ∈ range (j + 1), |chiSeq A lam σ i - chiSeq A lam σ' i|) * (E j * σ j) :=
          mul_le_mul_of_nonneg_right h hEσ
      _ = ∑ i ∈ range (j + 1), |chiSeq A lam σ i - chiSeq A lam σ' i| * (E j * σ j) :=
          sum_mul _ _ _
      _ ≤ ∑ _i ∈ range (j + 1), W0 * δ := sum_le_sum hterm
      _ = ((j : ℝ) + 1) * (W0 * δ) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ N * (W0 * δ) := mul_le_mul_of_nonneg_right hj1 (mul_nonneg hW0 hδ)
      _ = N * W0 * δ := by ring
  have hNW : 0 ≤ (N : ℝ) * W0 := mul_nonneg (Nat.cast_nonneg N) hW0
  refine glue_bound N sK sL xK xL _ _ (fun j => E j * ρ j) (fun j => E j * ρ' j) hc hC hNW hδ
    hwK hwL hsum hs hboth hproxK hproxL (fun j hj _ => side hρ hρ0 hρ0' hH j hj)
    (fun j hj _ => ?_)
  rw [abs_sub_comm]
  exact side hρ' hρ0' hρ0 hHs j hj

end GlueLipschitz
end DefinableSelector
