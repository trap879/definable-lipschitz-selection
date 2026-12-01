import DefinableSelector.Defs
import Mathlib.Tactic

/-!
# DefinableSelector.WeightsAndCross

Pure algebraic lemmas for `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`:
* Lemma 5.1 (`normalized_weight_variation`): exact `ℓ^1` variation bound for
  normalized nonnegative weights.
* Recurrence monotonicity (`C_rec_ge_one`) and explicit single-exponential
  closed-form bounds for `θ = 1/2` (`≤ 3 * 9^(m-1)`) and `θ = 2/3` (`≤ 5 * 7^(m-1)`).
-/

open Finset

namespace DefinableSelector

/-- Lemma 5.1: normalized weight variation `r = 1 - ∑ min(α_i, β_i) ≤ E / max A B`. -/
theorem normalized_weight_variation {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    let A := ∑ i, a i
    let B := ∑ i, b i
    let E := ∑ i, |a i - b i|
    let α := fun i => a i / A
    let β := fun i => b i / B
    let r := 1 - ∑ i, min (α i) (β i)
    0 ≤ r ∧ r ≤ 1 ∧ r ≤ E / max A B := by
  intro A B E α β r
  have hsumα : ∑ i, α i = 1 := by
    simp only [α, ← Finset.sum_div]
    exact div_self (ne_of_gt hA)
  have hsumβ : ∑ i, β i = 1 := by
    simp only [β, ← Finset.sum_div]
    exact div_self (ne_of_gt hB)
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i => div_nonneg (ha i) (le_of_lt hA)
  have hβ_nonneg : ∀ i, 0 ≤ β i := fun i => div_nonneg (hb i) (le_of_lt hB)
  have h2r : ∑ i, |α i - β i| = 2 * r := by
    have hpt : ∀ i, |α i - β i| = α i + β i - 2 * min (α i) (β i) := by
      intro i
      rcases le_total (α i) (β i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumα, hsumβ]
    dsimp only [r]
    ring
  have hr0 : 0 ≤ r := by
    have h0 : 0 ≤ ∑ i, |α i - β i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hr1 : r ≤ 1 := by
    have hmin0 : 0 ≤ ∑ i, min (α i) (β i) :=
      Finset.sum_nonneg fun i _ => le_min (hα_nonneg i) (hβ_nonneg i)
    dsimp only [r]
    linarith
  have hBA : |B - A| ≤ E := by
    have : B - A = ∑ i, (b i - a i) := by
      dsimp only [A, B]
      rw [Finset.sum_sub_distrib]
    rw [this]
    calc
      |∑ i, (b i - a i)| ≤ ∑ i, |b i - a i| := Finset.abs_sum_le_sum_abs _ _
      _ = E := by
        dsimp only [E]
        refine Finset.sum_congr rfl fun i _ => abs_sub_comm (b i) (a i)
  have hboundA : ∑ i, |α i - β i| ≤ 2 * E / A := by
    have htri : ∀ i, |α i - β i| ≤ |a i - b i| / A + b i * |1 / A - 1 / B| := by
      intro i
      have heq : α i - β i = (a i - b i) / A + b i * (1 / A - 1 / B) := by
        dsimp only [α, β]; ring
      rw [heq]
      calc
        |(a i - b i) / A + b i * (1 / A - 1 / B)|
            ≤ |(a i - b i) / A| + |b i * (1 / A - 1 / B)| := abs_add_le _ _
        _ = |a i - b i| / A + b i * |1 / A - 1 / B| := by
          rw [abs_div, abs_of_pos hA, abs_mul, abs_of_nonneg (hb i)]
    calc
      ∑ i, |α i - β i|
          ≤ ∑ i, (|a i - b i| / A + b i * |1 / A - 1 / B|) :=
            Finset.sum_le_sum fun i _ => htri i
      _ = E / A + B * |1 / A - 1 / B| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (E + |B - A|) / A := by
            have hdiff : B * |1 / A - 1 / B| = |B - A| / A := by
              have h1 : 1 / A - 1 / B = (B - A) / (A * B) := by
                field_simp [ne_of_gt hA, ne_of_gt hB]
              rw [h1, abs_div, abs_of_pos (mul_pos hA hB)]
              field_simp [ne_of_gt hA, ne_of_gt hB]
              ring
            rw [hdiff, add_div]
      _ ≤ (E + E) / A := div_le_div_of_nonneg_right (by linarith) (le_of_lt hA)
      _ = 2 * E / A := by ring
  have hboundB : ∑ i, |α i - β i| ≤ 2 * E / B := by
    have htri : ∀ i, |α i - β i| ≤ |a i - b i| / B + a i * |1 / A - 1 / B| := by
      intro i
      have heq : α i - β i = (a i - b i) / B + a i * (1 / A - 1 / B) := by
        dsimp only [α, β]; ring
      rw [heq]
      calc
        |(a i - b i) / B + a i * (1 / A - 1 / B)|
            ≤ |(a i - b i) / B| + |a i * (1 / A - 1 / B)| := abs_add_le _ _
        _ = |a i - b i| / B + a i * |1 / A - 1 / B| := by
          rw [abs_div, abs_of_pos hB, abs_mul, abs_of_nonneg (ha i)]
    calc
      ∑ i, |α i - β i|
          ≤ ∑ i, (|a i - b i| / B + a i * |1 / A - 1 / B|) :=
            Finset.sum_le_sum fun i _ => htri i
      _ = E / B + A * |1 / A - 1 / B| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (E + |B - A|) / B := by
            have hdiff : A * |1 / A - 1 / B| = |B - A| / B := by
              have h1 : 1 / A - 1 / B = (B - A) / (A * B) := by
                field_simp [ne_of_gt hA, ne_of_gt hB]
              rw [h1, abs_div, abs_of_pos (mul_pos hA hB)]
              field_simp [ne_of_gt hA, ne_of_gt hB]
              ring
            rw [hdiff, add_div]
      _ ≤ (E + E) / B := div_le_div_of_nonneg_right (by linarith) (le_of_lt hB)
      _ = 2 * E / B := by ring
  refine ⟨hr0, hr1, ?_⟩
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right hAB]
    rw [h2r, mul_div_assoc] at hboundB
    linarith
  · rw [max_eq_left hBA]
    rw [h2r, mul_div_assoc] at hboundA
    linarith

/-- `C_rec θ m ≥ 1` for all `m ≥ 1` and `θ ∈ (0, 1)`. -/
theorem C_rec_ge_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ {m : ℕ}, 1 ≤ m → 1 ≤ C_rec θ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp [C_rec]
  | m + 2, _ => by
    have ih : 1 ≤ C_rec θ (m + 1) := C_rec_ge_one hθ0 hθ1 (by omega)
    have ha : 1 ≤ 1 + 4 / θ := by
      have : 0 < 4 / θ := div_pos (by norm_num) hθ0
      linarith
    have hb : 0 ≤ 2 * (1 + θ) / (1 - θ) := by
      apply div_nonneg <;> linarith
    have hm_nonneg : (0 : ℝ) ≤ (m + 2 : ℕ) := Nat.cast_nonneg _
    simp only [C_rec]
    nlinarith

/-- Exact closed form for `θ = 1/2`: `C_m(1/2) = (83/32) * 9^(m-1) - (3/4) * m - 27/32`. -/
theorem C_rec_half_eq :
    ∀ {m : ℕ}, 1 ≤ m →
      C_rec (1 / 2 : ℝ) m = (83 / 32 : ℝ) * 9 ^ (m - 1) - (3 / 4 : ℝ) * m - 27 / 32
  | 0, hm => absurd hm (by omega)
  | 1, _ => by norm_num [C_rec]
  | m + 2, _ => by
    have ih := C_rec_half_eq (m := m + 1) (by omega)
    simp only [C_rec]
    rw [ih]
    push_cast
    rw [pow_succ]
    ring

/-- Upper bound for `θ = 1/2`: `C_m(1/2) ≤ 3 * 9^(m-1)`. -/
theorem C_rec_half_le {m : ℕ} (hm : 1 ≤ m) :
    C_rec (1 / 2 : ℝ) m ≤ 3 * (9 : ℝ) ^ (m - 1) := by
  rw [C_rec_half_eq hm]
  have hpow : (0 : ℝ) ≤ 9 ^ (m - 1) := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Exact closed form for `θ = 2/3`: `C_m(2/3) = (83/18) * 7^(m-1) - (5/3) * m - 35/18`. -/
theorem C_rec_twothirds_eq :
    ∀ {m : ℕ}, 1 ≤ m →
      C_rec (2 / 3 : ℝ) m = (83 / 18 : ℝ) * 7 ^ (m - 1) - (5 / 3 : ℝ) * m - 35 / 18
  | 0, hm => absurd hm (by omega)
  | 1, _ => by norm_num [C_rec]
  | m + 2, _ => by
    have ih := C_rec_twothirds_eq (m := m + 1) (by omega)
    simp only [C_rec]
    rw [ih]
    push_cast
    rw [pow_succ]
    ring

/-- Upper bound for `θ = 2/3`: `C_m(2/3) ≤ 5 * 7^(m-1)`. -/
theorem C_rec_twothirds_le {m : ℕ} (hm : 1 ≤ m) :
    C_rec (2 / 3 : ℝ) m ≤ 5 * (7 : ℝ) ^ (m - 1) := by
  rw [C_rec_twothirds_eq hm]
  have hpow : (0 : ℝ) ≤ 7 ^ (m - 1) := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

end DefinableSelector
