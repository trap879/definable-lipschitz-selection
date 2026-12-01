import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Sign
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Defs
import Mathlib.Tactic

/-!
# Real closed fields

A *real closed field* (`IsRCF`) is a linearly ordered field in which every polynomial has the
intermediate value property. This is one of the standard equivalent axiomatizations of real closed
fields; `IsRCF.exists_sq_eq` and `IsRCF.exists_root_of_odd` give the other usual axioms, and `ℝ` is
an instance.

The facts about one polynomial used for quantifier elimination:

* `sign_eq_of_no_root`: a polynomial without roots on `[a, b]` has the same sign at `a` and `b`.
* `exists_deriv_root`: Rolle's theorem, and `exists_mvt`: the mean value theorem.
* `strictMonoOn_of_deriv_pos`: a polynomial whose derivative is positive on an interval is strictly
  increasing on its closure.
* `sign_eval_of_roots_lt`, `sign_eval_of_lt_roots`: beyond all roots the sign is that of the
  leading coefficient, times `(-1)^deg` on the left.
-/

namespace DefinableSelector
namespace Tarski

open Polynomial Finset

/-- **Real closed fields:** linearly ordered fields in which every polynomial has the
intermediate value property. -/
class IsRCF (R : Type*) [LinearOrderedField R] : Prop where
  ivt : ∀ (p : R[X]) {a b : R}, a ≤ b → p.eval a ≤ 0 → 0 ≤ p.eval b →
    ∃ c, a ≤ c ∧ c ≤ b ∧ p.eval c = 0

variable {R : Type*} [LinearOrderedField R] [IsRCF R]

namespace IsRCF

/-- The intermediate value property for a sign change in either direction. -/
lemma ivt' (p : R[X]) {a b : R} (hab : a ≤ b) (h : p.eval a * p.eval b ≤ 0) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  rcases le_total (p.eval a) 0 with ha | ha
  · rcases le_total 0 (p.eval b) with hb | hb
    · exact IsRCF.ivt p hab ha hb
    · -- both nonpositive: the product is nonnegative, so one of them vanishes
      have : p.eval a * p.eval b = 0 := le_antisymm h (mul_nonneg_of_nonpos_of_nonpos ha hb)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact ⟨a, le_rfl, hab, h0⟩
      · exact ⟨b, hab, le_rfl, h0⟩
  · rcases le_total (p.eval b) 0 with hb | hb
    · obtain ⟨c, h1, h2, h3⟩ := IsRCF.ivt (-p) hab (by simpa using ha) (by simpa using hb)
      exact ⟨c, h1, h2, by simpa using h3⟩
    · have : p.eval a * p.eval b = 0 := le_antisymm h (mul_nonneg ha hb)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact ⟨a, le_rfl, hab, h0⟩
      · exact ⟨b, hab, le_rfl, h0⟩

/-- Every nonnegative element is a square. -/
theorem exists_sq_eq {a : R} (ha : 0 ≤ a) : ∃ b, 0 ≤ b ∧ b * b = a := by
  obtain ⟨c, h1, -, h3⟩ := IsRCF.ivt (X * X - C a) (show (0 : R) ≤ a + 1 by linarith)
    (by simp [ha]) (by simp; nlinarith)
  exact ⟨c, h1, by simpa [sub_eq_zero] using h3⟩

end IsRCF

/-! ### Constancy of sign -/

/-- A polynomial without roots on `[a, b]` has the same sign at both ends. -/
theorem sign_eq_of_no_root (p : R[X]) {a b : R} (hab : a ≤ b)
    (h : ∀ c, a ≤ c → c ≤ b → p.eval c ≠ 0) : SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  by_contra hne
  have ha := h a le_rfl hab
  have hb := h b hab le_rfl
  have hprod : p.eval a * p.eval b ≤ 0 := by
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · exact absurd (by rw [sign_neg ha', sign_neg hb']) hne
    · exact (mul_neg_of_neg_of_pos ha' hb').le
    · exact (mul_neg_of_pos_of_neg ha' hb').le
    · exact absurd (by rw [sign_pos ha', sign_pos hb']) hne
  obtain ⟨c, h1, h2, h3⟩ := IsRCF.ivt' p hab hprod
  exact h c h1 h2 h3

/-- The same, for two points in either order. -/
theorem sign_eq_of_no_root' (p : R[X]) {a b : R}
    (h : ∀ c, min a b ≤ c → c ≤ max a b → p.eval c ≠ 0) :
    SignType.sign (p.eval a) = SignType.sign (p.eval b) := by
  rcases le_total a b with hab | hab
  · exact sign_eq_of_no_root p hab fun c h1 h2 => h c (by simpa [hab] using h1) (by simpa [hab] using h2)
  · exact (sign_eq_of_no_root p hab fun c h1 h2 =>
      h c (by simpa [hab] using h1) (by simpa [hab] using h2)).symm

/-! ### Rolle and the mean value theorem -/

/-- Rolle's theorem for consecutive roots. -/
lemma exists_deriv_root_consecutive {p : R[X]} (hp : p ≠ 0) {r s : R} (hrs : r < s)
    (hr : p.eval r = 0) (hs : p.eval s = 0) (hno : ∀ c, r < c → c < s → p.eval c ≠ 0) :
    ∃ c, r < c ∧ c < s ∧ (derivative p).eval c = 0 := by
  obtain ⟨q₁, hq₁, hnd₁⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp r
  have hq₁0 : q₁ ≠ 0 := by rintro rfl; simp at hq₁; exact hp hq₁
  obtain ⟨h, hh, hndh⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q₁ hq₁0 s
  generalize rootMultiplicity r p = m at hq₁
  generalize rootMultiplicity s q₁ = n at hh
  have hq₁r : q₁.eval r ≠ 0 := fun h0 => hnd₁ (dvd_iff_isRoot.2 h0)
  have hhs : h.eval s ≠ 0 := fun h0 => hndh (dvd_iff_isRoot.2 h0)
  have hsr : s - r ≠ 0 := sub_ne_zero.2 hrs.ne'
  have hq₁s : q₁.eval s = 0 := by
    have := hs; rw [hq₁, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hsr)
  have hn : 1 ≤ n := by
    by_contra h0
    push_neg at h0
    have : n = 0 := by omega
    rw [hh, this, pow_zero, one_mul] at hq₁s
    exact hhs hq₁s
  have hm : 1 ≤ m := by
    by_contra h0
    push_neg at h0
    have : m = 0 := by omega
    rw [hq₁, this, pow_zero, one_mul] at hr
    exact hq₁r hr
  have hhr : h.eval r ≠ 0 := by
    intro h0; apply hq₁r; rw [hh, eval_mul, h0, mul_zero]
  -- `h` has no roots on `[r, s]`
  have hhno : ∀ c, r ≤ c → c ≤ s → h.eval c ≠ 0 := by
    intro c h1 h2 h0
    rcases h1.lt_or_eq with h1 | rfl
    · rcases h2.lt_or_eq with h2 | rfl
      · apply hno c h1 h2
        rw [hq₁, hh, eval_mul, eval_mul, h0, mul_zero, mul_zero]
      · exact hhs h0
    · exact hhr h0
  have hsgn := sign_eq_of_no_root h hrs.le hhno
  -- the cofactor of `p'`
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  let k : R[X] := C ((m₀ : R) + 1) * (X - C s) * h + C ((n₀ : R) + 1) * (X - C r) * h +
    (X - C r) * (X - C s) * derivative h
  have hk : ∀ c, (derivative p).eval c = (c - r) ^ m₀ * (c - s) ^ n₀ * k.eval c := by
    intro c
    rw [hq₁, hh]
    simp only [k, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_natCast, Nat.cast_add,
      Nat.cast_one, sub_zero, mul_one, Nat.add_sub_cancel]
    ring
  have hkr : k.eval r = ((m₀ : R) + 1) * (r - s) * h.eval r := by simp [k]
  have hks : k.eval s = ((n₀ : R) + 1) * (s - r) * h.eval s := by simp [k]
  have hm0 : (0 : R) < (m₀ : R) + 1 := by positivity
  have hn0 : (0 : R) < (n₀ : R) + 1 := by positivity
  have hprod : k.eval r * k.eval s < 0 := by
    rw [hkr, hks]
    have h1 : 0 < h.eval r * h.eval s := by
      rcases lt_or_gt_of_ne hhr with h1 | h1
      · have : h.eval s < 0 := by
          rw [← sign_eq_neg_one_iff, ← hsgn, sign_neg h1]
        nlinarith
      · have : 0 < h.eval s := by
          rw [← sign_eq_one_iff, ← hsgn, sign_pos h1]
        positivity
    have h2 : (r - s) * (s - r) < 0 := by nlinarith
    have : ((m₀ : R) + 1) * (r - s) * h.eval r * (((n₀ : R) + 1) * (s - r) * h.eval s) =
        ((m₀ : R) + 1) * ((n₀ : R) + 1) * ((r - s) * (s - r)) * (h.eval r * h.eval s) := by ring
    rw [this]
    have h3 : 0 < ((m₀ : R) + 1) * ((n₀ : R) + 1) := by positivity
    nlinarith [mul_pos h3 h1]
  obtain ⟨c, h1, h2, h3⟩ := IsRCF.ivt' k hrs.le hprod.le
  have hcr : c ≠ r := by rintro rfl; rw [h3, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hcs : c ≠ s := by rintro rfl; rw [h3, mul_zero] at hprod; exact lt_irrefl _ hprod
  exact ⟨c, lt_of_le_of_ne h1 hcr.symm, lt_of_le_of_ne h2 hcs, by rw [hk, h3, mul_zero]⟩

/-- **Rolle's theorem** for polynomials over a real closed field. -/
theorem exists_deriv_root {p : R[X]} (hp : p ≠ 0) {r s : R} (hrs : r < s)
    (hr : p.eval r = 0) (hs : p.eval s = 0) : ∃ c, r < c ∧ c < s ∧ (derivative p).eval c = 0 := by
  classical
  -- the least root of `p` in `(r, s]`
  set T := (p.roots.toFinset).filter (fun x => r < x ∧ x ≤ s)
  have hsT : s ∈ T := by
    simp only [T, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact ⟨hs, hrs, le_rfl⟩
  set s' := T.min' ⟨s, hsT⟩
  have hs'T : s' ∈ T := T.min'_mem _
  simp only [T, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def] at hs'T
  obtain ⟨hs'0, hrs', hs's⟩ := hs'T
  have hno : ∀ c, r < c → c < s' → p.eval c ≠ 0 := by
    intro c h1 h2 h0
    have hcT : c ∈ T := by
      simp only [T, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
      exact ⟨h0, h1, h2.le.trans hs's⟩
    exact absurd (T.min'_le c hcT) (not_le.2 h2)
  obtain ⟨c, h1, h2, h3⟩ := exists_deriv_root_consecutive hp hrs' hr hs'0 hno
  exact ⟨c, h1, h2.trans_le hs's, h3⟩

/-- **The mean value theorem** for polynomials over a real closed field. -/
theorem exists_mvt (p : R[X]) {a b : R} (hab : a < b) :
    ∃ c, a < c ∧ c < b ∧ p.eval b - p.eval a = (b - a) * (derivative p).eval c := by
  set g : R[X] := C (b - a) * p - C (p.eval b - p.eval a) * X -
    C ((b - a) * p.eval a - (p.eval b - p.eval a) * a)
  have hga : g.eval a = 0 := by simp [g]
  have hgb : g.eval b = 0 := by simp [g]; ring
  have hg' : ∀ c, (derivative g).eval c = (b - a) * (derivative p).eval c - (p.eval b - p.eval a) := by
    intro c; simp [g]
  by_cases hg : g = 0
  · refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
    have := hg' ((a + b) / 2)
    rw [hg, derivative_zero, eval_zero] at this
    linarith
  · obtain ⟨c, h1, h2, h3⟩ := exists_deriv_root hg hab hga hgb
    refine ⟨c, h1, h2, ?_⟩
    rw [hg'] at h3
    linarith

/-- A polynomial whose derivative is positive on `(a, b)` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_of_deriv_pos (p : R[X]) {a b : R}
    (h : ∀ c, a < c → c < b → 0 < (derivative p).eval c) :
    ∀ x y, a ≤ x → x < y → y ≤ b → p.eval x < p.eval y := by
  intro x y hx hxy hy
  obtain ⟨c, h1, h2, h3⟩ := exists_mvt p hxy
  have := h c (hx.trans_lt h1) (h2.trans_le hy)
  nlinarith [sub_pos.2 hxy]

/-- A polynomial whose derivative is negative on `(a, b)` is strictly decreasing on `[a, b]`. -/
theorem strictAntiOn_of_deriv_neg (p : R[X]) {a b : R}
    (h : ∀ c, a < c → c < b → (derivative p).eval c < 0) :
    ∀ x y, a ≤ x → x < y → y ≤ b → p.eval y < p.eval x := by
  intro x y hx hxy hy
  have := strictMonoOn_of_deriv_pos (-p) (a := a) (b := b) (fun c h1 h2 => by
    simpa using h c h1 h2) x y hx hxy hy
  simpa using this

/-! ### The sign beyond all roots -/

/-- Cauchy's root bound `1 + ∑_{i<d} |aᵢ|/|a_d|`. -/
noncomputable def cauchyB (p : R[X]) : R :=
  1 + (∑ i ∈ range p.natDegree, |p.coeff i|) / |p.leadingCoeff|

omit [IsRCF R] in
lemma one_le_cauchyB (p : R[X]) : 1 ≤ cauchyB p := by
  unfold cauchyB
  have : 0 ≤ (∑ i ∈ range p.natDegree, |p.coeff i|) / |p.leadingCoeff| :=
    div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (abs_nonneg _)
  linarith

omit [IsRCF R] in
/-- **Cauchy's bound:** for `|t| ≥ 1 + ∑_{i<d} |aᵢ|/|a_d|`, the sign of `p(t)` is that of its
leading term. -/
lemma sign_eval_far (p : R[X]) (hp : p ≠ 0) {t : R} (ht : cauchyB p ≤ |t|) :
    SignType.sign (p.eval t) = SignType.sign (p.leadingCoeff * t ^ p.natDegree) := by
  unfold cauchyB at ht
  set d := p.natDegree
  set S := ∑ i ∈ range d, |p.coeff i|
  have hlc : 0 < |p.leadingCoeff| := abs_pos.2 (leadingCoeff_ne_zero.2 hp)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  have ht1 : 1 ≤ |t| := le_trans (le_add_of_nonneg_right (div_nonneg hS hlc.le)) ht
  have hsplit : p.eval t = p.leadingCoeff * t ^ d + ∑ i ∈ range d, p.coeff i * t ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, add_comm]; rfl
  have hrest : |∑ i ∈ range d, p.coeff i * t ^ i| ≤ S * |t| ^ (d - 1) := by
    calc |∑ i ∈ range d, p.coeff i * t ^ i| ≤ ∑ i ∈ range d, |p.coeff i * t ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range d, |p.coeff i| * |t| ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ht1 (by simp at hi; omega)) (abs_nonneg _)
      _ = S * |t| ^ (d - 1) := by rw [Finset.sum_mul]
  by_cases hd : d = 0
  · have : ∑ i ∈ range d, p.coeff i * t ^ i = 0 := by rw [hd]; simp
    rw [hsplit, this, add_zero]
  have hlead : S * |t| ^ (d - 1) < |p.leadingCoeff * t ^ d| := by
    rw [abs_mul, abs_pow]
    have hpow : |t| ^ d = |t| * |t| ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    have htpos : 0 < |t| ^ (d - 1) := pow_pos (by linarith) _
    have h1 : S < |p.leadingCoeff| * |t| := by
      have := mul_le_mul_of_nonneg_left ht hlc.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hlc.ne'] at this
      linarith
    nlinarith
  have hne : p.leadingCoeff * t ^ d ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hlead; linarith [mul_nonneg hS (pow_nonneg (abs_nonneg t) (d - 1))]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [sign_neg hneg, sign_neg]
    rw [abs_of_neg hneg] at hlead
    rw [hsplit]
    have := neg_abs_le (∑ i ∈ range d, p.coeff i * t ^ i)
    have := le_abs_self (∑ i ∈ range d, p.coeff i * t ^ i)
    linarith
  · rw [sign_pos hpos, sign_pos]
    rw [abs_of_pos hpos] at hlead
    rw [hsplit]
    have := neg_abs_le (∑ i ∈ range d, p.coeff i * t ^ i)
    linarith

/-- To the right of all roots, the sign of a polynomial is that of its leading coefficient. -/
theorem sign_eval_of_roots_lt {p : R[X]} (hp : p ≠ 0) {x : R} (hx : ∀ r, p.eval r = 0 → r < x) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
  set t := max x (cauchyB p)
  have hB : cauchyB p ≤ |t| := (le_max_right x _).trans (le_abs_self t)
  have htpos : 0 < t :=
    lt_of_lt_of_le (by linarith [one_le_cauchyB p]) (le_max_right x (cauchyB p))
  have h1 : SignType.sign (p.eval x) = SignType.sign (p.eval t) :=
    sign_eq_of_no_root p (le_max_left x _) fun c hc _ h0 => absurd (hx c h0) (not_lt.2 hc)
  rw [h1, sign_eval_far p hp hB, sign_mul, sign_pow, sign_pos htpos, one_pow, mul_one]

/-- To the left of all roots, the sign is that of the leading coefficient times `(-1)^deg`. -/
theorem sign_eval_of_lt_roots {p : R[X]} (hp : p ≠ 0) {x : R} (hx : ∀ r, p.eval r = 0 → x < r) :
    SignType.sign (p.eval x) = SignType.sign p.leadingCoeff * (-1) ^ p.natDegree := by
  set B := cauchyB p
  have hBpos : 0 < B := by linarith [one_le_cauchyB p]
  set t := min x (-B)
  have htneg : t < 0 := lt_of_le_of_lt (min_le_right x (-B)) (by linarith)
  have hB : B ≤ |t| := by
    rw [abs_of_neg htneg]; have := min_le_right x (-B); linarith
  have h1 : SignType.sign (p.eval t) = SignType.sign (p.eval x) :=
    sign_eq_of_no_root p (min_le_left x (-B)) fun c _ hc h0 => absurd (hx c h0) (not_lt.2 hc)
  rw [← h1, sign_eval_far p hp hB, sign_mul, sign_pow, sign_neg htneg]

/-- Polynomials of odd degree have roots. -/
theorem IsRCF.exists_root_of_odd {p : R[X]} (hodd : Odd p.natDegree) : ∃ c, p.eval c = 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hodd
  set B := cauchyB p
  have hBpos : 0 < B := by linarith [one_le_cauchyB p]
  have h1 := sign_eval_far p hp (t := B) (by rw [abs_of_pos hBpos])
  have h2 := sign_eval_far p hp (t := -B) (by rw [abs_neg, abs_of_pos hBpos])
  rw [sign_mul, sign_pow, sign_pos hBpos, one_pow, mul_one] at h1
  rw [sign_mul, sign_pow, sign_neg (by linarith : -B < 0), hodd.neg_one_pow, mul_neg_one] at h2
  have hprod : p.eval (-B) * p.eval B ≤ 0 := by
    have hlc := leadingCoeff_ne_zero.2 hp
    rcases lt_or_gt_of_ne hlc with hl | hl
    · rw [sign_neg hl] at h1 h2
      have hb : p.eval B < 0 := sign_eq_neg_one_iff.1 h1
      have ha : 0 < p.eval (-B) := sign_eq_one_iff.1 (by rw [h2]; rfl)
      nlinarith
    · rw [sign_pos hl] at h1 h2
      have hb : 0 < p.eval B := sign_eq_one_iff.1 h1
      have ha : p.eval (-B) < 0 := sign_eq_neg_one_iff.1 (by rw [h2])
      nlinarith
  obtain ⟨c, -, -, hc⟩ := IsRCF.ivt' p (by linarith : -B ≤ B) hprod
  exact ⟨c, hc⟩

/-- **The real numbers are a real closed field.** -/
instance : IsRCF ℝ where
  ivt p a b hab ha hb := by
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc hab p.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨c, h1, h2, h3⟩

end Tarski
end DefinableSelector
