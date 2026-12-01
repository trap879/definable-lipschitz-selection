import DefinableSelector.Tarski.Cells

/-!
# One polynomial on the cells of a finite set

Let `K` be a real closed field, `Zs ⊆ K` finite and `p ≠ 0` a polynomial whose derivative has all
its roots in `Zs`. On each open cell of `Zs` (`InCell Zs x`, the points with the same position as
`x`), `p'` has constant nonzero sign `δ`, so `p` is strictly monotone there. Hence:

* `root_unique`: each cell contains at most one root of `p`;
* `sign_of_root`: next to a root `ρ` in the cell, `sign p(w) = ±δ` according to the side of `ρ`;
* `sign_of_noroot`: in a cell without roots, `sign p(x)` is the sign `sR` of `p` at the right end
  of the cell (at `+∞`, the sign of the leading coefficient) when that is nonzero, and `-δ`
  otherwise;
* `exists_root_iff`: the cell contains a root iff `sR = δ` and `sL = -δ`, where `sL` is the sign at
  the left end (at `-∞`, the leading sign times `(-1)^deg`).
-/

namespace DefinableSelector
namespace Tarski

open Polynomial Finset

set_option linter.unusedSectionVars false

variable {K : Type*} [LinearOrderedField K] [IsRCF K]

/-- `w` lies in the open cell of `Zs` containing `x`. -/
def InCell (Zs : Finset K) (x w : K) : Prop := w ∉ Zs ∧ ∀ z ∈ Zs, z < w ↔ z < x

/-- The sign of `p` at the right end of the cell of `x`. -/
noncomputable def sR (Zs : Finset K) (p : K[X]) (x : K) : SignType :=
  if h : (Zs.filter (x < ·)).Nonempty then SignType.sign (p.eval ((Zs.filter (x < ·)).min' h))
  else SignType.sign p.leadingCoeff

/-- The sign of `p` at the left end of the cell of `x`. -/
noncomputable def sL (Zs : Finset K) (p : K[X]) (x : K) : SignType :=
  if h : (Zs.filter (· < x)).Nonempty then SignType.sign (p.eval ((Zs.filter (· < x)).max' h))
  else SignType.sign p.leadingCoeff * (-1) ^ p.natDegree

section Cells

variable {Zs : Finset K}

lemma inCell_self {x : K} (hx : x ∉ Zs) : InCell Zs x x := ⟨hx, fun _ _ => Iff.rfl⟩

lemma InCell.trans {x w c : K} (hw : InCell Zs x w) (hc : InCell Zs w c) : InCell Zs x c :=
  ⟨hc.1, fun z hz => (hc.2 z hz).trans (hw.2 z hz)⟩

lemma InCell.symm {x w : K} (hx : x ∉ Zs) (hw : InCell Zs x w) : InCell Zs w x :=
  ⟨hx, fun z hz => (hw.2 z hz).symm⟩

/-- A point between two points of a cell lies in the cell. -/
lemma InCell.between {x u v c : K} (hu : InCell Zs x u) (hv : InCell Zs x v) (h1 : u < c)
    (h2 : c < v) : InCell Zs x c := by
  have := samePos_between hu.1 hv.1 (fun z hz => (hu.2 z hz).trans (hv.2 z hz).symm) h1 h2
  exact ⟨this.1, fun z hz => (this.2 z hz).trans (hu.2 z hz)⟩

/-- Bounds by the neighbours of `x` in `Zs` put a point in the cell of `x`. -/
lemma inCell_of_bounds {x c : K} (hx : x ∉ Zs) (hlo : ∀ z ∈ Zs, z < x → z < c)
    (hhi : ∀ z ∈ Zs, x < z → c < z) : InCell Zs x c := by
  have hne : ∀ z ∈ Zs, z ≠ x := fun z hz h => hx (h ▸ hz)
  refine ⟨fun hc => ?_, fun z hz => ⟨fun h => ?_, hlo z hz⟩⟩
  · rcases lt_or_gt_of_ne (hne c hc) with h | h
    · exact lt_irrefl _ (hlo c hc h)
    · exact lt_irrefl _ (hhi c hc h)
  · rcases lt_or_gt_of_ne (hne z hz) with h' | h'
    · exact h'
    · exact absurd (hhi z hz h') (not_lt.2 h.le)

end Cells

variable {Zs : Finset K} {p : K[X]} (hp : p ≠ 0)
  (hZ : ∀ c, (derivative p).eval c = 0 → c ∈ Zs)
include hp hZ

lemma deriv_ne {x : K} (hx : x ∉ Zs) : (derivative p).eval x ≠ 0 := fun h => hx (hZ x h)

lemma sign_deriv_ne {x : K} (hx : x ∉ Zs) : SignType.sign ((derivative p).eval x) ≠ 0 := by
  rw [Ne, sign_eq_zero_iff]; exact deriv_ne hp hZ hx

/-- `p'` has constant sign on a cell. -/
lemma sign_deriv_cell {x w : K} (hx : x ∉ Zs) (hw : InCell Zs x w) :
    SignType.sign ((derivative p).eval w) = SignType.sign ((derivative p).eval x) :=
  sign_eq_of_samePos (fun _ c hc => hZ c hc) hw.1 hx hw.2

/-- On a cell `p` is strictly monotone in the direction `δ = sign p'`. -/
lemma sign_sub_cell {x u v : K} (hx : x ∉ Zs) (huv : u < v)
    (hcell : ∀ c, u < c → c < v → InCell Zs x c) :
    SignType.sign (p.eval v - p.eval u) = SignType.sign ((derivative p).eval x) := by
  have hδ := sign_deriv_ne hp hZ hx
  have hc : ∀ c, u < c → c < v →
      SignType.sign ((derivative p).eval c) = SignType.sign ((derivative p).eval x) :=
    fun c h1 h2 => sign_deriv_cell hp hZ hx (hcell c h1 h2)
  rcases lt_or_gt_of_ne (deriv_ne hp hZ hx) with hneg | hpos
  · have := strictAntiOn_of_deriv_neg p (a := u) (b := v) (fun c h1 h2 => by
      have := hc c h1 h2; rw [sign_neg hneg] at this; exact sign_eq_neg_one_iff.1 this)
      u v le_rfl huv le_rfl
    rw [sign_neg hneg, sign_neg (by linarith)]
  · have := strictMonoOn_of_deriv_pos p (a := u) (b := v) (fun c h1 h2 => by
      have := hc c h1 h2; rw [sign_pos hpos] at this; exact sign_eq_one_iff.1 this)
      u v le_rfl huv le_rfl
    rw [sign_pos hpos, sign_pos (by linarith)]

/-- **Each cell contains at most one root.** -/
lemma root_unique {x ρ₁ ρ₂ : K} (h₁ : InCell Zs x ρ₁) (h₂ : InCell Zs x ρ₂)
    (hr₁ : p.eval ρ₁ = 0) (hr₂ : p.eval ρ₂ = 0) : ρ₁ = ρ₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, hc1, hc2, hc3⟩ := exists_deriv_root hp h hr₁ hr₂
    exact (InCell.between h₁ h₂ hc1 hc2).1 (hZ c hc3)
  · obtain ⟨c, hc1, hc2, hc3⟩ := exists_deriv_root hp h hr₂ hr₁
    exact (InCell.between h₂ h₁ hc1 hc2).1 (hZ c hc3)

/-- **The sign next to a root** in the cell. -/
lemma sign_of_root {x ρ w : K} (hx : x ∉ Zs) (hρ : InCell Zs x ρ) (hr : p.eval ρ = 0)
    (hw : InCell Zs x w) (hne : w ≠ ρ) :
    SignType.sign (p.eval w) =
      if ρ < w then SignType.sign ((derivative p).eval x)
      else -SignType.sign ((derivative p).eval x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (not_lt.2 h.le)]
    have := sign_sub_cell hp hZ hx h fun c h1 h2 => InCell.between hw hρ h1 h2
    rw [hr, zero_sub, Left.sign_neg] at this
    rw [← this, neg_neg]
  · rw [if_pos h]
    have := sign_sub_cell hp hZ hx h fun c h1 h2 => InCell.between hρ hw h1 h2
    rwa [hr, sub_zero] at this

/-! ### The ends of a cell -/

omit hp hZ in
/-- Points between a point of the cell and the right neighbour of `x` lie in the cell. -/
lemma inCell_to_right {x w c : K} (hx : x ∉ Zs) (hw : InCell Zs x w)
    (hR : (Zs.filter (x < ·)).Nonempty) (h1 : w < c) (h2 : c < (Zs.filter (x < ·)).min' hR) :
    InCell Zs x c := by
  refine inCell_of_bounds hx (fun z hz hzx => ((hw.2 z hz).2 hzx).trans h1) fun z hz hxz => ?_
  exact h2.trans_le ((Zs.filter (x < ·)).min'_le z (Finset.mem_filter.2 ⟨hz, hxz⟩))

omit hp hZ in
/-- Points between the left neighbour of `x` and a point of the cell lie in the cell. -/
lemma inCell_to_left {x w c : K} (hx : x ∉ Zs) (hw : InCell Zs x w)
    (hL : (Zs.filter (· < x)).Nonempty) (h1 : (Zs.filter (· < x)).max' hL < c) (h2 : c < w) :
    InCell Zs x c := by
  refine inCell_of_bounds hx (fun z hz hzx => ?_) fun z hz hxz => ?_
  · exact lt_of_le_of_lt ((Zs.filter (· < x)).le_max' z (Finset.mem_filter.2 ⟨hz, hzx⟩)) h1
  · have : ¬ z < w := fun h => absurd ((hw.2 z hz).1 h) (not_lt.2 hxz.le)
    exact h2.trans_le (not_lt.1 this)

omit hp hZ in
/-- Without a right neighbour, every point to the right of a cell point lies in the cell. -/
lemma inCell_right_unbounded {x w c : K} (hx : x ∉ Zs) (hw : InCell Zs x w)
    (hR : ¬ (Zs.filter (x < ·)).Nonempty) (h1 : w < c) : InCell Zs x c := by
  refine inCell_of_bounds hx (fun z hz hzx => ((hw.2 z hz).2 hzx).trans h1) fun z hz hxz => ?_
  exact absurd ⟨z, Finset.mem_filter.2 ⟨hz, hxz⟩⟩ hR

omit hp hZ in
/-- Without a left neighbour, every point to the left of a cell point lies in the cell. -/
lemma inCell_left_unbounded {x w c : K} (hx : x ∉ Zs) (hw : InCell Zs x w)
    (hL : ¬ (Zs.filter (· < x)).Nonempty) (h2 : c < w) : InCell Zs x c := by
  refine inCell_of_bounds hx (fun z hz hzx => absurd ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩ hL)
    fun z hz hxz => ?_
  have : ¬ z < w := fun h => absurd ((hw.2 z hz).1 h) (not_lt.2 hxz.le)
  exact h2.trans_le (not_lt.1 this)

omit hZ in
/-- A point beyond all roots of `p` and beyond a given point. -/
lemma exists_right_of_roots (x : K) : ∃ t, x < t ∧ ∀ r, p.eval r = 0 → r < t := by
  classical
  refine ⟨(insert x p.roots.toFinset).max' (insert_nonempty _ _) + 1, ?_, fun r hr => ?_⟩
  · have := (insert x p.roots.toFinset).le_max' x (mem_insert_self _ _); linarith
  · have : r ∈ insert x p.roots.toFinset :=
      mem_insert_of_mem (Multiset.mem_toFinset.2 ((mem_roots hp).2 hr))
    have := (insert x p.roots.toFinset).le_max' r this; linarith

omit hZ in
/-- A point before all roots of `p` and before a given point. -/
lemma exists_left_of_roots (x : K) : ∃ t, t < x ∧ ∀ r, p.eval r = 0 → t < r := by
  classical
  refine ⟨(insert x p.roots.toFinset).min' (insert_nonempty _ _) - 1, ?_, fun r hr => ?_⟩
  · have := (insert x p.roots.toFinset).min'_le x (mem_insert_self _ _); linarith
  · have : r ∈ insert x p.roots.toFinset :=
      mem_insert_of_mem (Multiset.mem_toFinset.2 ((mem_roots hp).2 hr))
    have := (insert x p.roots.toFinset).min'_le r this; linarith

/-- **The sign on a cell without roots.** -/
lemma sign_of_noroot {x : K} (hx : x ∉ Zs) (hno : ∀ w, InCell Zs x w → p.eval w ≠ 0) :
    SignType.sign (p.eval x) =
      if sR Zs p x ≠ 0 then sR Zs p x else -SignType.sign ((derivative p).eval x) := by
  unfold sR
  split_ifs with hR h0 h0
  · -- `p(b) ≠ 0`: no root on `[x, b]`
    set b := (Zs.filter (x < ·)).min' hR
    have hxb : x < b := (Finset.mem_filter.1 ((Zs.filter (x < ·)).min'_mem hR)).2
    have hpb : p.eval b ≠ 0 := by rwa [Ne, sign_eq_zero_iff] at h0
    refine sign_eq_of_no_root p hxb.le fun c h1 h2 => ?_
    rcases h2.lt_or_eq with h2 | rfl
    · rcases h1.lt_or_eq with h1 | rfl
      · exact hno c (inCell_to_right hx (inCell_self hx) hR h1 h2)
      · exact hno _ (inCell_self hx)
    · exact hpb
  · -- `p(b) = 0`
    set b := (Zs.filter (x < ·)).min' hR
    have hxb : x < b := (Finset.mem_filter.1 ((Zs.filter (x < ·)).min'_mem hR)).2
    have hpb : p.eval b = 0 := by push_neg at h0; exact sign_eq_zero_iff.1 h0
    have := sign_sub_cell hp hZ hx hxb fun c h1 h2 => inCell_to_right hx (inCell_self hx) hR h1 h2
    rw [hpb, zero_sub, Left.sign_neg] at this
    rw [← this, neg_neg]
  · -- no right neighbour: all roots lie left of `x`
    refine sign_eval_of_roots_lt hp fun r hr => ?_
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · exact hno r (inCell_right_unbounded hx (inCell_self hx) hR h) hr
    · exact hno _ (inCell_self hx) hr
  · exact absurd (sign_eq_zero_iff.1 (by push_neg at h0; exact h0))
      (leadingCoeff_ne_zero.2 hp)

/-- **When a cell contains a root.** -/
lemma exists_root_iff {x : K} (hx : x ∉ Zs) :
    (∃ ρ, InCell Zs x ρ ∧ p.eval ρ = 0) ↔
      (sR Zs p x = SignType.sign ((derivative p).eval x) ∧
        sL Zs p x = -SignType.sign ((derivative p).eval x)) := by
  set δ := SignType.sign ((derivative p).eval x)
  have hδ : δ ≠ 0 := sign_deriv_ne hp hZ hx
  constructor
  · rintro ⟨ρ, hρ, hr⟩
    constructor
    · unfold sR
      split_ifs with hR
      · set b := (Zs.filter (x < ·)).min' hR
        have hbmem := Finset.mem_filter.1 ((Zs.filter (x < ·)).min'_mem hR)
        have hρb : ρ < b := by
          have : ¬ b < ρ := fun h => absurd ((hρ.2 b hbmem.1).1 h) (not_lt.2 hbmem.2.le)
          exact lt_of_le_of_ne (not_lt.1 this) fun h => hρ.1 (h ▸ hbmem.1)
        have := sign_sub_cell hp hZ hx hρb fun c h1 h2 => inCell_to_right hx hρ hR h1 h2
        rwa [hr, sub_zero] at this
      · obtain ⟨t, hρt, ht⟩ := exists_right_of_roots hp ρ
        have h1 := sign_eval_of_roots_lt hp ht
        have := sign_sub_cell hp hZ hx hρt fun c h1 h2 =>
          inCell_right_unbounded hx hρ hR h1
        rw [hr, sub_zero] at this
        rw [← h1, this]
    · unfold sL
      split_ifs with hL
      · set a := (Zs.filter (· < x)).max' hL
        have hamem := Finset.mem_filter.1 ((Zs.filter (· < x)).max'_mem hL)
        have haρ : a < ρ := (hρ.2 a hamem.1).2 hamem.2
        have := sign_sub_cell hp hZ hx haρ fun c h1 h2 => inCell_to_left hx hρ hL h1 h2
        rw [hr, zero_sub, Left.sign_neg] at this
        rw [← neg_neg (SignType.sign (p.eval a)), this]
      · obtain ⟨t, htρ, ht⟩ := exists_left_of_roots hp ρ
        have h1 := sign_eval_of_lt_roots hp ht
        have := sign_sub_cell hp hZ hx htρ fun c h1 h2 =>
          inCell_left_unbounded hx hρ hL h2
        rw [hr, zero_sub, Left.sign_neg] at this
        rw [← h1, ← neg_neg (SignType.sign (p.eval t)), this]
  · rintro ⟨hR', hL'⟩
    -- a right point `v` with sign `δ` and a left point `u` with sign `-δ`
    obtain ⟨v, hxv, hv, hvb⟩ : ∃ v, x < v ∧ SignType.sign (p.eval v) = δ ∧
        ∀ z ∈ Zs, x < z → v ≤ z := by
      unfold sR at hR'
      split_ifs at hR' with hR
      · set b := (Zs.filter (x < ·)).min' hR
        have hbmem := Finset.mem_filter.1 ((Zs.filter (x < ·)).min'_mem hR)
        exact ⟨b, hbmem.2, hR', fun z hz hxz =>
          (Zs.filter (x < ·)).min'_le z (Finset.mem_filter.2 ⟨hz, hxz⟩)⟩
      · obtain ⟨t, hxt, ht⟩ := exists_right_of_roots hp x
        exact ⟨t, hxt, (sign_eval_of_roots_lt hp ht).trans hR', fun z hz hxz =>
          absurd ⟨z, Finset.mem_filter.2 ⟨hz, hxz⟩⟩ hR⟩
    obtain ⟨u, hux, hu, hua⟩ : ∃ u, u < x ∧ SignType.sign (p.eval u) = -δ ∧
        ∀ z ∈ Zs, z < x → z ≤ u := by
      unfold sL at hL'
      split_ifs at hL' with hL
      · set a := (Zs.filter (· < x)).max' hL
        have hamem := Finset.mem_filter.1 ((Zs.filter (· < x)).max'_mem hL)
        exact ⟨a, hamem.2, hL', fun z hz hzx =>
          (Zs.filter (· < x)).le_max' z (Finset.mem_filter.2 ⟨hz, hzx⟩)⟩
      · obtain ⟨t, htx, ht⟩ := exists_left_of_roots hp x
        exact ⟨t, htx, (sign_eval_of_lt_roots hp ht).trans hL', fun z hz hzx =>
          absurd ⟨z, Finset.mem_filter.2 ⟨hz, hzx⟩⟩ hL⟩
    have hprod : p.eval u * p.eval v < 0 := by
      rcases lt_or_gt_of_ne (show (derivative p).eval x ≠ 0 from deriv_ne hp hZ hx) with h | h
      · have hδ' : δ = -1 := sign_neg h
        rw [hδ'] at hu hv
        have hu' : 0 < p.eval u := sign_eq_one_iff.1 (by rw [hu]; rfl)
        have hv' : p.eval v < 0 := sign_eq_neg_one_iff.1 hv
        nlinarith
      · have hδ' : δ = 1 := sign_pos h
        rw [hδ'] at hu hv
        have hu' : p.eval u < 0 := sign_eq_neg_one_iff.1 hu
        have hv' : 0 < p.eval v := sign_eq_one_iff.1 hv
        nlinarith
    obtain ⟨c, h1, h2, h3⟩ := IsRCF.ivt' p (hux.trans hxv).le hprod.le
    have hcu : u < c := lt_of_le_of_ne h1 fun h => by
      rw [h, h3, zero_mul] at hprod; exact lt_irrefl _ hprod
    have hcv : c < v := lt_of_le_of_ne h2 fun h => by
      rw [← h, h3, mul_zero] at hprod; exact lt_irrefl _ hprod
    exact ⟨c, inCell_of_bounds hx (fun z hz hzx => (hua z hz hzx).trans_lt hcu)
      (fun z hz hxz => hcv.trans_le (hvb z hz hxz)), h3⟩

end Tarski
end DefinableSelector
