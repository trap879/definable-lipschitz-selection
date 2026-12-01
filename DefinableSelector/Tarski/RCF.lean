import DefinableSelector.Tarski.QE
import DefinableSelector.DefinablyComplete

/-!
# Consequences of Tarski's theorem

* `rcf_transfer`, `rcf_elementarilyEquivalent_real`: a sentence of the language of ordered rings
  holds in one real closed field iff it holds in another; every real closed field is
  elementarily equivalent to `ℝ`. A quantifier-free sentence compares integers
  (`realize_qf_sentence`).
* `isOMinimal_rcf`: every real closed field is o-minimal. A definable subset of `R` is defined
  by a quantifier-free formula with parameters, which is a sign condition on finitely many
  polynomials in one variable; it is a union of roots and of open cells between consecutive
  roots.
* `theorem_2_1_rcf`: Theorem 2.1 for definable families over every real closed field.
-/

namespace DefinableSelector
namespace Tarski

open FirstOrder FirstOrder.Language Polynomial Set
open DefinableSelector.OMinimal.Polytope (orderedRing orderedRingStr)
open DefinableSelector.OMinimal.DefComplete (IsOMinimal)
open DefinableSelector.RealDefinability

attribute [local instance] orderedRingStr

universe u v

/-! ### Completeness -/

lemma sign_intCast {R : Type*} [LinearOrderedField R] (q : ℤ) :
    SignType.sign (q : R) = SignType.sign q := by
  rcases lt_trichotomy q 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (Int.cast_lt_zero.2 h)]
  · simp
  · rw [sign_pos h, sign_pos (Int.cast_pos.2 h)]

/-- The (empty) valuation of the variables of a sentence in `ℤ`. -/
def noVar : Empty ⊕ Fin 0 → ℤ := fun b => b.elim Empty.elim Fin.elim0

/-- **Quantifier-free sentences are decided by integer arithmetic**, the same way in every
ordered field. -/
lemma realize_qf_sentence {R : Type*} [LinearOrderedField R]
    {ψ : orderedRing.BoundedFormula Empty 0} (hψ : ψ.IsQF) :
    ψ.Realize (default : Empty → R) (default : Fin 0 → R) ↔
      semG (evalT noVar) (fun q : ℤ => SignType.sign q) ψ := by
  rw [realize_semG hψ noVar (Int.castRingHom R) default default
    (fun b => b.elim (fun e => e.elim) (fun i => i.elim0))]
  simp only [eq_intCast, sign_intCast]

/-- **Transfer between real closed fields.** -/
theorem rcf_transfer (φ : orderedRing.Sentence) (M : Type u) [LinearOrderedField M] [IsRCF M]
    (N : Type v) [LinearOrderedField N] [IsRCF N] : M ⊨ φ ↔ N ⊨ φ := by
  obtain ⟨ψ, hψ, e, e'⟩ := tarski_qe.{u, v, 0} φ
  simp only [Sentence.Realize, Formula.Realize]
  rw [e M, e' N, realize_qf_sentence hψ, realize_qf_sentence hψ]

/-- **Completeness of the theory of real closed fields**: any two real closed fields are
elementarily equivalent in the language of ordered rings. -/
theorem rcf_elementarilyEquivalent (M : Type u) [LinearOrderedField M] [IsRCF M]
    (N : Type v) [LinearOrderedField N] [IsRCF N] : orderedRing.ElementarilyEquivalent M N :=
  elementarilyEquivalent_iff.2 fun φ => rcf_transfer φ M N

/-- Every real closed field is elementarily equivalent to `ℝ`. -/
theorem rcf_elementarilyEquivalent_real (R : Type u) [LinearOrderedField R] [IsRCF R] :
    orderedRing.ElementarilyEquivalent R ℝ :=
  rcf_elementarilyEquivalent R ℝ

/-! ### O-minimality -/

/-- **Every real closed field is o-minimal** in the language of ordered rings. -/
theorem isOMinimal_rcf (R : Type u) [LinearOrderedField R] [IsRCF R] :
    IsOMinimal R orderedRing := by
  classical
  intro s hs
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hs
  obtain ⟨ψ, hψ, e, -⟩ := tarski_qe.{u, u, u} φ
  let ρ : ((univ : Set R) ⊕ Fin 1) ⊕ Fin 0 → R[X] :=
    Sum.elim (Sum.elim (fun r => C r.1) (fun _ => X)) Fin.elim0
  have hmem : ∀ x : R, x ∈ s ↔ semG (evalT ρ) (fun q => SignType.sign (q.eval x)) ψ := by
    intro x
    have h1 : x ∈ s ↔ φ.Realize (Sum.elim (↑) (fun _ : Fin 1 => x)) := by
      have := Set.ext_iff.1 hφ (fun _ => x)
      simpa only [Set.mem_setOf_eq] using this
    rw [h1, Formula.Realize, e R]
    refine realize_semG hψ ρ (evalRingHom x) _ default fun b => ?_
    rcases b with (r | i) | i
    · simp [ρ]
    · simp [ρ]
    · exact i.elim0
  set Q := polysG (evalT ρ) ψ
  set Zs : Finset R := Q.biUnion fun q => q.roots.toFinset
  have hroots : ∀ q ∈ Q, q ≠ 0 → ∀ c, q.eval c = 0 → c ∈ Zs := fun q hq h0 c hc =>
    Finset.mem_biUnion.2 ⟨q, hq, Multiset.mem_toFinset.2 ((mem_roots h0).2 hc)⟩
  have hcell : ∀ x w, InCell Zs x w → x ∉ Zs → (w ∈ s → x ∈ s) := by
    intro x w hw hx h
    rw [hmem] at h ⊢
    exact (semG_congr hψ fun q hq =>
      sign_eq_of_samePos (hroots q hq) hw.1 hx fun z hz => hw.2 z hz).1 h
  refine ⟨(((Zs.image fun z : R => (z : WithBot R)) ∪ {⊥}) ×ˢ
      ((Zs.image fun z : R => (z : WithTop R)) ∪ {⊤})).filter
      (fun q => ∀ x : R, q.1 < (x : WithBot R) → (x : WithTop R) < q.2 → x ∈ s),
    Zs.filter (· ∈ s), ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Set.mem_setOf_eq,
    exists_prop]
  constructor
  · intro hx
    by_cases hxZ : x ∈ Zs
    · exact Or.inr ⟨hxZ, hx⟩
    left
    set lo := Zs.filter (· < x)
    set hi := Zs.filter (x < ·)
    let a : WithBot R := if h : lo.Nonempty then ((lo.max' h : R) : WithBot R) else ⊥
    let b : WithTop R := if h : hi.Nonempty then ((hi.min' h : R) : WithTop R) else ⊤
    have ha : a ∈ (Zs.image fun z : R => (z : WithBot R)) ∪ {⊥} := by
      by_cases h : lo.Nonempty
      · simp only [a, dif_pos h]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.1 (lo.max'_mem h)).1)
      · simp only [a, dif_neg h]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hb : b ∈ (Zs.image fun z : R => (z : WithTop R)) ∪ {⊤} := by
      by_cases h : hi.Nonempty
      · simp only [b, dif_pos h]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.1 (hi.min'_mem h)).1)
      · simp only [b, dif_neg h]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hlo : ∀ y : R, a < (y : WithBot R) → ∀ z ∈ Zs, z < x → z < y := by
      intro y hy z hz hzx
      have hzlo : z ∈ lo := Finset.mem_filter.2 ⟨hz, hzx⟩
      have hne : lo.Nonempty := ⟨z, hzlo⟩
      simp only [a, dif_pos hne, WithBot.coe_lt_coe] at hy
      exact lt_of_le_of_lt (lo.le_max' z hzlo) hy
    have hhi : ∀ y : R, (y : WithTop R) < b → ∀ z ∈ Zs, x < z → y < z := by
      intro y hy z hz hxz
      have hzhi : z ∈ hi := Finset.mem_filter.2 ⟨hz, hxz⟩
      have hne : hi.Nonempty := ⟨z, hzhi⟩
      simp only [b, dif_pos hne, WithTop.coe_lt_coe] at hy
      exact lt_of_lt_of_le hy (hi.min'_le z hzhi)
    have hax : a < (x : WithBot R) := by
      by_cases h : lo.Nonempty
      · simp only [a, dif_pos h, WithBot.coe_lt_coe]
        exact (Finset.mem_filter.1 (lo.max'_mem h)).2
      · simp only [a, dif_neg h]
        exact WithBot.bot_lt_coe x
    have hxb : (x : WithTop R) < b := by
      by_cases h : hi.Nonempty
      · simp only [b, dif_pos h, WithTop.coe_lt_coe]
        exact (Finset.mem_filter.1 (hi.min'_mem h)).2
      · simp only [b, dif_neg h]
        exact WithTop.coe_lt_top x
    refine ⟨(a, b), ⟨Finset.mem_product.2 ⟨ha, hb⟩, fun y hy1 hy2 => ?_⟩, hax, hxb⟩
    have hc : InCell Zs x y := inCell_of_bounds hxZ (hlo y hy1) (hhi y hy2)
    exact hcell y x (hc.symm hxZ) hc.1 hx
  · rintro (⟨q, ⟨-, hq⟩, h1, h2⟩ | ⟨-, hx⟩)
    · exact hq x h1 h2
    · exact hx

end Tarski

namespace OMinimal
namespace DefComplete

open Set FirstOrder FirstOrder.Language RealDefinability
open DefinableSelector.OMinimal.Polytope (orderedRing orderedRingStr fieldDef_orderedRing)

attribute [local instance] orderedRingStr

/-- Every real closed field is definably complete in the language of ordered rings. -/
theorem definablyComplete_rcf (R : Type*) [LinearOrderedField R] [Tarski.IsRCF R] :
    DefinablyComplete R orderedRing :=
  definablyComplete_of_oMinimal (Tarski.isOMinimal_rcf R)

/-- **Theorem 2.1 over every real closed field.** Let `R` be a real closed field and `D` a set
definable with parameters from `A` in the language of ordered rings, whose fibers over `R^p`
are nonempty closed bounded convex subsets of `R^m` with a Hausdorff–Lipschitz
parametrization. Then the selector picks a point of each fiber, each of its coordinates is
`A`-definable, and it is Lipschitz with `C_recR θ m`. -/
theorem theorem_2_1_rcf {R : Type*} [LinearOrderedField R] [Tarski.IsRCF R] {A : Set R} {p m : ℕ}
    (hm : 1 ≤ m) {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1)
    {D : Set (Fin p ⊕ Fin m → R)} (hD : A.Definable orderedRing D)
    (hne : ∀ t, (fiber D t).Nonempty) (hconv : ∀ t, Convex R (fiber D t))
    (hcl : ∀ t, IsClosedR (fiber D t)) (hbd : ∀ t, IsBddR (fiber D t))
    {ρ : (Fin p → R) → (Fin p → R) → R} {Lc : R} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (fiber D x) (fiber D y) (Lc * ρ x y)) :
    ∃ s : (Fin p → R) → Fin m → R,
      (∀ t, s t ∈ fiber D t) ∧
      (∀ k : Fin m, DFn orderedRing A (fun t => s t k)) ∧
      (∀ x y, infDistR (s x) (s y) ≤ C_recR θ m * Lc * ρ x y) :=
  theorem_2_1_oMinimal (fieldDef_orderedRing A) (Tarski.isOMinimal_rcf R) hm hθ0 hθ1 hD hne
    hconv hcl hbd hL hρ hLip

end DefComplete
end OMinimal
end DefinableSelector
