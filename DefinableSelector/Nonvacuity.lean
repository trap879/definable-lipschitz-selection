import DefinableSelector.Defs
import DefinableSelector.OMinimalLipschitz

/-!
# DefinableSelector.Nonvacuity

The Layer 2 interfaces can be satisfied, so the Layer 2 theorems are not vacuous.

* `compactSectionCompactness`: in any linearly ordered field with its order topology,
  compact sets satisfy `DefinableSectionCompactness`. Over `ℝ` this makes every
  nonempty compact convex set a `DCC` (`dccOfCompactConvex`), so
  `theorem_2_1_ominimal` applies to every family of compact convex sets in `ℝ^m`.
* `trivialDefinability`: the closure axioms of `OMinimalDefinability` are consistent.

Scope: over a non-Archimedean field, compact convex sets in the order topology are
singletons, so this instance says nothing there. The non-Archimedean o-minimal case
uses an `Adm` meaning "closed, bounded and definable". Its three axioms are standard
o-minimal facts (van den Dries, Ch. 6). Mathlib has no o-minimality, so that instance
remains an assumption, not a construction.
-/

open Set

namespace DefinableSelector.OMinimal

/-- Compact sets in the order topology satisfy the admissible-set interface. -/
noncomputable def compactSectionCompactness (R : Type*) [LinearOrderedField R]
    [TopologicalSpace R] [OrderTopology R] : DefinableSectionCompactness R where
  Adm S := IsCompact S
  exists_coordMin hS hne i := by
    obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne (continuous_apply i).continuousOn
    exact ⟨x, hx, fun y hy => hmin hy⟩
  exists_coordMax hS hne i := by
    obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne (continuous_apply i).continuousOn
    exact ⟨x, hx, fun y hy => hmax hy⟩
  adm_projSection hS i c :=
    (hS.inter_right (isClosed_eq (continuous_apply i) continuous_const)).image
      (continuous_pi fun j => continuous_apply (i.succAbove j))

noncomputable instance realSectionCompactness : DefinableSectionCompactness ℝ :=
  compactSectionCompactness ℝ

/-- Every nonempty compact convex subset of `ℝ^m` (Layer 1) is a Layer 2 `DCC`. -/
noncomputable def dccOfCompactConvex {m : ℕ} (K : CompactConvex m) : DCC ℝ m where
  carrier := K.carrier
  adm := K.isCompact
  nonempty := K.nonempty
  convex := K.convex
  coordMin := DefinableSelector.coordMin K
  coordMax := DefinableSelector.coordMax K
  coordMin_attained := DefinableSelector.exists_mem_coordMin K
  coordMax_attained := DefinableSelector.exists_mem_coordMax K
  coordMin_le := fun i _ hx => DefinableSelector.coordMin_le K i hx
  le_coordMax := fun i _ hx => DefinableSelector.le_coordMax K i hx

/-- The `OMinimalDefinability` closure axioms are consistent: every predicate `True`
satisfies them. This shows consistency only. It says nothing about which functions
are definable. -/
def trivialDefinability (R : Type*) [LinearOrderedField R] [DefinableSectionCompactness R]
    (P : Type*) : OMinimalDefinability R P where
  DefScalar _ := True
  DefFamily _ := True
  defScalar_rat _ := trivial
  defScalar_add _ _ := trivial
  defScalar_sub _ _ := trivial
  defScalar_mul _ _ := trivial
  defScalar_div _ _ := trivial
  defScalar_max _ _ := trivial
  defScalar_ite_eq_zero _ _ _ := trivial
  defScalar_coordMin _ _ := trivial
  defScalar_coordMax _ _ := trivial
  defFamily_projSection _ _ := trivial

/-- Both Layer 2 interfaces are inhabited over `ℝ`. -/
theorem layer2_interfaces_inhabited (P : Type*) :
    Nonempty (DefinableSectionCompactness ℝ) ∧ Nonempty (OMinimalDefinability ℝ P) :=
  ⟨⟨realSectionCompactness⟩, ⟨trivialDefinability ℝ P⟩⟩

/-- Layer 2 Theorem 2.1 applied to an arbitrary family of compact convex subsets of
`ℝ^m`. Its hypotheses are satisfiable, unlike those of the pre-audit interface. -/
theorem theorem_2_1_ominimal_real {P : Type*} {m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : ℝ) < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    (F : P → CompactConvex m) {ρ : P → P → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (F x).carrier (F y).carrier (L * ρ x y)) :
    (∀ x, selectorR θ (dccOfCompactConvex (F x)) ∈ (F x).carrier) ∧
    (∀ x y, infDistR (selectorR θ (dccOfCompactConvex (F x)))
        (selectorR θ (dccOfCompactConvex (F y))) ≤ C_recR θ m * L * ρ x y) := by
  letI := trivialDefinability ℝ P
  obtain ⟨hmem, -, hlip⟩ :=
    theorem_2_1_ominimal (P := P) hm hθ0 hθ1 (F := fun p => dccOfCompactConvex (F p))
      trivial hL hρ hLip
  exact ⟨hmem, hlip⟩

end DefinableSelector.OMinimal
