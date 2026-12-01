import DefinableSelector.ElementaryTransfer
import DefinableSelector.UltrapowerDefinable

/-!
# The transfer theorem applies to every ultrapower of `ℝ`

`transfer_theorem_2_1` holds in every ordered field `N` whose operations are defined by the same
formulas `Φ` as in `ℝ` and which is elementarily equivalent to `ℝ` in the language `L`. By Łoś's
theorem, every ultrapower `ℝ^U` (the hyperreals included), with Mathlib's ultraproduct structure,
satisfies both conditions. So the uniform selector formula works there, for every expansion of
the real field.
-/

namespace DefinableSelector
namespace Transfer

open Filter FirstOrder FirstOrder.Language
open DefinableSelector.OMinimal DefinableSelector.OMinimal.Ultrapower

universe u v

variable {L : Language.{u, v}} {Φ : FieldForms L} [L.Structure ℝ] {α : Type} (φ : Ultrafilter α)

/-- **The same formulas define the field operations of every ultrapower.** -/
theorem ultrapower_definesField (hR : DefinesField Φ ℝ) :
    @DefinesField L Φ (UP φ) _ (ultraStr φ) := by
  letI := ultraStr φ (L := L)
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · obtain ⟨r, rfl⟩ := exists_lift v
    rw [realize_lift_iff φ Φ.add r]
    simp only [hR.add]
    exact (Germ.coe_eq (l := (φ : Filter α)) (f := fun a => r a 0 + r a 1) (g := fun a => r a 2)).symm
  · obtain ⟨r, rfl⟩ := exists_lift v
    rw [realize_lift_iff φ Φ.mul r]
    simp only [hR.mul]
    exact (Germ.coe_eq (l := (φ : Filter α)) (f := fun a => r a 0 * r a 1) (g := fun a => r a 2)).symm
  · obtain ⟨r, rfl⟩ := exists_lift v
    rw [realize_lift_iff φ Φ.le r]
    simp only [hR.le]
    exact (Germ.coe_le (l := (φ : Filter α)) (f := fun a => r a 0) (g := fun a => r a 1)).symm

/-- **Every ultrapower of `ℝ` is elementarily equivalent to `ℝ`** (Łoś). -/
theorem ultrapower_elementarilyEquivalent : @ElementarilyEquivalent L ℝ (UP φ) _ (ultraStr φ) := by
  letI := ultraStr φ (L := L)
  refine Set.ext fun ψ => ?_
  simp only [mem_completeTheory]
  have h := Ultraproduct.sentence_realize (M := fun _ => ℝ) (u := φ) ψ
  exact (eventually_const.symm.trans h.symm)

/-- **The transfer theorem in every ultrapower of `ℝ`.** The uniform selector formula of
`transfer_theorem_2_1` defines a Lipschitz selection in `ℝ^U` for every outer parameter satisfying
the hypotheses there. -/
theorem transfer_ultrapower (hR : DefinesField Φ ℝ) {P p m : ℕ} (hm : 1 ≤ m) {θ : ℚ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (cE : PExpr (Fin P)) :
    ∃ Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m), ∀ (α : Type) (φ : Ultrafilter α),
      letI := ultraStr φ (L := L)
      ∀ wv : Fin P → UP φ, HypSem φD cE wv →
        ∃ s : (Fin p → UP φ) → Fin m → UP φ,
          (∀ t y, y ∈ Dfib Sg wv t ↔ y = s t) ∧ (∀ t, s t ∈ Dfib φD wv t) ∧
          ∀ t t', infDistR (s t) (s t') ≤ C_recR θ m * cE.eval wv * infDistR t t' := by
  obtain ⟨Sg, hSg⟩ := transfer_theorem_2_1.{u, v, 0} Φ hR hm hθ0 hθ1 φD cE
  refine ⟨Sg, fun α φ => ?_⟩
  letI := ultraStr φ (L := L)
  exact hSg (UP φ) (ultrapower_definesField φ hR) (ultrapower_elementarilyEquivalent φ)

end Transfer
end DefinableSelector
