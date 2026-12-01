import DefinableSelector.QselDefinable
import DefinableSelector.ElementaryTransfer
import DefinableSelector.Tarski.RCF

/-!
# The Steiner-free selector over every real closed field

`QselDefinable` shows that `Qsel m Q m (4m³)` uses no parameters: along a family definable over
`∅` it is definable over `∅`. This module transfers it, with its polynomial constant, along
elementary equivalence, as `ElementaryTransfer` does for the `r02` selector.

* `eucHausdorff_of_hausdorffLeR`, `infDistR_le_eucNorm`: the `ℓ^∞` distances of the transfer
  sentence against the Euclidean ones of `DesignSelector` (a factor `√m ≤ m`).
* `exists_qsel_formula`: over `ℝ`, for a formula `φD(w, t, x)` and a Lipschitz constant `cE(w)`,
  one formula `Sg(w, t, y)` — the graph of `Qsel` applied to the joint family over `(w, t)` —
  satisfies the transfer sentence with the rational constant `10¹⁹ m²²`.
* `transfer_qsel`: in every ordered field elementarily equivalent to the structure on `ℝ`, with
  the field operations defined by the same formulas, `Sg(w, ·, ·)` is the graph of a selection of
  `t ↦ D_{w,t}` that is Lipschitz with constant `10¹⁹ m²² · cE(w)`, whenever the fibres are
  nonempty, convex, closed and bounded and move Hausdorff–Lipschitz with constant `cE(w)`.
* `definesField_orderedRing`, `qsel_rcf`: by Tarski's theorem this holds in every real closed
  field, in the language of ordered rings: **a selector with a polynomial constant for all
  semialgebraic Hausdorff–Lipschitz families over all real closed fields**.
-/

set_option linter.unusedSectionVars false

namespace DefinableSelector
namespace QselTransfer

open FirstOrder FirstOrder.Language FirstOrder.Ring Set
open DefinableSelector.OMinimal DefinableSelector.RealDefinability DefinableSelector.Transfer
  DefinableSelector.QselDefinable DefinableSelector.DesignSelector
  DefinableSelector.EuclideanGeometry DefinableSelector.FrameAlignedDefinable
  DefinableSelector.WidthDefinable

universe u v w

/-! ### `ℓ^∞` against Euclidean distances -/

/-- Coordinatewise bounds give a Euclidean bound. -/
lemma eucNorm_le_of_abs_le {m : ℕ} {x : Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |x i| ≤ δ) : eucNorm x ≤ Real.sqrt m * δ := by
  unfold eucNorm eucNormSq
  have h1 : ∑ i : Fin m, x i ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
    calc ∑ i : Fin m, x i ^ 2 ≤ ∑ _i : Fin m, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
      _ = (m : ℝ) * δ ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin m, x i ^ 2) ≤ Real.sqrt ((m : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt m * δ := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hδ]

/-- An `ℓ^∞` Hausdorff bound `δ` gives a Euclidean Hausdorff bound `√m δ`. -/
lemma eucHausdorff_of_hausdorffLeR {m : ℕ} {K K' : CompactConvex m} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : HausdorffLeR K.carrier K'.carrier δ) : EucHausdorffLe K K' (Real.sqrt m * δ) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact ⟨y, hy, eucNorm_le_of_abs_le hδ fun i => (infDistR_le_iff hδ).mp hxy i⟩
  · obtain ⟨x, hx, hyx⟩ := h.2 y hy
    refine ⟨x, hx, eucNorm_le_of_abs_le hδ fun i => ?_⟩
    rw [Pi.sub_apply, abs_sub_comm]
    exact (infDistR_le_iff hδ).mp hyx i

/-- The `ℓ^∞` distance is at most the Euclidean one. -/
lemma infDistR_le_eucNorm {m : ℕ} (x y : Fin m → ℝ) : infDistR x y ≤ eucNorm (x - y) :=
  (infDistR_le_iff (eucNorm_nonneg _)).mpr fun i => abs_apply_le_eucNorm (x - y) i

/-! ### Over the reals -/

section Real

variable {L : Language.{u, v}} {Φ : FieldForms L} [L.Structure ℝ]
variable {P p m : ℕ} (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (cE : PExpr (Fin P))

open Classical in
/-- The joint family over `(w, t)` as compact convex bodies: the fibre when the hypotheses hold,
`{0}` otherwise. -/
noncomputable def famCC (u : Fin (P + p) → ℝ) : CompactConvex m :=
  if h : HypSem φD cE (wOf u) then fibCC h (tOf u) else zeroCC m

lemma mem_famCC_iff (u : Fin (P + p) → ℝ) (x : Fin m → ℝ) :
    x ∈ (famCC φD cE u).carrier ↔
      (HypSem φD cE (wOf u) ∧ x ∈ Dfib φD (wOf u) (tOf u)) ∨ (¬ HypSem φD cE (wOf u) ∧ x = 0) := by
  classical
  show x ∈ (if h : HypSem φD cE (wOf u) then fibCC h (tOf u) else zeroCC m).carrier ↔ _
  by_cases h : HypSem φD cE (wOf u)
  · simp only [h, dite_true, true_and, not_true_eq_false, false_and, or_false]; rfl
  · simp only [h, dite_false, false_and, not_false_eq_true, true_and, false_or]; rfl

variable (hR : DefinesField Φ ℝ)
include hR

/-- The joint family is definable without parameters. -/
lemma dfamC_famCC : DFamC L ∅ (famCC φD cE) :=
  (dfam_famF hR φD cE).congr fun v => by rw [mem_famF_iff, mem_famCC_iff]

/-- **The uniform formula of the Steiner-free selector and its transfer sentence over `ℝ`.** -/
theorem exists_qsel_formula (hm : 1 ≤ m) :
    ∃ Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m),
      ℝ ⊨ transferSentence Φ φD cE (10 ^ 19 * (m : ℚ) ^ 22) Sg := by
  have hF := fieldDef_of_definesField hR
  have hFam := dfamC_famCC φD cE hR
  obtain ⟨Q⟩ := exists_refDesigns hm
  obtain ⟨C, -, hCm, -, hmem, hlip⟩ := steinerFree_selector m hm Q
  set s : (Fin (P + p) → ℝ) → Fin m → ℝ :=
    fun u => Qsel m Q m (4 * (m : ℝ) ^ 3) (famCC φD cE u) with hs
  have hq : ∀ i, DFn L ∅ (fun u => s u i) := fun i =>
    qsel_definable hF m Q m (dconst_of_eq hF _ (aspect_rat m)) hFam i
  have hgraph : DPred L ∅ (fun v : Fin (P + p) ⊕ Fin m → ℝ => s (v ∘ Sum.inl) = v ∘ Sum.inr) :=
    (DPred.forall_fin fun i => dpred_eq_fn ((hq i).comp_vars Sum.inl) (dfn_var (Sum.inr i))).congr
      fun v => ⟨fun h => funext h, fun h i => congrFun h i⟩
  obtain ⟨ψ, hψ⟩ := empty_definable_iff.mp hgraph
  let Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m) :=
    ψ.relabel (Sum.elim (fun i => Sum.inl (finSumFinEquiv.symm i)) Sum.inr)
  have hSg : ∀ (w : Fin P → ℝ) t y, y ∈ Dfib Sg w t ↔ y = s (uOf w t) := by
    intro w t y
    show (ψ.relabel _).Realize _ ↔ _
    rw [Formula.realize_relabel]
    have hv : (Sum.elim (Sum.elim w t) y ∘
        Sum.elim (fun i => Sum.inl (finSumFinEquiv.symm i)) Sum.inr) = Sum.elim (uOf w t) y := by
      funext i; rcases i with i | i <;> rfl
    rw [hv]
    have := Set.ext_iff.mp hψ (Sum.elim (uOf w t) y)
    simp only [mem_setOf_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] at this
    rw [← this, eq_comm]
  have hCq : (0 : ℚ) ≤ 10 ^ 19 * (m : ℚ) ^ 22 := by positivity
  refine ⟨Sg, (realize_transferSentence Φ φD cE _ Sg hR hCq).mpr fun w hH =>
    ⟨fun t => ?_, fun t y hy => ?_, fun t t' y y' hy hy' => ?_⟩⟩
  · exact ⟨s (uOf w t), (hSg w t _).mpr rfl, fun y hy => (hSg w t y).mp hy⟩
  · rw [hSg] at hy
    have h1 := hmem (famCC φD cE (uOf w t))
    rw [mem_famCC_iff, wOf_uOf, tOf_uOf] at h1
    rw [hy]
    exact h1.elim (·.2) (fun h => absurd hH h.1)
  · rw [hSg] at hy hy'
    rw [hy, hy']
    have hcar : ∀ t, (famCC φD cE (uOf w t)).carrier = Dfib φD w t := fun t => Set.ext fun x => by
      rw [mem_famCC_iff, wOf_uOf, tOf_uOf]
      exact ⟨fun h => h.elim (·.2) (fun h' => absurd hH h'.1), fun h => Or.inl ⟨hH, h⟩⟩
    have hδ : 0 ≤ cE.eval w * infDistR t t' := mul_nonneg hH.c_nonneg (infDistR_nonneg _ _)
    have hHd := hH.lip t t'
    rw [← hcar t, ← hcar t'] at hHd
    have h2 := hlip _ _ _ (mul_nonneg (Real.sqrt_nonneg _) hδ)
      (eucHausdorff_of_hausdorffLeR hδ hHd)
    calc infDistR (s (uOf w t)) (s (uOf w t'))
        ≤ eucNorm (s (uOf w t) - s (uOf w t')) := infDistR_le_eucNorm _ _
      _ ≤ C * (Real.sqrt m * (cE.eval w * infDistR t t')) := h2
      _ ≤ (10 ^ 19 * (m : ℝ) ^ 21) * ((m : ℝ) * (cE.eval w * infDistR t t')) :=
          mul_le_mul hCm (mul_le_mul_of_nonneg_right (sqrt_m_le hm) hδ)
            (mul_nonneg (Real.sqrt_nonneg _) hδ) (by positivity)
      _ = ((10 ^ 19 * (m : ℚ) ^ 22 : ℚ) : ℝ) * cE.eval w * infDistR t t' := by push_cast; ring

end Real

/-! ### The transfer -/

/-- **The Steiner-free selector in every model of the theory of an expansion of the real field.**
There is one formula `Sg` such that in every ordered field `N` with its operations defined by `Φ`
and elementarily equivalent to the given structure on `ℝ`, for every outer parameter `w`
satisfying the hypotheses, `Sg(w, ·, ·)` is the graph of a selection of `t ↦ D_{w,t}` that is
Lipschitz with constant `10¹⁹ m²² · cE(w)`. -/
theorem transfer_qsel {L : Language.{u, v}} (Φ : FieldForms L) [L.Structure ℝ]
    (hR : DefinesField Φ ℝ) {P p m : ℕ} (hm : 1 ≤ m) (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m))
    (cE : PExpr (Fin P)) :
    ∃ Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m),
      ∀ (N : Type w) [LinearOrderedField N] [L.Structure N], DefinesField Φ N → (ℝ ≅[L] N) →
        ∀ wv : Fin P → N, HypSem φD cE wv →
          ∃ s : (Fin p → N) → Fin m → N,
            (∀ t y, y ∈ Dfib Sg wv t ↔ y = s t) ∧ (∀ t, s t ∈ Dfib φD wv t) ∧
            ∀ t t', infDistR (s t) (s t') ≤
              10 ^ 19 * (m : N) ^ 22 * cE.eval wv * infDistR t t' := by
  obtain ⟨Sg, hSg⟩ := exists_qsel_formula φD cE hR hm
  have hCq : (0 : ℚ) ≤ 10 ^ 19 * (m : ℚ) ^ 22 := by positivity
  refine ⟨Sg, fun N _ _ hN heq wv hH => ?_⟩
  have hNs : N ⊨ transferSentence Φ φD cE (10 ^ 19 * (m : ℚ) ^ 22) Sg := by
    have h1 : transferSentence Φ φD cE (10 ^ 19 * (m : ℚ) ^ 22) Sg ∈ L.completeTheory ℝ :=
      mem_completeTheory.mpr hSg
    rw [heq] at h1
    exact mem_completeTheory.mp h1
  have hC := (realize_transferSentence Φ φD cE _ Sg hN hCq).mp hNs wv hH
  choose s hs using fun t => (hC.func t).exists
  refine ⟨s, fun t y => ⟨fun hy => (hC.func t).unique hy (hs t), fun hy => hy ▸ hs t⟩,
    fun t => hC.sel t (hs t), fun t t' => ?_⟩
  have := hC.lip t t' (s t) (s t') (hs t) (hs t')
  push_cast at this
  exact this

/-! ### Real closed fields -/

open DefinableSelector.OMinimal.Polytope (orderedRing orderedRingStr)

attribute [local instance] orderedRingStr

/-- The formulas `x₀ + x₁ = x₂`, `x₀ x₁ = x₂` and `x₀ ≤ x₁` of the language of ordered rings. -/
noncomputable def orderedRingForms : FieldForms orderedRing where
  add := LHom.sumInl.onFormula
    (((Term.var 0 : Language.ring.Term (Fin 3)) + Term.var 1).equal (Term.var 2))
  mul := LHom.sumInl.onFormula
    (((Term.var 0 : Language.ring.Term (Fin 3)) * Term.var 1).equal (Term.var 2))
  le := LHom.sumInr.onFormula
    ((IsOrdered.leSymb : Language.order.Relations 2).formula₂ (Term.var 0) (Term.var 1))

/-- In every ordered field the standard formulas define `+`, `·` and `≤`. -/
theorem definesField_orderedRing (R : Type*) [LinearOrderedField R] :
    DefinesField orderedRingForms R := by
  letI : CompatibleRing R := compatibleRingOfRing R
  letI : Language.order.Structure R := orderStructure R
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · show (LHom.sumInl.onFormula _).Realize v ↔ _
    rw [LHom.realize_onFormula]
    simp
  · show (LHom.sumInl.onFormula _).Realize v ↔ _
    rw [LHom.realize_onFormula]
    simp
  · show (LHom.sumInr.onFormula _).Realize v ↔ _
    rw [LHom.realize_onFormula]
    simp only [Formula.realize_rel₂, Term.realize_var]
    rfl

/-- **A selector with a polynomial constant for semialgebraic families over every real closed
field.** For a formula `φD(w, t, x)` of the language of ordered rings and a polynomial Lipschitz
constant `cE(w)`, one formula `Sg(w, t, y)` works in every real closed field `R`: for every `w`
whose fibres `D_{w,t}` are nonempty, convex, closed and bounded and move Hausdorff–Lipschitz with
constant `cE(w)`, `Sg(w, ·, ·)` is the graph of a selection `t ↦ s(t) ∈ D_{w,t}` that is Lipschitz
with constant `10¹⁹ m²² · cE(w)`. -/
theorem qsel_rcf {P p m : ℕ} (hm : 1 ≤ m) (φD : orderedRing.Formula ((Fin P ⊕ Fin p) ⊕ Fin m))
    (cE : PExpr (Fin P)) :
    ∃ Sg : orderedRing.Formula ((Fin P ⊕ Fin p) ⊕ Fin m),
      ∀ (R : Type w) [LinearOrderedField R] [Tarski.IsRCF R],
        ∀ wv : Fin P → R, HypSem φD cE wv →
          ∃ s : (Fin p → R) → Fin m → R,
            (∀ t y, y ∈ Dfib Sg wv t ↔ y = s t) ∧ (∀ t, s t ∈ Dfib φD wv t) ∧
            ∀ t t', infDistR (s t) (s t') ≤
              10 ^ 19 * (m : R) ^ 22 * cE.eval wv * infDistR t t' := by
  obtain ⟨Sg, hSg⟩ := transfer_qsel orderedRingForms (definesField_orderedRing ℝ) hm φD cE
  exact ⟨Sg, fun R _ _ wv hH => hSg R (definesField_orderedRing R)
    (Tarski.rcf_elementarilyEquivalent_real R).symm wv hH⟩

end QselTransfer
end DefinableSelector
