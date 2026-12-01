import DefinableSelector.TransferFormulas

/-!
# Theorem 2.1 in every model of the theory of an expansion of the real field

Let `L` be a language and fix an `L`-structure on `ℝ` in which formulas `Φ` define `+`, `·` and
`≤`. This covers every first-order expansion of the real field, o-minimal or not. For a formula
`φD(w, t, x)` and a polynomial Lipschitz constant `cE(w)`, `transfer_theorem_2_1` produces **one
formula `Sg(w, t, y)`** such that in **every** ordered field `N` elementarily equivalent to that
structure, with its operations defined by the same `Φ`, the following holds. For every outer
parameter `w ∈ N^P` for which the fibres `D_{w,t}` are nonempty, convex, closed and bounded and
move Hausdorff–Lipschitz with constant `cE(w)`, `Sg(w, ·, ·)` is the graph of a selection
`t ↦ s(t) ∈ D_{w,t}` that is Lipschitz with the `r02` constant `C_recR θ m · cE(w)`.

By Tarski's theorem every real closed field is elementarily equivalent to `ℝ` in the language of
ordered rings, so this covers all semialgebraic families over all real closed fields. Tarski's
theorem is not in Mathlib; it enters only as the hypothesis `ℝ ≅[L] N`. The ultrapowers of `ℝ`
satisfy that hypothesis by Łoś's theorem (`ultrapower_elementarilyEquivalent`).

The proof applies the real Theorem 2.1 to the family indexed by `(w, t)` together, so the
selector is `∅`-definable in `(w, t)` jointly. Its graph formula is `Sg`. The statement that
`Sg` is a Lipschitz selection whenever the hypotheses hold is a single sentence
(`transferSentence`). It is true in `ℝ`, so it is true in every elementarily equivalent `N`.
-/

set_option linter.unusedSectionVars false

namespace DefinableSelector
namespace Transfer

open FirstOrder FirstOrder.Language Set
open DefinableSelector.OMinimal DefinableSelector.RealDefinability

universe u v w

variable {L : Language.{u, v}} (Φ : FieldForms L)

/-- The `r02` constant is the image of a rational. -/
theorem C_recR_cast {R : Type*} [LinearOrderedField R] (θ : ℚ) :
    ∀ m : ℕ, (C_recR θ m : R) = ((C_recR θ m : ℚ) : R)
  | 0 => by simp [C_recR]
  | 1 => by simp [C_recR]
  | m + 2 => by
    simp only [C_recR, Rat.cast_id]
    rw [C_recR_cast θ (m + 1)]
    push_cast; ring

/-! ### Over the reals -/

section Real

variable [L.Structure ℝ] {Φ} (hR : DefinesField Φ ℝ)
include hR

lemma fieldDef_of_definesField : FieldDef L (∅ : Set ℝ) :=
  ⟨empty_definable_iff.mpr ⟨Φ.add, Set.ext fun v => (hR.add v).symm⟩,
    empty_definable_iff.mpr ⟨Φ.mul, Set.ext fun v => (hR.mul v).symm⟩,
    empty_definable_iff.mpr ⟨Φ.le, Set.ext fun v => (hR.le v).symm⟩⟩

omit hR in
/-- Box-closed, bounded, convex, nonempty fibres over `ℝ` are compact convex bodies. -/
noncomputable def fibCC {P p m : ℕ} {φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)} {cE : PExpr (Fin P)}
    {w : Fin P → ℝ} (h : HypSem φD cE w) (t : Fin p → ℝ) : CompactConvex m where
  carrier := Dfib φD w t
  nonempty := h.nonempty t
  convex := h.convex t
  isCompact := by
    have hcl : IsClosed (Dfib φD w t) := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro y hy
      obtain ⟨ε, hε, hbox⟩ := h.closed t y hy
      refine ⟨ε, hε, fun x hx hxD => ?_⟩
      obtain ⟨k, hk⟩ := hbox x hxD
      have h1 := (dist_le_pi_dist x y k).trans_lt (Metric.mem_ball.mp hx)
      rw [Real.dist_eq] at h1
      exact hk ⟨by linarith [(abs_sub_lt_iff.mp h1).2], by linarith [(abs_sub_lt_iff.mp h1).1]⟩
    obtain ⟨R, hR⟩ := h.bounded t
    exact (isCompact_univ_pi fun _ => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset hcl
      fun x hx k _ => abs_le.mp (hR x hx k)

omit hR in
/-- The body `{0}`. -/
noncomputable def zeroCC (m : ℕ) : CompactConvex m where
  carrier := {0}
  nonempty := ⟨0, rfl⟩
  isCompact := isCompact_singleton
  convex := convex_singleton 0

omit hR in
/-- Any two members of the compact class are at finite Hausdorff distance. -/
lemma exists_hausdorff_bound {m : ℕ} (K K' : DCC ℝ m) :
    ∃ δ : ℝ, 0 ≤ δ ∧ HausdorffLeR K.carrier K'.carrier δ := by
  set δ := ∑ i, (|K.coordMin i| + |K.coordMax i| + (|K'.coordMin i| + |K'.coordMax i|)) with hδ
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun i _ => by positivity
  have hb : ∀ (A : DCC ℝ m) x, x ∈ A.carrier → ∀ i, |x i| ≤ |A.coordMin i| + |A.coordMax i| :=
    fun A x hx i => (abs_le_max_abs_abs (A.coordMin_le i hx) (A.le_coordMax i hx)).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  have hpair : ∀ x ∈ K.carrier, ∀ y ∈ K'.carrier, infDistR x y ≤ δ ∧ infDistR y x ≤ δ :=
    fun x hx y hy => by
      have hi : ∀ i, |x i - y i| ≤ δ := fun i => by
        have h1 := abs_sub (x i) (y i)
        have h2 := Finset.single_le_sum (f := fun i =>
          |K.coordMin i| + |K.coordMax i| + (|K'.coordMin i| + |K'.coordMax i|))
          (fun j _ => by positivity) (Finset.mem_univ i)
        simp only at h2
        linarith [hb K x hx i, hb K' y hy i]
      exact ⟨(infDistR_le_iff hδ0).mpr hi,
        (infDistR_le_iff hδ0).mpr fun i => by rw [abs_sub_comm]; exact hi i⟩
  obtain ⟨x0, hx0⟩ := K.nonempty
  obtain ⟨y0, hy0⟩ := K'.nonempty
  exact ⟨δ, hδ0, fun x hx => ⟨y0, hy0, (hpair x hx y0 hy0).1⟩,
    fun y hy => ⟨x0, hx0, (hpair x0 hx0 y hy).2⟩⟩

variable {P p m : ℕ} (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (cE : PExpr (Fin P))

/-- Outer and family parameters of a joint parameter. -/
def wOf (u : Fin (P + p) → ℝ) : Fin P → ℝ := fun i => u (Fin.castAdd p i)
def tOf (u : Fin (P + p) → ℝ) : Fin p → ℝ := fun j => u (Fin.natAdd P j)
/-- The joint parameter of `(w, t)`. -/
def uOf {N : Type*} (w : Fin P → N) (t : Fin p → N) : Fin (P + p) → N :=
  fun i => Sum.elim w t (finSumFinEquiv.symm i)

omit hR in
@[simp] lemma wOf_uOf (w : Fin P → ℝ) (t : Fin p → ℝ) : wOf (uOf w t) = w :=
  funext fun i => by simp [wOf, uOf]

omit hR in
@[simp] lemma tOf_uOf (w : Fin P → ℝ) (t : Fin p → ℝ) : tOf (uOf w t) = t :=
  funext fun j => by simp [tOf, uOf]

open Classical in
/-- The family over joint parameters: the fibre when the hypotheses hold, `{0}` otherwise. -/
noncomputable def famF (u : Fin (P + p) → ℝ) : DCC ℝ m :=
  dccOfCompactConvex (if h : HypSem φD cE (wOf u) then fibCC h (tOf u) else zeroCC m)

omit hR in
lemma mem_famF_iff (u : Fin (P + p) → ℝ) (x : Fin m → ℝ) :
    x ∈ (famF φD cE u).carrier ↔
      (HypSem φD cE (wOf u) ∧ x ∈ Dfib φD (wOf u) (tOf u)) ∨ (¬ HypSem φD cE (wOf u) ∧ x = 0) := by
  classical
  show x ∈ (if h : HypSem φD cE (wOf u) then fibCC h (tOf u) else zeroCC m).carrier ↔ _
  by_cases h : HypSem φD cE (wOf u)
  · simp only [h, dite_true, true_and, not_true_eq_false, false_and, or_false]; rfl
  · simp only [h, dite_false, false_and, not_false_eq_true, true_and, false_or]; rfl

/-- The total set of the family, as a formula. -/
noncomputable def famFormula : L.Formula (Fin (P + p) ⊕ Fin m) :=
  ((hypF Φ φD cE).relabel (fun i => Sum.inl (Fin.castAdd p i)) ⊓
      at3 φD (fun i => Sum.inl (Fin.castAdd p i)) (fun j => Sum.inl (Fin.natAdd P j)) Sum.inr) ⊔
    (((hypF Φ φD cE).relabel (fun i => Sum.inl (Fin.castAdd p i))).not ⊓
      fall fun k => eqF Φ (.var (Sum.inr k)) .zero)

lemma dfam_famF : DFam L ∅ (famF φD cE) := by
  refine empty_definable_iff.mpr ⟨famFormula (Φ := Φ) φD cE, Set.ext fun v => ?_⟩
  simp only [mem_setOf_eq, famFormula, Formula.realize_sup, Formula.realize_inf,
    Formula.realize_not, Formula.realize_relabel, realize_at3, realize_fall, realize_eqF hR,
    PExpr.eval]
  rw [realize_hypF hR, mem_famF_iff]
  have hw : (v ∘ fun i => Sum.inl (Fin.castAdd p i)) = wOf (v ∘ Sum.inl) := rfl
  have ht : (v ∘ fun j => Sum.inl (Fin.natAdd P j)) = tOf (v ∘ Sum.inl) := rfl
  rw [hw, ht]
  have h0 : (∀ k, v (Sum.inr k) = 0) ↔ v ∘ Sum.inr = 0 :=
    ⟨fun h => funext h, fun h k => congrFun h k⟩
  simp only [h0]
  rfl

open Classical in
/-- The Hausdorff bound used for the joint family. -/
noncomputable def rhoF (u u' : Fin (P + p) → ℝ) : ℝ :=
  if wOf u = wOf u' ∧ HypSem φD cE (wOf u) then cE.eval (wOf u) * infDistR (tOf u) (tOf u')
  else Classical.choose (exists_hausdorff_bound (famF φD cE u) (famF φD cE u'))

omit hR in
lemma rhoF_spec (u u' : Fin (P + p) → ℝ) :
    0 ≤ rhoF φD cE u u' ∧
      HausdorffLeR (famF φD cE u).carrier (famF φD cE u').carrier (1 * rhoF φD cE u u') := by
  classical
  rw [one_mul]
  unfold rhoF
  split_ifs with h
  · obtain ⟨hw, hH⟩ := h
    have hH' : HypSem φD cE (wOf u') := hw ▸ hH
    refine ⟨mul_nonneg hH.c_nonneg (infDistR_nonneg _ _), ?_⟩
    have e1 : (famF φD cE u).carrier = Dfib φD (wOf u) (tOf u) := Set.ext fun x => by
      rw [mem_famF_iff]; exact ⟨fun h => h.elim (·.2) (fun h' => absurd hH h'.1), fun h => Or.inl ⟨hH, h⟩⟩
    have e2 : (famF φD cE u').carrier = Dfib φD (wOf u) (tOf u') := Set.ext fun x => by
      rw [mem_famF_iff, ← hw]
      exact ⟨fun h => h.elim (·.2) (fun h' => absurd hH h'.1), fun h => Or.inl ⟨hH, h⟩⟩
    rw [e1, e2]
    exact hH.lip _ _
  · exact Classical.choose_spec (exists_hausdorff_bound (famF φD cE u) (famF φD cE u'))

/-- **The uniform selector formula and the transfer sentence over `ℝ`.** -/
theorem exists_selector_formula (hm : 1 ≤ m) {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m),
      ℝ ⊨ transferSentence Φ φD cE (C_recR θ m) Sg := by
  have hF := fieldDef_of_definesField hR
  have hFam := dfam_famF hR φD cE
  have hθ0' : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ0
  have hθ1' : (θ : ℝ) < 1 := by exact_mod_cast hθ1
  obtain ⟨hmem, -, hlip⟩ := theorem_2_1_real_definable hF hm hθ0' hθ1' hFam zero_le_one
    (fun u u' => (rhoF_spec φD cE u u').1) (fun u u' => (rhoF_spec φD cE u u').2)
  obtain ⟨ψ, hψ⟩ := empty_definable_iff.mp (selector_graph_definable hF θ hFam)
  set s : (Fin (P + p) → ℝ) → Fin m → ℝ := fun u => selectorR θ (famF φD cE u) with hs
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
  have hCq : (0 : ℚ) ≤ C_recR θ m := by
    letI := emptySectionCompactness ℚ
    exact le_trans zero_le_one (C_recR_ge_one (by exact_mod_cast hθ0) (by exact_mod_cast hθ1) hm)
  refine ⟨Sg, (realize_transferSentence Φ φD cE _ Sg hR hCq).mpr fun w hH => ⟨fun t => ?_, fun t y hy => ?_,
    fun t t' y y' hy hy' => ?_⟩⟩
  · exact ⟨s (uOf w t), (hSg w t _).mpr rfl, fun y hy => (hSg w t y).mp hy⟩
  · rw [hSg] at hy
    have h1 := hmem (uOf w t)
    rw [mem_famF_iff, wOf_uOf, tOf_uOf] at h1
    rw [hy]
    exact h1.elim (·.2) (fun h => absurd hH h.1)
  · rw [hSg] at hy hy'
    rw [hy, hy']
    have h1 := hlip (uOf w t) (uOf w t')
    have hr : rhoF φD cE (uOf w t) (uOf w t') = cE.eval w * infDistR t t' := by
      classical
      unfold rhoF
      rw [if_pos ⟨by simp, by simpa using hH⟩]
      simp
    rw [hr, mul_one, C_recR_cast θ m, ← mul_assoc] at h1
    exact h1

end Real

/-! ### The transfer -/

/-- **Theorem 2.1 in every model of the theory of an expansion of the real field.** There is one
formula `Sg` such that in every ordered field `N` with its operations defined by `Φ` and
elementarily equivalent to the given structure on `ℝ`, for every outer parameter `w` satisfying
the hypotheses, `Sg(w, ·, ·)` is the graph of a selection of `t ↦ D_{w,t}` that is Lipschitz with
constant `C_recR θ m · cE(w)`. -/
theorem transfer_theorem_2_1 [L.Structure ℝ] (hR : DefinesField Φ ℝ) {P p m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m))
    (cE : PExpr (Fin P)) :
    ∃ Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m),
      ∀ (N : Type w) [LinearOrderedField N] [L.Structure N], DefinesField Φ N → (ℝ ≅[L] N) →
        ∀ wv : Fin P → N, HypSem φD cE wv →
          ∃ s : (Fin p → N) → Fin m → N,
            (∀ t y, y ∈ Dfib Sg wv t ↔ y = s t) ∧ (∀ t, s t ∈ Dfib φD wv t) ∧
            ∀ t t', infDistR (s t) (s t') ≤ C_recR θ m * cE.eval wv * infDistR t t' := by
  obtain ⟨Sg, hSg⟩ := exists_selector_formula hR φD cE hm hθ0 hθ1
  have hCq : (0 : ℚ) ≤ C_recR θ m := by
    letI := emptySectionCompactness ℚ
    exact le_trans zero_le_one (C_recR_ge_one (by exact_mod_cast hθ0) (by exact_mod_cast hθ1) hm)
  refine ⟨Sg, fun N _ _ hN heq wv hH => ?_⟩
  have hNs : N ⊨ transferSentence Φ φD cE (C_recR θ m) Sg := by
    have h1 : transferSentence Φ φD cE (C_recR θ m) Sg ∈ L.completeTheory ℝ :=
      mem_completeTheory.mpr hSg
    rw [heq] at h1
    exact mem_completeTheory.mp h1
  have hC := (realize_transferSentence Φ φD cE _ Sg hN hCq).mp hNs wv hH
  choose s hs using fun t => (hC.func t).exists
  refine ⟨s, fun t y => ⟨fun hy => (hC.func t).unique hy (hs t), fun hy => hy ▸ hs t⟩,
    fun t => hC.sel t (hs t), fun t t' => ?_⟩
  have := hC.lip t t' (s t) (s t') (hs t) (hs t')
  rwa [← C_recR_cast θ m] at this

end Transfer
end DefinableSelector
