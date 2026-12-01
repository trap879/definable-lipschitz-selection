import DefinableSelector.RealDefinability
import DefinableSelector.PolytopeSections
import Mathlib.ModelTheory.Order

/-!
# Theorem 2.1 for definable polytope families over every ordered field

`RealDefinability` builds the first-order definability calculus over any linearly ordered field
`R` whose field operations and order are definable, and `PolytopeSections` gives the admissible
class of polytopes over `R`. This module joins them.

* `orderedRing`, `orderedRingStr`: the language of ordered rings and its standard structure on any
  linearly ordered field; `fieldDef_orderedRing`: the field operations and the order are
  `∅`-definable in it, hence `A`-definable for every parameter set `A`.
* `theorem_2_1_polytope_families`: over every linearly ordered field `R`, Archimedean or not, for
  every `A`-definable family of polytopes with a Hausdorff–Lipschitz parametrization, the `r02`
  selector selects a point of each polytope, is `A`-definable, and is Lipschitz with `C_recR θ m`.
* `mem_convexHull_range_iff`: membership in the hull of finitely many points is a first-order
  condition on the barycentric weights.
* `translateDCC`, `dfam_translate`, `translate_hausdorff`: the translates `P + t` of a fixed
  polytope `P = conv{e₀, …, e_{N-1}}` form a family definable over the vertex coordinates, and it
  is `1`-Lipschitz for the `ℓ^∞` Hausdorff distance.
* `translate_selector`: all three parts of Theorem 2.1 for that family, over every ordered field;
  `hyperreal_translate_selector`: the instance over the hyperreals for the infinitesimal segment
  `conv{0, ε}`, definable over `{0, ε}` in the language of ordered rings.
-/

namespace DefinableSelector
namespace OMinimal
namespace Polytope

open FirstOrder FirstOrder.Language FirstOrder.Ring Set
open DefinableSelector.RealDefinability

universe u v

/-! ### The language of ordered rings over any ordered field -/

/-- The language of ordered rings: ring symbols together with `≤`. -/
abbrev orderedRing : Language := Language.ring.sum Language.order

variable (R : Type*) [LinearOrderedField R]

/-- The ring structure on `R` in the language of rings. -/
noncomputable abbrev ringStrR : Language.ring.Structure R := (compatibleRingOfRing R).toStructure

/-- The standard structure on `R` in the language of ordered rings. -/
noncomputable abbrev orderedRingStr : orderedRing.Structure R :=
  @Language.sumStructure _ _ R (ringStrR R) (orderStructure R)

variable {R}

/-- **The field operations and order of every ordered field are definable without parameters**
in the language of ordered rings, and so over every parameter set `A`. -/
theorem fieldDef_orderedRing (A : Set R) : @FieldDef R _ orderedRing (orderedRingStr R) A := by
  letI : CompatibleRing R := compatibleRingOfRing R
  letI : Language.order.Structure R := orderStructure R
  have hadd : (∅ : Set R).Definable Language.ring {v : Fin 3 → R | v 0 + v 1 = v 2} :=
    empty_definable_iff.mpr ⟨((Term.var 0 : Language.ring.Term (Fin 3)) + Term.var 1).equal
      (Term.var 2), by ext v; simp⟩
  have hmul : (∅ : Set R).Definable Language.ring {v : Fin 3 → R | v 0 * v 1 = v 2} :=
    empty_definable_iff.mpr ⟨((Term.var 0 : Language.ring.Term (Fin 3)) * Term.var 1).equal
      (Term.var 2), by ext v; simp⟩
  have hle : (∅ : Set R).Definable Language.order {v : Fin 2 → R | v 0 ≤ v 1} := by
    refine empty_definable_iff.mpr ⟨(IsOrdered.leSymb : Language.order.Relations 2).formula₂
      (Term.var 0) (Term.var 1), ?_⟩
    ext v
    simp only [mem_setOf_eq, Formula.realize_rel₂, Term.realize_var]
    rfl
  exact ⟨((hadd.map_expansion LHom.sumInl).mono (empty_subset A)),
    ((hmul.map_expansion LHom.sumInl).mono (empty_subset A)),
    ((hle.map_expansion LHom.sumInr).mono (empty_subset A))⟩

/-! ### Theorem 2.1 for definable polytope families -/

section Families

variable {L : FirstOrder.Language.{u, v}} [L.Structure R] {A : Set R}

/-- **Theorem 2.1 for definable polytope families over every ordered field.** Let `R` be any
linearly ordered field, Archimedean or not, and `L` any language in which the field operations
and the order of `R` are `A`-definable. For an `A`-definable family `F` of nonempty polytopes in
`R^m` with a Hausdorff–Lipschitz parametrization, `t ↦ s_m^{(θ)}(F t)` selects a point of each
polytope, each of its coordinates is `A`-definable, and it is Lipschitz with `C_recR θ m`. -/
theorem theorem_2_1_polytope_families (hF : FieldDef L A) {p m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1) :
    letI := polytopeSectionCompactness R
    ∀ {F : (Fin p → R) → DCC R m}, DFam L A F →
    ∀ {ρ : (Fin p → R) → (Fin p → R) → R} {Lc : R}, 0 ≤ Lc → (∀ x y, 0 ≤ ρ x y) →
    (∀ x y, HausdorffLeR (F x).carrier (F y).carrier (Lc * ρ x y)) →
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    (∀ k : Fin m, DFn L A (fun x => selectorR θ (F x) k)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤ C_recR θ m * Lc * ρ x y) := by
  letI := polytopeSectionCompactness R
  intro F hFam ρ Lc hL hρ hLip
  exact theorem_2_1_field_definable hF hm hθ0 hθ1 hFam hL hρ hLip

end Families

/-! ### Hulls of finitely many points -/

variable {m : ℕ}

/-- **Membership in the hull of `e₀, …, e_{N-1}` is a condition on barycentric weights.** -/
theorem mem_convexHull_range_iff {N : ℕ} (e : Fin N → Fin m → R) (x : Fin m → R) :
    x ∈ convexHull R (range e) ↔
      ∃ w : Fin N → R, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • e i = x := by
  let f : (Fin N → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun w => ∑ i, w i • e i
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hr : range e = f '' range (fun i j : Fin N => if i = j then (1 : R) else 0) := by
    have hb : ∀ i, f (fun j => if i = j then (1 : R) else 0) = e i := fun i => by
      show ∑ j, (if i = j then (1 : R) else 0) • e j = e i
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← range_comp]
    exact congrArg range (funext fun i => (hb i).symm)
  have hs : convexHull R (range fun i j : Fin N => if i = j then (1 : R) else 0) =
      stdSimplex R (Fin N) := by
    convert convexHull_basis_eq_stdSimplex (R := R) (Fin N)
  rw [hr, ← LinearMap.image_convexHull, hs]
  constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩; exact ⟨w, hw0, hw1, rfl⟩
  · rintro ⟨w, hw0, hw1, rfl⟩; exact ⟨w, ⟨hw0, hw1⟩, rfl⟩

attribute [local instance] polytopeSectionCompactness

/-- The translate `conv{e₀ + t, …, e_{N-1} + t}` of a fixed polytope, as a `DCC` of the polytope
class. -/
noncomputable def translateDCC {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N) (t : Fin m → R) :
    @DCC R _ (polytopeSectionCompactness R) m :=
  polytopeDCC (Finset.univ.image fun i => e i + t)
    ⟨e ⟨0, hN⟩ + t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma translateDCC_carrier {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N) (t : Fin m → R) :
    (translateDCC e hN t).carrier = convexHull R (range fun i => e i + t) := by
  show convexHull R ((Finset.univ.image fun i => e i + t : Finset (Fin m → R)) :
    Set (Fin m → R)) = _
  rw [Finset.coe_image, Finset.coe_univ, image_univ]

lemma mem_translateDCC_iff {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N) (t x : Fin m → R) :
    x ∈ (translateDCC e hN t).carrier ↔
      ∃ w : Fin N → R, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ k, ∑ i, w i * (e i k + t k) = x k := by
  rw [translateDCC_carrier, mem_convexHull_range_iff]
  refine exists_congr fun w => and_congr_right' <| and_congr_right' ?_
  constructor
  · rintro rfl k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  · intro h; funext k; rw [← h k]; simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]

/-- Shifting a point of `P + t` by `s - t` lands in `P + s`. -/
lemma translate_shift {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N) {t s a : Fin m → R}
    (ha : a ∈ (translateDCC e hN t).carrier) : a + (s - t) ∈ (translateDCC e hN s).carrier := by
  obtain ⟨w, hw0, hw1, hw⟩ := (mem_translateDCC_iff e hN t a).mp ha
  refine (mem_translateDCC_iff e hN s _).mpr ⟨w, hw0, hw1, fun k => ?_⟩
  have h1 : ∑ i, w i * (e i k + s k) = ∑ i, w i * (e i k + t k) + (∑ i, w i) * (s k - t k) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, hw k, hw1, one_mul]; simp only [Pi.add_apply, Pi.sub_apply]

/-- **The translate family is `1`-Lipschitz** for the `ℓ^∞` Hausdorff distance. -/
theorem translate_hausdorff {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N) (x y : Fin m → R) :
    HausdorffLeR (translateDCC e hN x).carrier (translateDCC e hN y).carrier
      (1 * infDistR x y) := by
  rw [one_mul]
  have hd : ∀ a x y : Fin m → R, infDistR a (a + (y - x)) ≤ infDistR x y := fun a x y =>
    (infDistR_le_iff (infDistR_nonneg x y)).mpr fun k => by
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [show a k - (a k + (y k - x k)) = x k - y k by ring]
      exact abs_sub_le_infDistR x y k
  refine ⟨fun a ha => ⟨_, translate_shift e hN ha, hd a x y⟩, fun b hb => ⟨_, translate_shift e hN hb, ?_⟩⟩
  rw [infDistR_comm x y]; exact hd b y x

section Translates

variable {L : FirstOrder.Language.{u, v}} [L.Structure R] {A : Set R}

omit [LinearOrderedField R] in
lemma dfn_const' {α : Type} {c : R} (hc : c ∈ A) : DFn L A (fun _ : α → R => c) :=
  ⟨(Term.var none).equal (L.con (⟨c, hc⟩ : A)).term, by ext v; simp [eq_comm]⟩

lemma dfn_fsum (hF : FieldDef L A) {α ι : Type} [Finite α] [DecidableEq ι] {f : ι → (α → R) → R}
    (hf : ∀ i, DFn L A (f i)) (s : Finset ι) : DFn L A (fun v => ∑ i ∈ s, f i v) := by
  induction s using Finset.induction_on with
  | empty => exact (dfn_zero hF).congr fun v => by simp
  | @insert a s hi ih =>
    exact (DFn.add hF (hf a) ih).congr fun v => by rw [Finset.sum_insert hi]

/-- **The translates of a polytope form a definable family** over any parameter set containing
the vertex coordinates. -/
theorem dfam_translate (hF : FieldDef L A) {N : ℕ} (e : Fin N → Fin m → R) (hN : 0 < N)
    (he : ∀ i k, e i k ∈ A) :
    letI := polytopeSectionCompactness R
    DFam L A (translateDCC e hN) := by
  letI := polytopeSectionCompactness R
  -- variables: `Sum.inl (Sum.inl k)` is `t k`, `Sum.inl (Sum.inr k)` is `x k`, `Sum.inr i` is `w i`
  have h1 : DPred L A (fun u : (Fin m ⊕ Fin m) ⊕ Fin N → R => ∀ i, 0 ≤ u (Sum.inr i)) :=
    DPred.forall_fin fun i => DPred.subst₂ (dpred_le hF 0 1) (dfn_zero hF) (dfn_var _)
  have h2 : DPred L A (fun u : (Fin m ⊕ Fin m) ⊕ Fin N → R => ∑ i, u (Sum.inr i) = 1) :=
    DPred.subst₂ (dpred_eq 0 1) (dfn_fsum hF (fun i => dfn_var (Sum.inr i)) Finset.univ)
      (dfn_one hF)
  have h3 : DPred L A (fun u : (Fin m ⊕ Fin m) ⊕ Fin N → R =>
      ∀ k, ∑ i, u (Sum.inr i) * (e i k + u (Sum.inl (Sum.inl k))) = u (Sum.inl (Sum.inr k))) :=
    DPred.forall_fin fun k => DPred.subst₂ (dpred_eq 0 1)
      (dfn_fsum hF (f := fun i u => u (Sum.inr i) * (e i k + u (Sum.inl (Sum.inl k))))
        (fun i => DFn.mul hF (dfn_var _) (DFn.add hF (dfn_const' (he i k)) (dfn_var _)))
        Finset.univ)
      (dfn_var _)
  have hbody := h1.and (h2.and h3)
  refine (DPred.exists hbody).congr fun v => ?_
  rw [mem_translateDCC_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]

/-- **Theorem 2.1 for the translates of a polytope, over every ordered field.** For every
nonempty list of vertices `e`, the selector `t ↦ s_m^{(θ)}(P + t)` selects a point of `P + t`, is
definable over the vertex coordinates, and is `C_recR θ m`-Lipschitz. -/
theorem translate_selector (hF : FieldDef L A) {N : ℕ} (hm : 1 ≤ m) (e : Fin N → Fin m → R)
    (hN : 0 < N) (he : ∀ i k, e i k ∈ A) {θ : ℚ} (hθ0 : (0 : R) < (θ : R))
    (hθ1 : (θ : R) < 1) :
    letI := polytopeSectionCompactness R
    (∀ t, selectorR θ (translateDCC e hN t) ∈ (translateDCC e hN t).carrier) ∧
    (∀ k : Fin m, DFn L A (fun t => selectorR θ (translateDCC e hN t) k)) ∧
    (∀ x y, infDistR (selectorR θ (translateDCC e hN x)) (selectorR θ (translateDCC e hN y)) ≤
      C_recR θ m * 1 * infDistR x y) :=
  theorem_2_1_polytope_families hF hm hθ0 hθ1 (dfam_translate hF e hN he) zero_le_one
    (fun x y => infDistR_nonneg x y) (translate_hausdorff e hN)

end Translates

/-! ### The hyperreal instance -/

section Hyperreal

open Hyperreal

/-- **A non-Archimedean instance.** Over the hyperreals, the translates `conv{t, t + ε}` of the
infinitesimal segment have a selector that is definable over `{0, ε}` in the language of ordered
rings and is `C_recR θ 1`-Lipschitz. -/
theorem hyperreal_translate_selector {θ : ℚ} (hθ0 : (0 : ℝ*) < (θ : ℝ*)) (hθ1 : (θ : ℝ*) < 1) :
    letI := polytopeSectionCompactness ℝ*
    let e : Fin 2 → Fin 1 → ℝ* := ![fun _ => 0, fun _ => ε]
    (∀ t, selectorR θ (translateDCC e two_pos t) ∈ (translateDCC e two_pos t).carrier) ∧
    (∀ k : Fin 1, @DFn ℝ* orderedRing (orderedRingStr ℝ*) {0, ε} _
      (fun t => selectorR θ (translateDCC e two_pos t) k)) ∧
    (∀ x y, infDistR (selectorR θ (translateDCC e two_pos x))
      (selectorR θ (translateDCC e two_pos y)) ≤ C_recR θ 1 * 1 * infDistR x y) := by
  intro e
  letI := orderedRingStr ℝ*
  refine translate_selector (fieldDef_orderedRing _) le_rfl e two_pos (fun i k => ?_) hθ0 hθ1
  fin_cases i <;> simp [e]

end Hyperreal

end Polytope
end OMinimal
end DefinableSelector
