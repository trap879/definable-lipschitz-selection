import DefinableSelector.UltrapowerSections
import Mathlib.ModelTheory.Ultraproducts

/-!
# The non-Archimedean transfer over ultrapowers: closed bounded definable sets

Let `L` be any first-order language and fix an `L`-structure on `ℝ` in which addition,
multiplication and the order are `∅`-definable. That is every expansion of the real ordered
field, o-minimal or not. Give the ultrapower `ℝ^U = Germ U ℝ` Mathlib's ultraproduct structure
(`ultraStr`). This module uses Łoś's theorem (`Ultraproduct.realize_formula_cast`) to put the
closed bounded definable sets of `ℝ^U` inside the admissible class of `UltrapowerSections`:

* `realize_lift_iff`: Łoś for formulas evaluated at points with given representatives.
* `fieldDef_ultrapower`: the field operations and order of `ℝ^U` are `∅`-definable in `ultraStr`.
* `internal_of_definable`: every set definable with parameters in `ℝ^U` is internal: it is the
  ultraproduct of the standard sets defined by the same formula at the representatives.
* `IsBoundedUP`, `IsClosedUP`: boundedness and closedness for the order topology of `(ℝ^U)^m`,
  stated with `ℝ^U`-valued radii.
* `isInternalCompact_of_internal`: an internal set that is closed and bounded is internal compact
  (almost every standard fibre is closed and bounded, hence compact).
* `isInternalCompact_of_definable`: so every closed bounded definable set is admissible.
* `theorem_2_1_ultrapower_definable`: **Theorem 2.1 over every ultrapower of every expansion of
  the real field.** For every definable family of nonempty closed bounded convex sets in
  `(ℝ^U)^m` with a Hausdorff–Lipschitz parametrization, the `r02` selector is a definable selection,
  Lipschitz with the constant `C_recR θ m`.
-/

namespace DefinableSelector
namespace OMinimal
namespace Ultrapower

open Filter Set FirstOrder FirstOrder.Language
open DefinableSelector.RealDefinability

universe u v

variable {α : Type*} (φ : Ultrafilter α) {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]

/-- The ultrapower structure on `ℝ^U`: Mathlib's ultraproduct structure on `∏_U ℝ`, which is the
same type as `Germ U ℝ`. -/
noncomputable abbrev ultraStr : L.Structure (UP φ) :=
  (inferInstance : L.Structure ((φ : Filter α).Product fun _ => ℝ))

/-- **Łoś's theorem** at points with given representatives. -/
theorem realize_lift_iff {β : Type*} (ψ : L.Formula β) (r : α → β → ℝ) :
    @Formula.Realize L (UP φ) (ultraStr φ) β ψ (lift φ r) ↔
      ∀ᶠ a in (φ : Filter α), ψ.Realize (r a) :=
  Ultraproduct.realize_formula_cast (M := fun _ => ℝ) (u := φ) ψ (fun i a => r a i)

variable {φ}

/-- A set whose membership is decided almost everywhere by a `∅`-definable standard set is
`∅`-definable in the ultrapower. -/
theorem definable_of_transfer {β : Type*} {s : Set (β → ℝ)} (hs : (∅ : Set ℝ).Definable L s)
    {S : Set (β → UP φ)} (hS : ∀ r, lift φ r ∈ S ↔ ∀ᶠ a in (φ : Filter α), r a ∈ s) :
    @Set.Definable (UP φ) ∅ L (ultraStr φ) β S := by
  letI := ultraStr φ (L := L)
  obtain ⟨ψ, hψ⟩ := empty_definable_iff.mp hs
  refine empty_definable_iff.mpr ⟨ψ, ?_⟩
  ext v
  obtain ⟨r, rfl⟩ := exists_lift v
  rw [hS, mem_setOf_eq, realize_lift_iff φ ψ r, hψ]
  rfl

variable (φ)

/-- **The field operations and order of `ℝ^U` are `∅`-definable** in the ultrapower structure. -/
theorem fieldDef_ultrapower (hF : FieldDef L (∅ : Set ℝ)) :
    @FieldDef (UP φ) _ L (ultraStr φ) ∅ := by
  letI := ultraStr φ (L := L)
  refine ⟨definable_of_transfer hF.add fun r => ?_, definable_of_transfer hF.mul fun r => ?_,
    definable_of_transfer hF.le fun r => ?_⟩
  · show ((fun a => r a 0 + r a 1 : α → ℝ) : UP φ) = ((fun a => r a 2 : α → ℝ) : UP φ) ↔ _
    exact Germ.coe_eq
  · show ((fun a => r a 0 * r a 1 : α → ℝ) : UP φ) = ((fun a => r a 2 : α → ℝ) : UP φ) ↔ _
    exact Germ.coe_eq
  · exact Germ.coe_le

variable {φ}

/-- **Definable sets of `ℝ^U` are internal** (Łoś): a set definable with parameters is the
ultraproduct of the standard sets cut out by the same formula at representatives of the
parameters. -/
theorem internal_of_definable {A : Set (UP φ)} {β : Type*} {S : Set (β → UP φ)}
    (hS : @Set.Definable (UP φ) A L (ultraStr φ) β S) :
    ∃ T : α → Set (β → ℝ), ∀ r, lift φ r ∈ S ↔ ∀ᶠ a in (φ : Filter α), r a ∈ T a := by
  letI := ultraStr φ (L := L)
  obtain ⟨ψ, rfl⟩ := definable_iff_exists_formula_sum.mp hS
  choose ζ hζ using fun c : A => Quot.exists_rep (c : UP φ)
  refine ⟨fun a => {y | ψ.Realize (Sum.elim (fun c => ζ c a) y)}, fun r => ?_⟩
  have hv : Sum.elim (fun c : A => (c : UP φ)) (lift φ r) =
      lift φ (fun a => Sum.elim (fun c => ζ c a) (r a)) := by
    funext i
    cases i with
    | inl c => exact (hζ c).symm
    | inr k => rfl
  show ψ.Realize (Sum.elim (fun c : A => (c : UP φ)) (lift φ r)) ↔ _
  rw [hv, realize_lift_iff φ ψ]
  rfl

/-- Boundedness in `(ℝ^U)^m`, with an `ℝ^U`-valued bound. -/
def IsBoundedUP {m : ℕ} (S : Set (Fin m → UP φ)) : Prop :=
  ∃ R : UP φ, ∀ x ∈ S, ∀ k, -R ≤ x k ∧ x k ≤ R

/-- Closedness in the order topology of `(ℝ^U)^m`: every point outside `S` has an open box of
some positive `ℝ^U`-valued radius missing `S`. -/
def IsClosedUP {m : ℕ} (S : Set (Fin m → UP φ)) : Prop :=
  ∀ y ∉ S, ∃ ε : UP φ, 0 < ε ∧ ∀ x ∈ S, ∃ k, ¬ (y k - ε < x k ∧ x k < y k + ε)

/-- **Closed bounded internal sets are internal compact:** `U`-almost every standard fibre is
closed and bounded. -/
theorem isInternalCompact_of_internal {m : ℕ} {S : Set (Fin m → UP φ)}
    {T : α → Set (Fin m → ℝ)} (hT : ∀ r, lift φ r ∈ S ↔ ∀ᶠ a in (φ : Filter α), r a ∈ T a)
    (hcl : IsClosedUP S) (hbd : IsBoundedUP S) : IsInternalCompact φ S := by
  classical
  -- almost every fibre is bounded by the representative of the bound
  obtain ⟨R, hR⟩ := hbd
  obtain ⟨Rf, rfl⟩ := Quot.exists_rep R
  have hB : ∀ᶠ a in (φ : Filter α), ∀ y ∈ T a, ∀ k, -Rf a ≤ y k ∧ y k ≤ Rf a := by
    by_contra hne
    have hbad := Ultrafilter.eventually_not.mpr hne
    let w : α → Fin m → ℝ := fun a => if h : ∃ y ∈ T a, ∃ k, ¬ (-Rf a ≤ y k ∧ y k ≤ Rf a)
      then Classical.choose h else 0
    have hw : ∀ a, (∃ y ∈ T a, ∃ k, ¬ (-Rf a ≤ y k ∧ y k ≤ Rf a)) →
        w a ∈ T a ∧ ∃ k, ¬ (-Rf a ≤ w a k ∧ w a k ≤ Rf a) := fun a h => by
      simp only [w, h, dite_true]; exact Classical.choose_spec h
    have hbad' : ∀ᶠ a in (φ : Filter α), w a ∈ T a ∧ ∃ k, ¬ (-Rf a ≤ w a k ∧ w a k ≤ Rf a) :=
      hbad.mono fun a ha => hw a (by push_neg at ha ⊢; exact ha)
    have hx : lift φ w ∈ S := (hT w).2 (hbad'.mono fun a ha => ha.1)
    have hk : ∀ k, ∀ᶠ a in (φ : Filter α), -Rf a ≤ w a k ∧ w a k ≤ Rf a := fun k =>
      ((Germ.coe_le.mp (hR _ hx k).1).and (Germ.coe_le.mp (hR _ hx k).2)).mono
        fun a h => ⟨h.1, h.2⟩
    obtain ⟨a, ha1, ha2⟩ := ((eventually_all.mpr hk).and hbad').exists
    obtain ⟨k, hk'⟩ := ha2.2
    exact hk' (ha1 k)
  -- almost every fibre is closed
  have hC : ∀ᶠ a in (φ : Filter α), IsClosed (T a) := by
    by_contra hne
    have hbad := Ultrafilter.eventually_not.mpr hne
    have hex : ∀ a, ¬ IsClosed (T a) → ∃ y ∈ closure (T a), y ∉ T a := fun a h => by
      by_contra h'
      push_neg at h'
      exact h (closure_subset_iff_isClosed.mp h')
    let yf : α → Fin m → ℝ := fun a => if h : ∃ y ∈ closure (T a), y ∉ T a
      then Classical.choose h else 0
    have hy : ∀ a, ¬ IsClosed (T a) → yf a ∈ closure (T a) ∧ yf a ∉ T a := fun a h => by
      have h' := hex a h
      simp only [yf, h', dite_true]; exact Classical.choose_spec h'
    have hyS : lift φ yf ∉ S := by
      intro hmem
      obtain ⟨a, h1, h2⟩ := (((hT yf).1 hmem).and hbad).exists
      exact (hy a h2).2 h1
    obtain ⟨ε, hε, hεS⟩ := hcl _ hyS
    obtain ⟨εf, rfl⟩ := Quot.exists_rep ε
    have hεpos : ∀ᶠ a in (φ : Filter α), 0 < εf a := Germ.coe_pos.mp hε
    let xf : α → Fin m → ℝ := fun a => if h : ∃ b ∈ T a, dist (yf a) b < εf a
      then Classical.choose h else 0
    have hx : ∀ a, ¬ IsClosed (T a) → 0 < εf a →
        xf a ∈ T a ∧ dist (yf a) (xf a) < εf a := fun a h hpos => by
      have h' := Metric.mem_closure_iff.mp (hy a h).1 _ hpos
      simp only [xf, h', dite_true]; exact Classical.choose_spec h'
    have hgood := hbad.and hεpos
    have hxS : lift φ xf ∈ S := (hT xf).2 (hgood.mono fun a ha => (hx a ha.1 ha.2).1)
    obtain ⟨k, hk⟩ := hεS _ hxS
    apply hk
    have hlo : ∀ᶠ a in (φ : Filter α), yf a k - εf a < xf a k := hgood.mono fun a ha => by
      have h1 := (dist_le_pi_dist (yf a) (xf a) k).trans_lt (hx a ha.1 ha.2).2
      rw [Real.dist_eq] at h1
      linarith [(abs_sub_lt_iff.mp h1).1]
    have hhi : ∀ᶠ a in (φ : Filter α), xf a k < yf a k + εf a := hgood.mono fun a ha => by
      have h1 := (dist_le_pi_dist (yf a) (xf a) k).trans_lt (hx a ha.1 ha.2).2
      rw [Real.dist_eq] at h1
      linarith [(abs_sub_lt_iff.mp h1).2]
    exact ⟨Germ.coe_lt.mpr hlo, Germ.coe_lt.mpr hhi⟩
  -- replace the fibres on a null set by `∅`
  refine ⟨fun a => if IsCompact (T a) then T a else ∅, fun a => ?_, fun r => ?_⟩
  · by_cases h : IsCompact (T a)
    · simp only [h, if_true]
    · simp only [h, if_false]; exact isCompact_empty
  · have hcpt : ∀ᶠ a in (φ : Filter α), IsCompact (T a) := (hB.and hC).mono fun a ha =>
      (isCompact_univ_pi fun _ => isCompact_Icc (a := -Rf a) (b := Rf a)).of_isClosed_subset
        ha.2 fun y hy k _ => ha.1 y hy k
    rw [hT r]
    constructor
    · intro h; filter_upwards [h, hcpt] with a h1 h2; simp only [h2, if_true]; exact h1
    · intro h; filter_upwards [h, hcpt] with a h1 h2; simp only [h2, if_true] at h1; exact h1

/-- **Closed bounded definable sets of `(ℝ^U)^m` are admissible.** -/
theorem isInternalCompact_of_definable {A : Set (UP φ)} {m : ℕ} {S : Set (Fin m → UP φ)}
    (hS : @Set.Definable (UP φ) A L (ultraStr φ) (Fin m) S) (hcl : IsClosedUP S)
    (hbd : IsBoundedUP S) : IsInternalCompact φ S := by
  obtain ⟨T, hT⟩ := internal_of_definable hS
  exact isInternalCompact_of_internal hT hcl hbd

/-! ### Theorem 2.1 for definable families of closed bounded convex sets -/

/-- The fibre `{x | (t, x) ∈ D}` of a set of pairs. -/
def fiber {p m : ℕ} (D : Set (Fin p ⊕ Fin m → UP φ)) (t : Fin p → UP φ) : Set (Fin m → UP φ) :=
  {x | Sum.elim t x ∈ D}

/-- Fibres of a definable set are definable over the parameters together with `t`. -/
lemma definable_fiber {A : Set (UP φ)} {p m : ℕ} {D : Set (Fin p ⊕ Fin m → UP φ)}
    (hD : @Set.Definable (UP φ) A L (ultraStr φ) _ D) (t : Fin p → UP φ) :
    @Set.Definable (UP φ) (A ∪ range t) L (ultraStr φ) _ (fiber D t) := by
  letI := ultraStr φ (L := L)
  have hD' : DPred L (A ∪ range t) (fun v : Fin p ⊕ Fin m → UP φ => v ∈ D) :=
    hD.mono subset_union_left
  have h := DPred.subst (α := Fin m) hD'
    (φ := fun b v => Sum.elim (fun k => t k) (fun j => v j) b)
    (fun b => by
      cases b with
      | inl k => exact Polytope.dfn_const' (Or.inr ⟨k, rfl⟩)
      | inr j => exact dfn_var j)
  refine h.congr fun v => ?_
  show _ ↔ Sum.elim t v ∈ D
  have : (fun b => Sum.elim (fun k => t k) (fun j => v j) b) = Sum.elim t v := by
    funext b; cases b <;> rfl
  rw [this]

/-- **Theorem 2.1 over every ultrapower of every expansion of the real field**, for arbitrary
definable sets. Let `L` be a language with an `L`-structure on `ℝ` in which `+`, `·`, `≤` are
`∅`-definable, `U` an ultrafilter and `ℝ^U` the ultrapower with its ultraproduct structure. Let
`D ⊆ (ℝ^U)^p × (ℝ^U)^m` be `A`-definable, with every fibre `D_t` nonempty, convex, closed and
bounded, and `t ↦ D_t` Hausdorff–Lipschitz. Then there is a selection `s(t) ∈ D_t` whose
coordinates are `A`-definable and which is Lipschitz with the constant `C_recR θ m`. -/
theorem theorem_2_1_ultrapower_definable (hF : FieldDef L (∅ : Set ℝ)) {A : Set (UP φ)}
    {p m : ℕ} (hm : 1 ≤ m) {θ : ℚ} (hθ0 : (0 : UP φ) < (θ : UP φ)) (hθ1 : (θ : UP φ) < 1)
    {D : Set (Fin p ⊕ Fin m → UP φ)} (hD : @Set.Definable (UP φ) A L (ultraStr φ) _ D)
    (hne : ∀ t, (fiber D t).Nonempty) (hconv : ∀ t, Convex (UP φ) (fiber D t))
    (hcl : ∀ t, IsClosedUP (fiber D t)) (hbd : ∀ t, IsBoundedUP (fiber D t))
    {ρ : (Fin p → UP φ) → (Fin p → UP φ) → UP φ} {Lc : UP φ} (hL : 0 ≤ Lc)
    (hρ : ∀ x y, 0 ≤ ρ x y) (hLip : ∀ x y, HausdorffLeR (fiber D x) (fiber D y) (Lc * ρ x y)) :
    ∃ s : (Fin p → UP φ) → Fin m → UP φ,
      (∀ t, s t ∈ fiber D t) ∧
      (∀ k : Fin m, @DFn (UP φ) L (ultraStr φ) A _ (fun t => s t k)) ∧
      (∀ x y, infDistR (s x) (s y) ≤ C_recR θ m * Lc * ρ x y) := by
  letI := ultraStr φ (L := L)
  letI := internalSectionCompactness φ
  let F : (Fin p → UP φ) → DCC (UP φ) m := fun t =>
    internalDCC φ (fiber D t) (isInternalCompact_of_definable (definable_fiber hD t) (hcl t) (hbd t))
      (hne t) (hconv t)
  have hFam : DFam L A F := by
    refine (show DPred L A (fun v : Fin p ⊕ Fin m → UP φ => v ∈ D) from hD).congr fun v => ?_
    show v ∈ D ↔ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ∈ D
    rw [Sum.elim_comp_inl_inr]
  have hA : FieldDef L A := by
    have h0 := fieldDef_ultrapower φ hF
    exact ⟨h0.add.mono (empty_subset A), h0.mul.mono (empty_subset A), h0.le.mono (empty_subset A)⟩
  obtain ⟨h1, h2, h3⟩ := theorem_2_1_field_definable hA hm hθ0 hθ1 hFam hL hρ hLip
  exact ⟨fun t => selectorR θ (F t), h1, h2, h3⟩

/-! ### Non-vacuity: the moving box in an ultrapower -/

/-- The moving unit box `{(t, x) | t_k ≤ x_k ≤ t_k + 1}` in `(ℝ^U)^m × (ℝ^U)^m`. -/
def movingBoxUP (m : ℕ) : Set (Fin m ⊕ Fin m → UP φ) :=
  {v | ∀ k, v (Sum.inl k) ≤ v (Sum.inr k) ∧ v (Sum.inr k) ≤ v (Sum.inl k) + 1}

lemma mem_fiber_movingBoxUP {m : ℕ} (t x : Fin m → UP φ) :
    x ∈ fiber (movingBoxUP m) t ↔ ∀ k, t k ≤ x k ∧ x k ≤ t k + 1 := Iff.rfl

/-- **The hypotheses of `theorem_2_1_ultrapower_definable` are satisfiable** in every ultrapower
of every expansion of the real field: the moving box is a `∅`-definable family of nonempty
closed bounded convex sets, `1`-Lipschitz in the Hausdorff distance, so it has a `∅`-definable
Lipschitz selection. -/
theorem movingBoxUP_selector (hF : FieldDef L (∅ : Set ℝ)) {m : ℕ} (hm : 1 ≤ m) {θ : ℚ}
    (hθ0 : (0 : UP φ) < (θ : UP φ)) (hθ1 : (θ : UP φ) < 1) :
    ∃ s : (Fin m → UP φ) → Fin m → UP φ,
      (∀ t, s t ∈ fiber (movingBoxUP m) t) ∧
      (∀ k : Fin m, @DFn (UP φ) L (ultraStr φ) ∅ _ (fun t => s t k)) ∧
      (∀ x y, infDistR (s x) (s y) ≤ C_recR θ m * 1 * infDistR x y) := by
  letI := ultraStr φ (L := L)
  letI := internalSectionCompactness φ
  have hF' := fieldDef_ultrapower φ hF
  have hD : @Set.Definable (UP φ) ∅ L (ultraStr φ) _ (movingBoxUP (φ := φ) m) :=
    DPred.forall_fin fun k =>
      (DPred.subst₂ (dpred_le hF' 0 1) (dfn_var (Sum.inl k)) (dfn_var (Sum.inr k))).and
        (DPred.subst₂ (dpred_le hF' 0 1) (dfn_var (Sum.inr k))
          (DFn.add hF' (dfn_var (Sum.inl k)) (dfn_one hF')))
  refine theorem_2_1_ultrapower_definable hF hm hθ0 hθ1 hD (fun t => ⟨t, fun k =>
    ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩⟩) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    zero_le_one (fun x y => infDistR_nonneg x y) (fun x y => ?_)
  · intro x hx y hy a b ha hb hab
    rw [mem_fiber_movingBoxUP] at hx hy ⊢
    intro k
    obtain ⟨hx1, hx2⟩ := hx k
    obtain ⟨hy1, hy2⟩ := hy k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · intro y hy
    rw [mem_fiber_movingBoxUP] at hy
    push_neg at hy
    obtain ⟨k, hk⟩ := hy
    by_cases hlt : y k < t k
    · refine ⟨t k - y k, sub_pos.mpr hlt, fun x hx => ⟨k, fun h => ?_⟩⟩
      have := ((mem_fiber_movingBoxUP _ _).mp hx k).1
      linarith [h.2]
    · have h1 : t k + 1 < y k := hk (not_lt.mp hlt)
      refine ⟨y k - (t k + 1), sub_pos.mpr h1, fun x hx => ⟨k, fun h => ?_⟩⟩
      have := ((mem_fiber_movingBoxUP _ _).mp hx k).2
      linarith [h.1]
  · refine ⟨∑ j, |t j| + 1, fun x hx k => ?_⟩
    obtain ⟨h1, h2⟩ := (mem_fiber_movingBoxUP _ _).mp hx k
    have hk : |t k| ≤ ∑ j, |t j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (t j)) (Finset.mem_univ k)
    constructor <;> linarith [neg_abs_le (t k), le_abs_self (t k)]
  · rw [one_mul]
    have hd : ∀ a x y : Fin m → UP φ, infDistR a (a + (y - x)) ≤ infDistR x y := fun a x y =>
      (infDistR_le_iff (infDistR_nonneg x y)).mpr fun k => by
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show a k - (a k + (y k - x k)) = x k - y k by ring]
        exact abs_sub_le_infDistR x y k
    have hs : ∀ x y a : Fin m → UP φ, a ∈ fiber (movingBoxUP m) x →
        a + (y - x) ∈ fiber (movingBoxUP m) y := fun x y a ha => by
      rw [mem_fiber_movingBoxUP] at ha ⊢
      intro k
      obtain ⟨h1, h2⟩ := ha k
      simp only [Pi.add_apply, Pi.sub_apply]
      constructor <;> linarith
    refine ⟨fun a ha => ⟨_, hs x y a ha, hd a x y⟩, fun b hb => ⟨_, hs y x b hb, ?_⟩⟩
    rw [infDistR_comm x y]; exact hd b y x

end Ultrapower
end OMinimal
end DefinableSelector
