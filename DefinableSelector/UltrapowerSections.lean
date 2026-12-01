import DefinableSelector.PolytopeDefinable
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Data.Real.Hyperreal

/-!
# Theorem 2.1 over every ultrapower of `ℝ`, for internal compact sets

`theorem_2_1_ominimal` holds over any linearly ordered field once an admissible class
(`DefinableSectionCompactness`) is supplied. Over `ℝ` the compact sets form one; over a
non-Archimedean field the intended class is "closed, bounded and definable" in an o-minimal
expansion, which needs o-minimality. `PolytopeSections` gave the polytopes over every ordered field.
This module gives a much larger class over every ultrapower `ℝ^U = Germ U ℝ` of the reals, the
hyperreals `ℝ*` included, without any o-minimality.

A set `S ⊆ (ℝ^U)^m` is **internal compact** if it is the ultraproduct of compact sets
`T a ⊆ ℝ^m`: a point with standard representatives `r a` lies in `S` exactly when `r a ∈ T a` for
`U`-almost every `a`. Coordinate extrema and coordinate sections of such a set are computed
fibrewise in `ℝ^m`, where compactness gives them.

* `lift`, `exists_lift`, `lift_eq_iff`, `lift_apply_le_iff`: points of `(ℝ^U)^m` and their
  representatives.
* `IsInternalCompact`, `internalSectionCompactness`: the internal compact sets are an admissible
  class (`exists_coordMin_internal`, `exists_coordMax_internal`, `isInternalCompact_projSection`).
* `theorem_2_1_ultrapower`: over every ultrapower of `ℝ`, the `r02` selector selects a point of
  every internal compact convex set and is Hausdorff–Lipschitz with `C_recR θ m`;
  `theorem_2_1_ultrapower_families`: definable families of such sets, in any language with
  definable field operations, have definable Lipschitz selectors.
* `internalBall`, `isInternalCompact_ball`: the ultraproduct of the Euclidean balls of radii
  `ρ a` is internal compact. Over `ℝ*` with `ρ n = 1/n` this is the Euclidean ball of
  infinitesimal radius `ε` (`hyperreal_infinitesimal_ball`).
-/

namespace DefinableSelector
namespace OMinimal
namespace Ultrapower

open Filter Set

variable {α : Type*} (φ : Ultrafilter α)

/-- The ultrapower `ℝ^U`. -/
abbrev UP := Germ (φ : Filter α) ℝ

/-- The point of `(ℝ^U)^β` whose `k`-th coordinate has representative `a ↦ r a k`. -/
def lift {β : Type*} (r : α → β → ℝ) : β → UP φ :=
  fun k => ((fun a => r a k : α → ℝ) : UP φ)

variable {φ}

lemma exists_lift {β : Type*} (x : β → UP φ) : ∃ r : α → β → ℝ, lift φ r = x := by
  choose f hf using fun k => Quot.exists_rep (x k)
  exact ⟨fun a k => f k a, funext fun k => hf k⟩

lemma lift_eq_iff {β : Type*} [Finite β] (r s : α → β → ℝ) :
    lift φ r = lift φ s ↔ ∀ᶠ a in (φ : Filter α), r a = s a := by
  simp only [lift, funext_iff, Germ.coe_eq, EventuallyEq]
  rw [← eventually_all]

lemma lift_apply_le_iff {β : Type*} (r s : α → β → ℝ) (k : β) :
    lift φ r k ≤ lift φ s k ↔ ∀ᶠ a in (φ : Filter α), r a k ≤ s a k :=
  Germ.coe_le

lemma lift_apply_eq_iff {β : Type*} (r : α → β → ℝ) (k : β) (γ : α → ℝ) :
    lift φ r k = (γ : UP φ) ↔ ∀ᶠ a in (φ : Filter α), r a k = γ a :=
  Germ.coe_eq

variable (φ)

/-- **Internal compact sets:** ultraproducts of compact subsets of `ℝ^m`. -/
def IsInternalCompact {m : ℕ} (S : Set (Fin m → UP φ)) : Prop :=
  ∃ T : α → Set (Fin m → ℝ), (∀ a, IsCompact (T a)) ∧
    ∀ r : α → Fin m → ℝ, lift φ r ∈ S ↔ ∀ᶠ a in (φ : Filter α), r a ∈ T a

variable {φ}

/-- A fibrewise extremal point: in each nonempty compact fibre, a point minimising `g`. -/
lemma exists_fibre_min {m : ℕ} {T : α → Set (Fin m → ℝ)} (hT : ∀ a, IsCompact (T a))
    (g : (Fin m → ℝ) → ℝ) (hg : Continuous g) :
    ∃ p : α → Fin m → ℝ, ∀ a, (T a).Nonempty → p a ∈ T a ∧ ∀ y ∈ T a, g (p a) ≤ g y := by
  classical
  refine ⟨fun a => if h : (T a).Nonempty then
    Classical.choose ((hT a).exists_isMinOn h hg.continuousOn) else 0, fun a ha => ?_⟩
  simp only [ha, dite_true]
  obtain ⟨hmem, hmin⟩ := Classical.choose_spec ((hT a).exists_isMinOn ha hg.continuousOn)
  exact ⟨hmem, fun y hy => hmin hy⟩

theorem exists_coordMin_internal {m : ℕ} {S : Set (Fin m → UP φ)} (hS : IsInternalCompact φ S)
    (hne : S.Nonempty) (i : Fin m) : ∃ x ∈ S, ∀ y ∈ S, x i ≤ y i := by
  obtain ⟨T, hT, hmem⟩ := hS
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, rfl⟩ := exists_lift x
  have hr := (hmem r).1 hx
  obtain ⟨p, hp⟩ := exists_fibre_min hT (fun y => y i) (continuous_apply i)
  refine ⟨lift φ p, (hmem p).2 (hr.mono fun a ha => (hp a ⟨_, ha⟩).1), fun y hy => ?_⟩
  obtain ⟨s, rfl⟩ := exists_lift y
  exact (lift_apply_le_iff p s i).2 (((hmem s).1 hy).mono fun a ha => (hp a ⟨_, ha⟩).2 _ ha)

theorem exists_coordMax_internal {m : ℕ} {S : Set (Fin m → UP φ)} (hS : IsInternalCompact φ S)
    (hne : S.Nonempty) (i : Fin m) : ∃ x ∈ S, ∀ y ∈ S, y i ≤ x i := by
  obtain ⟨T, hT, hmem⟩ := hS
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, rfl⟩ := exists_lift x
  have hr := (hmem r).1 hx
  obtain ⟨p, hp⟩ := exists_fibre_min hT (fun y => -y i) (continuous_apply i).neg
  refine ⟨lift φ p, (hmem p).2 (hr.mono fun a ha => (hp a ⟨_, ha⟩).1), fun y hy => ?_⟩
  obtain ⟨s, rfl⟩ := exists_lift y
  exact (lift_apply_le_iff s p i).2 (((hmem s).1 hy).mono fun a ha => by
    have := (hp a ⟨_, ha⟩).2 _ ha; simp only at this; linarith)

/-- **Coordinate sections of internal compact sets are internal compact**, computed fibrewise. -/
theorem isInternalCompact_projSection {n : ℕ} {S : Set (Fin (n + 1) → UP φ)}
    (hS : IsInternalCompact φ S) (i : Fin (n + 1)) (c : UP φ) :
    IsInternalCompact φ (Fin.removeNth i '' (S ∩ {x | x i = c})) := by
  obtain ⟨T, hT, hmem⟩ := hS
  obtain ⟨γ, rfl⟩ := Quot.exists_rep c
  have hrem : Continuous (Fin.removeNth i : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
    continuous_pi fun k => continuous_apply _
  refine ⟨fun a => Fin.removeNth i '' (T a ∩ {x | x i = γ a}), fun a =>
    ((hT a).inter_right (isClosed_eq (continuous_apply i) continuous_const)).image hrem,
    fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨x, ⟨hxS, hxi⟩, hxr⟩
    obtain ⟨q, rfl⟩ := exists_lift x
    have hq := (hmem q).1 hxS
    have hqi : ∀ᶠ a in (φ : Filter α), q a i = γ a := (lift_apply_eq_iff q i γ).1 hxi
    have hqr : ∀ᶠ a in (φ : Filter α), Fin.removeNth i (q a) = r a :=
      (lift_eq_iff (fun a => Fin.removeNth i (q a)) r).1 hxr
    filter_upwards [hq, hqi, hqr] with a h1 h2 h3
    exact ⟨q a, ⟨h1, h2⟩, h3⟩
  · intro h
    let q : α → Fin (n + 1) → ℝ := fun a => Fin.insertNth i (γ a) (r a)
    have hq : ∀ᶠ a in (φ : Filter α), q a ∈ T a := h.mono fun a ⟨y, ⟨hy, hyi⟩, hyr⟩ => by
      have : y = q a := by
        rw [← Fin.insertNth_self_removeNth i y, hyi, hyr]
      exact this ▸ hy
    refine ⟨lift φ q, ⟨(hmem q).2 hq, ?_⟩, ?_⟩
    · exact (lift_apply_eq_iff q i γ).2 (Eventually.of_forall fun a => Fin.insertNth_apply_same _ _ _)
    · exact (lift_eq_iff (fun a => Fin.removeNth i (q a)) r).2
        (Eventually.of_forall fun a => Fin.removeNth_insertNth _ _ _)

variable (φ)

/-- **The internal compact sets are an admissible class over `ℝ^U`.** -/
noncomputable def internalSectionCompactness : DefinableSectionCompactness (UP φ) where
  Adm := fun S => IsInternalCompact φ S
  exists_coordMin := fun hS hne i => exists_coordMin_internal hS hne i
  exists_coordMax := fun hS hne i => exists_coordMax_internal hS hne i
  adm_projSection := fun hS i c => isInternalCompact_projSection hS i c

/-- A nonempty convex internal compact set, as a `DCC`. -/
noncomputable def internalDCC {m : ℕ} (S : Set (Fin m → UP φ)) (hS : IsInternalCompact φ S)
    (hne : S.Nonempty) (hconv : Convex (UP φ) S) :
    @DCC (UP φ) _ (internalSectionCompactness φ) m :=
  letI := internalSectionCompactness φ
  { carrier := S
    adm := hS
    nonempty := hne
    convex := hconv
    coordMin := fun j => (Classical.choose (exists_coordMin_internal hS hne j)) j
    coordMax := fun j => (Classical.choose (exists_coordMax_internal hS hne j)) j
    coordMin_attained := fun j =>
      ⟨_, (Classical.choose_spec (exists_coordMin_internal hS hne j)).1, rfl⟩
    coordMax_attained := fun j =>
      ⟨_, (Classical.choose_spec (exists_coordMax_internal hS hne j)).1, rfl⟩
    coordMin_le := fun j _ hy =>
      (Classical.choose_spec (exists_coordMin_internal hS hne j)).2 _ hy
    le_coordMax := fun j _ hy =>
      (Classical.choose_spec (exists_coordMax_internal hS hne j)).2 _ hy }

/-! ### Theorem 2.1 over ultrapowers -/

/-- **Theorem 2.1 (1), (2) over every ultrapower of `ℝ`.** The `r02` selector selects a point of
every internal compact convex set and is Lipschitz for the `ℝ^U`-valued Hausdorff distance with
the constant `C_recR θ m`. -/
theorem theorem_2_1_ultrapower {m : ℕ} {θ : ℚ} (hθ0 : (0 : UP φ) < (θ : UP φ))
    (hθ1 : (θ : UP φ) < 1) (hm : 1 ≤ m) :
    letI := internalSectionCompactness φ
    (∀ K : DCC (UP φ) m, selectorR θ K ∈ K.carrier) ∧
      ∀ (K L : DCC (UP φ) m) {δ : UP φ}, 0 ≤ δ → HausdorffLeR K.carrier L.carrier δ →
        infDistR (selectorR θ K) (selectorR θ L) ≤ C_recR θ m * δ := by
  letI := internalSectionCompactness φ
  exact ⟨fun K => selectorR_mem hθ1 hm K, fun K L _ hδ hH => selectorR_lipschitz hθ0 hθ1 hm K L hδ hH⟩

open RealDefinability in
/-- **Theorem 2.1 (1)–(3) over every ultrapower of `ℝ`.** In any language on `ℝ^U` with
`A`-definable field operations (for instance the ordered-ring language, `fieldDef_orderedRing`),
every `A`-definable family of internal compact convex sets with a Hausdorff–Lipschitz
parametrization has an `A`-definable selector that is Lipschitz with `C_recR θ m`. -/
theorem theorem_2_1_ultrapower_families {L : FirstOrder.Language} [L.Structure (UP φ)]
    {A : Set (UP φ)} (hF : FieldDef L A) {p m : ℕ} (hm : 1 ≤ m) {θ : ℚ}
    (hθ0 : (0 : UP φ) < (θ : UP φ)) (hθ1 : (θ : UP φ) < 1) :
    letI := internalSectionCompactness φ
    ∀ {F : (Fin p → UP φ) → DCC (UP φ) m}, DFam L A F →
    ∀ {ρ : (Fin p → UP φ) → (Fin p → UP φ) → UP φ} {Lc : UP φ}, 0 ≤ Lc →
    (∀ x y, 0 ≤ ρ x y) → (∀ x y, HausdorffLeR (F x).carrier (F y).carrier (Lc * ρ x y)) →
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    (∀ k : Fin m, DFn L A (fun x => selectorR θ (F x) k)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤ C_recR θ m * Lc * ρ x y) := by
  letI := internalSectionCompactness φ
  intro F hFam ρ Lc hL hρ hLip
  exact theorem_2_1_field_definable hF hm hθ0 hθ1 hFam hL hρ hLip

/-! ### Infinitesimal balls -/

variable {φ}

/-- The ultraproduct of the Euclidean balls of radii `ρ a`: the Euclidean ball of radius `ρ` in
`(ℝ^U)^m`. -/
def internalBall (m : ℕ) (ρ : α → ℝ) : Set (Fin m → UP φ) :=
  {x | ∑ k, x k ^ 2 ≤ ((ρ : UP φ)) ^ 2}

lemma lift_apply_lt_iff {β : Type*} (r s : α → β → ℝ) (k : β) :
    lift φ r k < lift φ s k ↔ ∀ᶠ a in (φ : Filter α), r a k < s a k :=
  Germ.coe_lt

lemma lift_mem_internalBall_iff {m : ℕ} (ρ : α → ℝ) (r : α → Fin m → ℝ) :
    lift φ r ∈ internalBall m ρ ↔ ∀ᶠ a in (φ : Filter α), ∑ k, r a k ^ 2 ≤ ρ a ^ 2 := by
  have hsum : ∑ k, lift φ r k ^ 2 = ((fun a => ∑ k, r a k ^ 2 : α → ℝ) : UP φ) := by
    have := map_sum (Germ.coeRingHom (φ : Filter α) : (α → ℝ) →+* UP φ)
      (fun k a => r a k ^ 2) Finset.univ
    simp only [Germ.coeRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [show (fun a => ∑ k, r a k ^ 2) = ∑ k, fun a => r a k ^ 2 from
      funext fun a => (Finset.sum_apply a Finset.univ (fun k a => r a k ^ 2)).symm, this]
    rfl
  have hρ : ((ρ : UP φ)) ^ 2 = ((fun a => ρ a ^ 2 : α → ℝ) : UP φ) := rfl
  show ∑ k, lift φ r k ^ 2 ≤ ((ρ : UP φ)) ^ 2 ↔ _
  rw [hsum, hρ]
  exact Germ.coe_le

/-- **Euclidean balls of any (for instance infinitesimal) radius are internal compact.** -/
theorem isInternalCompact_ball (m : ℕ) (ρ : α → ℝ) : IsInternalCompact φ (internalBall m ρ) := by
  refine ⟨fun a => {y | ∑ k, y k ^ 2 ≤ ρ a ^ 2}, fun a => ?_, lift_mem_internalBall_iff ρ⟩
  have hcl : IsClosed {y : Fin m → ℝ | ∑ k, y k ^ 2 ≤ ρ a ^ 2} :=
    isClosed_le (continuous_finset_sum _ fun k _ => (continuous_apply k).pow 2) continuous_const
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := -|ρ a|) (b := |ρ a|)).of_isClosed_subset
    hcl fun y hy k _ => ?_
  have hk : y k ^ 2 ≤ ρ a ^ 2 :=
    le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ k)) hy
  exact abs_le.mp (sq_le_sq.mp hk)

lemma convex_internalBall (m : ℕ) (ρ : α → ℝ) : Convex (UP φ) (internalBall (φ := φ) m ρ) := by
  have h : internalBall (φ := φ) m ρ = {x | ∑ k, x k ^ 2 ≤ ((ρ : UP φ)) ^ 2} := rfl
  rw [h]
  have hc : ConvexOn (UP φ) univ (fun x : Fin m → UP φ => ∑ k, x k ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have ht' : t = 1 - s := by linarith
    subst ht'
    nlinarith [sq_nonneg (x k - y k), mul_nonneg hs ht]
  simpa using hc.convex_le ((ρ : UP φ) ^ 2)

/-- The ball as a `DCC` (it contains `0`). -/
noncomputable def ballDCC (m : ℕ) (ρ : α → ℝ) :
    @DCC (UP φ) _ (internalSectionCompactness φ) m :=
  internalDCC φ (internalBall m ρ) (isInternalCompact_ball m ρ)
    ⟨0, by simp only [internalBall, mem_setOf_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]; exact sq_nonneg _⟩
    (convex_internalBall m ρ)

open Hyperreal in
/-- **The ball of infinitesimal radius `ε` in `ℝ*^m`** is internal compact, and its radius is the
infinitesimal `ε`. The selector theorems above apply to it. -/
theorem hyperreal_infinitesimal_ball (m : ℕ) :
    IsInternalCompact (hyperfilter ℕ) (internalBall (φ := hyperfilter ℕ) m fun n => (n : ℝ)⁻¹) ∧
    (((fun n : ℕ => (n : ℝ)⁻¹ : ℕ → ℝ) : UP (hyperfilter ℕ)) : ℝ*) = ε ∧ Infinitesimal ε :=
  ⟨isInternalCompact_ball m _, rfl, infinitesimal_epsilon⟩

end Ultrapower
end OMinimal
end DefinableSelector
