import DefinableSelector.RealDefinability
import DefinableSelector.FrameAlignedTheorem4

/-!
# Theorem 4 is definable

`FrameAligned.frameAlignedSelector` (Theorem 4: membership and the `34√m` Lipschitz bound on the
frame-aligned class, `theorem_4_frame_aligned_mem`, `theorem_4_frame_aligned_lipschitz_34`) is
built from

* the sorting permutation of the coordinate half-widths (`sortedOrder`),
* octave cut weights of consecutive sorted half-widths (`cutWeight`, `octaveChi`),
* at each leaf, iterated slicing along rank blocks at the design point of the projected block
  (`sliceBlocks`, rational designs `chosenDesign`), then the coordinate midpoint,
* a binary decision tree combining the leaves (`PolynomialCore.evalTree`).

Every constant in it is rational (design directions and weights) or natural (thresholds,
`J`, `2^r`). This module proves that for every language `L` on `ℝ` in which `+`, `·` and `≤`
are `A`-definable (`RealDefinability.FieldDef`), and every family `F` of compact convex bodies
whose total set is `A`-definable (`DFamC`), each coordinate of `t ↦ frameAlignedSelector (F t)`
has an `A`-definable graph (`frameAlignedSelector_dfn`). With `A = ∅` and the language of rings
this is `0`-definability in the semialgebraic structure (`theorem_4_semialgebraic`).

The closure lemmas for families (`dfn_sSup_image`, `dfamC_slice`, `dfamC_sliceBlocks`,
`dpred_sortedOrder_eq`, `dfn_sortedHalfWidth`) apply to any selector built from these
operations.
-/

open Set Finset FirstOrder FirstOrder.Language

namespace DefinableSelector
namespace FrameAlignedDefinable

open RealDefinability EuclideanGeometry RationalDesigns FixedFlagComposite FrameAligned

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

variable (L A) in
/-- A family of compact convex bodies whose total set `{(t, x) | x ∈ F t}` is `A`-definable. -/
def DFamC {p m : ℕ} (F : (Fin p → ℝ) → CompactConvex m) : Prop :=
  DPred L A (fun v : Fin p ⊕ Fin m → ℝ => (v ∘ Sum.inr) ∈ (F (v ∘ Sum.inl)).carrier)

/-! ### Generic closure lemmas -/

section Generic

variable {α : Type}

lemma dpred_const_prop (P : Prop) : DPred L A (fun _ : α → ℝ => P) := by
  by_cases h : P
  · exact (dpred_true (L := L) (A := A)).congr fun _ => by simp [h]
  · exact (dpred_true (L := L) (A := A)).not.congr fun _ => by simp [h]

lemma DFn.ite {P : (α → ℝ) → Prop} [∀ v, Decidable (P v)] (hP : DPred L A P)
    {f g : (α → ℝ) → ℝ} (hf : DFn L A f) (hg : DFn L A g) :
    DFn L A (fun v => if P v then f v else g v) := by
  refine (((hP.comp some).and hf).or ((hP.comp some).not.and hg)).congr fun u => ?_
  show _ ↔ (if P (fun a => u (some a)) then _ else _) = _
  by_cases h : P (fun a => u (some a))
  · simp only [Function.comp_def, h, true_and, not_true_eq_false, false_and, or_false, if_true]
  · simp only [Function.comp_def, h, false_and, not_false_eq_true, true_and, false_or, if_false]

variable (hF : FieldDef L A)
include hF

lemma DFn.sum [Finite α] {ι : Type*} (s : Finset ι) {f : ι → (α → ℝ) → ℝ}
    (h : ∀ i ∈ s, DFn L A (f i)) : DFn L A (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (dfn_zero hF).congr fun _ => by simp
  | @insert a s ha ih =>
      refine (DFn.add hF (h a (mem_insert_self a s))
        (ih fun i hi => h i (mem_insert_of_mem hi))).congr fun v => ?_
      rw [Finset.sum_insert ha]

lemma DFn.min [Finite α] {f g : (α → ℝ) → ℝ} (hf : DFn L A f) (hg : DFn L A g) :
    DFn L A (fun v => min (f v) (g v)) :=
  (DFn.sub hF (DFn.add hF hf hg) (DFn.max hF hf hg)).congr fun v => by
    linarith [min_add_max (f v) (g v)]

lemma dpred_le_fn [Finite α] {f g : (α → ℝ) → ℝ} (hf : DFn L A f) (hg : DFn L A g) :
    DPred L A (fun v => f v ≤ g v) :=
  (DPred.subst₂ (dpred_le hF 0 1) hf hg).congr fun _ => by simp

omit hF in
lemma dpred_eq_fn [Finite α] {f g : (α → ℝ) → ℝ} (hf : DFn L A f) (hg : DFn L A g) :
    DPred L A (fun v => f v = g v) :=
  (DPred.subst₂ (dpred_eq 0 1) hf hg).congr fun _ => by simp

/-- `x ↦ ⟨x, u⟩` for a rational vector `u`. -/
lemma dfn_dot_rat {k : ℕ} (u : Fin k → ℚ) :
    DFn L A (fun x : Fin k → ℝ => dot x (fun i => (u i : ℝ))) := by
  unfold dot
  exact DFn.sum hF _ fun i _ => DFn.mul hF (dfn_var i) (dfn_ratCast hF (u i))

end Generic

/-! ### Families -/

section Family

variable {p m : ℕ} {F : (Fin p → ℝ) → CompactConvex m}

/-- Membership with the parameter read from the `some` coordinates. -/
lemma dfamC_mem (hFam : DFamC L A F) :
    DPred L A (fun w : Option (Fin p) ⊕ Fin m → ℝ =>
      (w ∘ Sum.inr) ∈ (F (fun a => w (Sum.inl (some a)))).carrier) :=
  (DPred.comp hFam (Sum.map some id)).congr fun _ => Iff.rfl

variable (hF : FieldDef L A)
include hF

/-- **The maximum of a definable continuous function over a definable family.** -/
theorem dfn_sSup_image (hFam : DFamC L A F) {g : (Fin m → ℝ) → ℝ} (hg : DFn L A g)
    (hgc : Continuous g) : DFn L A (fun t => sSup (g '' (F t).carrier)) := by
  have hM := dfamC_mem hFam
  have hG : DPred L A (fun w : Option (Fin p) ⊕ Fin m → ℝ =>
      g (w ∘ Sum.inr) = w (Sum.inl none)) :=
    dpred_eq_fn (hg.comp_vars Sum.inr) (dfn_var (Sum.inl none))
  have hLe : DPred L A (fun w : Option (Fin p) ⊕ Fin m → ℝ =>
      g (w ∘ Sum.inr) ≤ w (Sum.inl none)) :=
    dpred_le_fn hF (hg.comp_vars Sum.inr) (dfn_var (Sum.inl none))
  refine ((hM.and hG).exists.and (hM.imp hLe).forall).congr fun u => ?_
  simp only [Sum.elim_comp_inr, Sum.elim_inl]
  set K := F (fun a => u (some a))
  obtain ⟨x₀, hx₀, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty hgc.continuousOn
  have hsup : sSup (g '' K.carrier) = g x₀ :=
    IsGreatest.csSup_eq ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [hsup]
  constructor
  · rintro ⟨⟨x, hx, hgx⟩, hall⟩
    apply le_antisymm
    · exact hall x₀ hx₀
    · rw [← hgx]; exact hmax hx
  · intro h
    exact ⟨⟨x₀, hx₀, h⟩, fun x hx => h ▸ hmax hx⟩

/-- The minimum, likewise. -/
theorem dfn_sInf_image (hFam : DFamC L A F) {g : (Fin m → ℝ) → ℝ} (hg : DFn L A g)
    (hgc : Continuous g) : DFn L A (fun t => sInf (g '' (F t).carrier)) := by
  have hM := dfamC_mem hFam
  have hG : DPred L A (fun w : Option (Fin p) ⊕ Fin m → ℝ =>
      g (w ∘ Sum.inr) = w (Sum.inl none)) :=
    dpred_eq_fn (hg.comp_vars Sum.inr) (dfn_var (Sum.inl none))
  have hLe : DPred L A (fun w : Option (Fin p) ⊕ Fin m → ℝ =>
      w (Sum.inl none) ≤ g (w ∘ Sum.inr)) :=
    dpred_le_fn hF (dfn_var (Sum.inl none)) (hg.comp_vars Sum.inr)
  refine ((hM.and hG).exists.and (hM.imp hLe).forall).congr fun u => ?_
  simp only [Sum.elim_comp_inr, Sum.elim_inl]
  set K := F (fun a => u (some a))
  obtain ⟨x₀, hx₀, hmin⟩ := K.isCompact.exists_isMinOn K.nonempty hgc.continuousOn
  have hinf : sInf (g '' K.carrier) = g x₀ :=
    IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  rw [hinf]
  constructor
  · rintro ⟨⟨x, hx, hgx⟩, hall⟩
    apply le_antisymm
    · rw [← hgx]; exact hmin hx
    · exact hall x₀ hx₀
  · intro h
    exact ⟨⟨x₀, hx₀, h⟩, fun x hx => h ▸ hmin hx⟩

theorem dfn_coordMin (hFam : DFamC L A F) (i : Fin m) : DFn L A (fun t => coordMin (F t) i) :=
  dfn_sInf_image hF hFam (dfn_var i) (continuous_apply i)

theorem dfn_coordMax (hFam : DFamC L A F) (i : Fin m) : DFn L A (fun t => coordMax (F t) i) :=
  dfn_sSup_image hF hFam (dfn_var i) (continuous_apply i)

theorem dfn_coordMid (hFam : DFamC L A F) (i : Fin m) : DFn L A (fun t => coordMid (F t) i) :=
  (DFn.div hF (DFn.add hF (dfn_coordMin hF hFam i) (dfn_coordMax hF hFam i))
    (dfn_natCast hF 2)).congr fun _ => by unfold coordMid; push_cast; rfl

theorem dfn_halfWidth (hFam : DFamC L A F) (i : Fin m) :
    DFn L A (fun t => halfWidth (F t) i) :=
  (DFn.div hF (DFn.sub hF (dfn_coordMax hF hFam i) (dfn_coordMin hF hFam i))
    (dfn_natCast hF 2)).congr fun _ => by unfold halfWidth coordWidth; push_cast; rfl

/-- The support value of a coordinate projection in a rational direction. -/
theorem dfn_supp_projCC (hFam : DFamC L A F) (B : Finset (Fin m)) (u : Fin B.card → ℚ) :
    DFn L A (fun t => supp (projCC B (F t)) (fun i => (u i : ℝ))) := by
  have hg : DFn L A (fun x : Fin m → ℝ => dot (projVec B x) (fun i => (u i : ℝ))) :=
    (dfn_dot_rat hF u).comp_vars (B.orderEmbOfFin rfl)
  refine (dfn_sSup_image hF hFam hg
    ((continuous_dot_left _).comp (continuous_projVec B))).congr fun t => ?_
  unfold supp projCC
  rw [Set.image_image]

/-- The design point of a coordinate projection. -/
theorem dfn_eval_projCC {η : ℝ} (hFam : DFamC L A F) (B : Finset (Fin m))
    (D : RationalDesign B.card η) (j : Fin B.card) :
    DFn L A (fun t => D.eval (projCC B (F t)) j) := by
  refine (DFn.sum hF Finset.univ fun i _ => DFn.mul hF (DFn.mul hF (dfn_ratCast hF (D.w i))
    (dfn_supp_projCC hF hFam B (D.u i))) (dfn_ratCast hF (D.u i j))).congr fun t => ?_
  rw [D.eval_apply]
  rfl

omit hF in
open Classical in
/-- **Slicing a definable family along a block at a definable point.** -/
theorem dfamC_slice (hFam : DFamC L A F) (B : Finset (Fin m))
    {b : (Fin p → ℝ) → Fin B.card → ℝ} (hb : ∀ j, DFn L A (fun t => b t j)) :
    DPred L A (fun t => (((F t).carrier ∩ {x | projVec B x = b t}).Nonempty)) ∧
    DFamC L A (fun t => if hne : ((F t).carrier ∩ {x | projVec B x = b t}).Nonempty then
      sliceCC B (b t) (F t) hne else F t) := by
  classical
  have hEq : DPred L A (fun v : Fin p ⊕ Fin m → ℝ => ∀ j, v (Sum.inr (B.orderEmbOfFin rfl j)) =
      b (v ∘ Sum.inl) j) :=
    DPred.forall_fin fun j => dpred_eq_fn (dfn_var _) ((hb j).comp_vars Sum.inl)
  have hEqv : ∀ v : Fin p ⊕ Fin m → ℝ, (∀ j, v (Sum.inr (B.orderEmbOfFin rfl j)) =
      b (v ∘ Sum.inl) j) ↔ projVec B (v ∘ Sum.inr) = b (v ∘ Sum.inl) := fun v =>
    ⟨fun h => funext h, fun h j => congrFun h j⟩
  have hN : DPred L A (fun t => (((F t).carrier ∩ {x | projVec B x = b t}).Nonempty)) := by
    refine (hFam.and hEq).exists.congr fun t => ?_
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · rintro ⟨x, hx, hxe⟩
      exact ⟨x, hx, (hEqv (Sum.elim t x)).mp (by simpa using hxe)⟩
    · rintro ⟨x, hx, hxe⟩
      exact ⟨x, hx, fun j => by simpa using congrFun hxe j⟩
  refine ⟨hN, ?_⟩
  refine (((hN.comp Sum.inl).and (hFam.and hEq)).or ((hN.comp Sum.inl).not.and hFam)).congr
    fun v => ?_
  beta_reduce
  rw [hEqv]
  split_ifs with hne
  · simp only [hne, true_and, not_true_eq_false, false_and, or_false]
    exact Iff.rfl
  · simp only [hne, false_and, not_false_eq_true, true_and, false_or]

end Family

/-! ### Iterated slicing and the fixed-flag selector -/

section Slices

variable (hF : FieldDef L A)
include hF

omit [L.Structure ℝ] hF in
open Classical in
lemma sliceBlocks_cons {m : ℕ} {η : ℝ} (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    (B : Finset (Fin m)) (rest : List (Finset (Fin m))) (K : CompactConvex m) (hB : 1 ≤ B.card) :
    sliceBlocks D (B :: rest) K =
      if hne : (K.carrier ∩ {x | projVec B x = (D B.card hB).eval (projCC B K)}).Nonempty then
        sliceBlocks D rest (sliceCC B ((D B.card hB).eval (projCC B K)) K hne) else K := by
  rw [sliceBlocks, dif_pos hB]

omit hF in
lemma sliceBlocks_cons_neg {m : ℕ} {η : ℝ} (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    (B : Finset (Fin m)) (rest : List (Finset (Fin m))) (K : CompactConvex m) (hB : ¬ 1 ≤ B.card) :
    sliceBlocks D (B :: rest) K = sliceBlocks D rest K := by
  rw [sliceBlocks, dif_neg hB]

/-- **Iterated block slicing preserves definable families.** -/
theorem dfamC_sliceBlocks {m : ℕ} {η : ℝ} (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η) :
    ∀ (blocks : List (Finset (Fin m))) {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m},
      DFamC L A F → DFamC L A (fun t => sliceBlocks D blocks (F t))
  | [], _, F, hFam => hFam
  | B :: rest, p, F, hFam => by
    classical
    by_cases hB : 1 ≤ B.card
    · have hb : ∀ j, DFn L A (fun t => (D B.card hB).eval (projCC B (F t)) j) := fun j =>
        dfn_eval_projCC hF hFam B (D B.card hB) j
      obtain ⟨hN, hG⟩ := dfamC_slice hFam B hb
      have hH := dfamC_sliceBlocks D rest hG
      refine (((hN.comp Sum.inl).and hH).or ((hN.comp Sum.inl).not.and hFam)).congr fun v => ?_
      show _ ↔ (v ∘ Sum.inr) ∈ (sliceBlocks D (B :: rest) (F (v ∘ Sum.inl))).carrier
      rw [sliceBlocks_cons D B rest _ hB]
      beta_reduce
      split_ifs with hne
      · simp only [hne, true_and, not_true_eq_false, false_and, or_false]
      · simp only [hne, false_and, not_false_eq_true, true_and, false_or]
    · refine (dfamC_sliceBlocks D rest hFam).congr fun v => ?_
      dsimp only
      rw [sliceBlocks_cons_neg D B rest _ hB]

/-- The fixed-flag composite selector of a definable family, for fixed blocks. -/
theorem dfn_fixedFlagSelector {m p : ℕ} {η : ℝ} (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    (blocks : List (Finset (Fin m))) {F : (Fin p → ℝ) → CompactConvex m} (hFam : DFamC L A F)
    (i : Fin m) : DFn L A (fun t => fixedFlagSelector D blocks (F t) i) :=
  dfn_coordMid hF (dfamC_sliceBlocks hF D blocks hFam) i

end Slices

/-! ### Sorting -/

section Sorting

variable {p m : ℕ} {F : (Fin p → ℝ) → CompactConvex m} (hF : FieldDef L A)
include hF

/-- **The sorting permutation is piecewise constant on definable pieces.** -/
theorem dpred_sortedOrder_eq (hFam : DFamC L A F) (σ : Equiv.Perm (Fin m)) :
    DPred L A (fun t => sortedOrder (F t) = σ) := by
  have hw : ∀ i, DFn L A (fun t => -halfWidth (F t) i) := fun i =>
    (DFn.sub hF (dfn_zero hF) (dfn_halfWidth hF hFam i)).congr fun _ => by ring
  have h1 : DPred L A (fun t => ∀ i j : Fin m, i ≤ j →
      -halfWidth (F t) (σ i) ≤ -halfWidth (F t) (σ j)) :=
    DPred.forall_fin fun i => DPred.forall_fin fun j =>
      (dpred_const_prop (i ≤ j)).imp (dpred_le_fn hF (hw (σ i)) (hw (σ j)))
  have h2 : DPred L A (fun t => ∀ i j : Fin m, i < j →
      -halfWidth (F t) (σ i) = -halfWidth (F t) (σ j) → σ i < σ j) :=
    DPred.forall_fin fun i => DPred.forall_fin fun j =>
      (dpred_const_prop (i < j)).imp ((dpred_eq_fn (hw (σ i)) (hw (σ j))).imp
        (dpred_const_prop (σ i < σ j)))
  refine (h1.and h2).congr fun t => ?_
  unfold sortedOrder
  rw [eq_comm, Tuple.eq_sort_iff]
  rfl

theorem dfn_sortedHalfWidth (hFam : DFamC L A F) (r : Fin m) :
    DFn L A (fun t => sortedHalfWidth (F t) r) := by
  classical
  refine (DFn.sum hF Finset.univ (f := fun σ t => if sortedOrder (F t) = σ then
    halfWidth (F t) (σ r) else 0) fun σ _ => DFn.ite (dpred_sortedOrder_eq hF hFam σ)
      (dfn_halfWidth hF hFam (σ r)) (dfn_zero hF)).congr fun t => ?_
  rw [Finset.sum_ite_eq Finset.univ (sortedOrder (F t))
    (fun σ => halfWidth (F t) (σ r)), if_pos (Finset.mem_univ _)]
  rfl

end Sorting

/-! ### The selector -/

section Selector

variable {p m : ℕ} {F : (Fin p → ℝ) → CompactConvex m} (hF : FieldDef L A)
include hF

theorem dfn_octaveChi {α : Type} [Finite α] (Aq : ℕ) (J : ℕ) {hi lo : (α → ℝ) → ℝ}
    (hhi : DFn L A hi) (hlo : DFn L A lo) :
    DFn L A (fun v => PolynomialCore.octaveChi (Aq : ℝ) J (hi v) (lo v)) := by
  classical
  have hterm : ∀ r ∈ Finset.range J, DFn L A (fun v => (1 / (J : ℝ)) *
      min 1 (max 0 (((hi v / lo v) - (Aq : ℝ) * (2 : ℝ) ^ r) / ((Aq : ℝ) * (2 : ℝ) ^ r)))) := by
    intro r _
    have hc : DFn L A (fun _ : α → ℝ => (Aq : ℝ) * (2 : ℝ) ^ r) :=
      (dfn_natCast hF (Aq * 2 ^ r)).congr fun _ => by push_cast; ring
    exact DFn.mul hF (DFn.div hF (dfn_one hF) (dfn_natCast hF J))
      (DFn.min hF (dfn_one hF) (DFn.max hF (dfn_zero hF)
        (DFn.div hF (DFn.sub hF (DFn.div hF hhi hlo) hc) hc)))
  exact (DFn.ite (dpred_le_fn hF hlo (dfn_zero hF)) (dfn_one hF) (DFn.sum hF _ hterm)).congr
    fun v => by unfold PolynomialCore.octaveChi; rfl

theorem dfn_cutWeight (hm : 2 ≤ m) (Λ : ℝ) (hFam : DFamC L A F) (uu : List Bool) :
    DFn L A (fun t => cutWeight m hm Λ uu (F t)) := by
  unfold cutWeight
  by_cases hu : uu.length + 1 < m
  · simp only [dif_pos hu]
    exact dfn_octaveChi hF _ _ (dfn_sortedHalfWidth hF hFam _) (dfn_sortedHalfWidth hF hFam _)
  · simp only [dif_neg hu]
    exact dfn_zero hF

/-- The rank block of a permutation. -/
def rankBlockOf (σ : Equiv.Perm (Fin m)) (I : ℕ × ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun r : Fin m => I.1 ≤ r.val ∧ r.val < I.2).image σ

theorem dfn_leafSelector (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hFam : DFamC L A F)
    (C : List Bool) (i : Fin m) :
    DFn L A (fun t => leafSelector m hm Λ hΛ C (F t) i) := by
  classical
  refine (DFn.sum hF Finset.univ (f := fun σ t => if sortedOrder (F t) = σ then
    fixedFlagSelector (chosenDesign m hm Λ hΛ) ((leafIntervals m C).map (rankBlockOf σ)) (F t) i
    else 0) fun σ _ => DFn.ite (dpred_sortedOrder_eq hF hFam σ)
      (dfn_fixedFlagSelector hF _ _ hFam i) (dfn_zero hF)).congr fun t => ?_
  rw [Finset.sum_ite_eq Finset.univ (sortedOrder (F t)), if_pos (Finset.mem_univ _)]
  rfl

theorem dfn_evalTree (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hFam : DFamC L A F) (i : Fin m) :
    ∀ (rem : ℕ) (uu : List Bool), DFn L A (fun t =>
      PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) rem uu (F t) i)
  | 0, uu => (dfn_leafSelector hF hm hΛ hFam uu i).congr fun _ => by
      rw [PolynomialCore.evalTree]
  | rem + 1, uu => by
      refine (DFn.add hF (DFn.mul hF (dfn_cutWeight hF hm Λ hFam uu)
        (dfn_evalTree hm hΛ hFam i rem (true :: uu)))
        (DFn.mul hF (DFn.sub hF (dfn_one hF) (dfn_cutWeight hF hm Λ hFam uu))
          (dfn_evalTree hm hΛ hFam i rem (false :: uu)))).congr fun t => ?_
      rw [PolynomialCore.evalTree]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The Theorem 4 selector is definable.** For every definable family of compact convex bodies,
every coordinate of `t ↦ frameAlignedSelector (F t)` has an `A`-definable graph. -/
theorem frameAlignedSelector_dfn (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hFam : DFamC L A F)
    (i : Fin m) : DFn L A (fun t => frameAlignedSelector m hm Λ hΛ (F t) i) :=
  dfn_evalTree hF hm hΛ hFam i (m - 1) []

/-- **Theorem 4, complete over every first-order expansion of the real field.** For an
`A`-definable family `F` of compact convex bodies of `ℝ^m`, the selector `t ↦ s(F t)` has
`A`-definable coordinates, lies in `F t` whenever `F t` is in the frame-aligned class, and is
`34√m`-Lipschitz between members of that class. -/
theorem theorem_4_definable (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hFam : DFamC L A F) :
    (∀ i : Fin m, DFn L A (fun t => frameAlignedSelector m hm Λ hΛ (F t) i)) ∧
    (∀ t, InBoxClass m Λ (F t) → frameAlignedSelector m hm Λ hΛ (F t) ∈ (F t).carrier) ∧
    (∀ s t {δ : ℝ}, 0 ≤ δ → InBoxClass m Λ (F s) → InBoxClass m Λ (F t) →
      EucHausdorffLe (F s) (F t) δ →
      eucNorm (frameAlignedSelector m hm Λ hΛ (F s) - frameAlignedSelector m hm Λ hΛ (F t)) ≤
        (34 * Real.sqrt m) * δ) :=
  ⟨frameAlignedSelector_dfn hF hm hΛ hFam, fun _ ht => theorem_4_frame_aligned_mem hm hΛ ht,
    fun _ _ _ hδ hs ht hH => theorem_4_frame_aligned_lipschitz_34 hm hΛ hδ hs ht hH⟩

end Selector

/-- **The semialgebraic case:** with the language of rings and no parameters, the Theorem 4
selector of a ∅-definable family is ∅-definable. -/
theorem theorem_4_semialgebraic {p m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {F : (Fin p → ℝ) → CompactConvex m} (hFam : @DFamC Language.ring ringStr ∅ p m F)
    (i : Fin m) :
    @DFn ℝ Language.ring ringStr ∅ _ (fun t => frameAlignedSelector m hm Λ hΛ (F t) i) :=
  @frameAlignedSelector_dfn Language.ring ringStr ∅ p m F fieldDef_ring hm Λ hΛ hFam i

end FrameAlignedDefinable
end DefinableSelector
