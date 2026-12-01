import DefinableSelector.Nonvacuity
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# First-order definability over an ordered field: a genuine instance of Layer 2

`OMinimal.OMinimalDefinability` lists closure rules for "definable" scalar functions and
families, and `OMinimal.theorem_2_1_ominimal` proves the `r02` selector definable relative to
them. Until now the only instance was `Nonvacuity.trivialDefinability` (every predicate `True`).
This module gives the intended instance over any linearly ordered field `R`, with Mathlib's
first-order definability `Set.Definable A L`:

* `L` is any first-order language with an `L`-structure on `R` in which addition,
  multiplication and the order are definable over a parameter set `A` (`FieldDef L A`). Over
  `ℝ` this covers every expansion of the real field, for instance the semialgebraic structure
  (`fieldDef_ring`: the language of rings, `A = ∅`) and anything obtained from it by adding
  symbols (`fieldDef_of_expansion`).
* A scalar function `f : R^p → R` is definable when its graph is (`DFn`), and a family
  `F : R^p → DCC R m` when its total set `{(t, x) | x ∈ F t}` is (`DFam`).
* `fieldDefinability` (and its `ℝ` case `realDefinability`): these satisfy every rule of `OMinimalDefinability`. The proofs build a
  small calculus: Boolean operations, `∃`/`∀` over finitely many real variables, substitution of
  definable functions (`DPred.subst`, `DFn.comp`), rational constants, field operations, `max`,
  case split on zero, coordinate extrema of definable families, and central sections.

`theorem_2_1_field_definable`: for every admissible class on `R`, every such `L, A` and every
`A`-definable family in `R^m` with a Hausdorff–Lipschitz parametrization, `t ↦ s_m^{(θ)}(F t)` selects,
is `A`-definable (its graph is, `selector_graph_definable`), and is Lipschitz with the `r02`
constant. No parameters beyond `A` are used. `theorem_2_1_real_definable` is the case of compact
sets over `ℝ`, where o-minimality is not needed; `PolytopeDefinable` uses the polytope class over
every ordered field.
-/

open Set FirstOrder FirstOrder.Language FirstOrder.Ring

namespace DefinableSelector
set_option linter.unusedSectionVars false

namespace RealDefinability

open OMinimal

universe u v

variable {R : Type*} [LinearOrderedField R] {L : FirstOrder.Language.{u, v}} [L.Structure R]
  {A : Set R}

variable (L A) in
/-- Addition, multiplication and the order of `R` are `A`-definable in `L`. -/
structure FieldDef : Prop where
  add : A.Definable L {v : Fin 3 → R | v 0 + v 1 = v 2}
  mul : A.Definable L {v : Fin 3 → R | v 0 * v 1 = v 2}
  le : A.Definable L {v : Fin 2 → R | v 0 ≤ v 1}

variable (L A) in
/-- An `A`-definable predicate on `R^α`. -/
def DPred {α : Type} (P : (α → R) → Prop) : Prop := A.Definable L {v | P v}

variable (L A) in
/-- An `A`-definable function `R^α → R`: its graph, with the value in coordinate `none`. -/
def DFn {α : Type} (f : (α → R) → R) : Prop :=
  DPred L A (fun v : Option α → R => f (fun a => v (some a)) = v none)

/-! ### Predicates -/

section Pred

variable {α β : Type}

lemma DPred.congr {P Q : (α → R) → Prop} (h : DPred L A P) (hPQ : ∀ v, P v ↔ Q v) :
    DPred L A Q := by
  have : {v | Q v} = {v | P v} := Set.ext fun v => (hPQ v).symm
  unfold DPred; rw [this]; exact h

lemma dpred_of_set {P : (α → R) → Prop} {s : Set (α → R)} (hs : A.Definable L s)
    (h : ∀ v, v ∈ s ↔ P v) : DPred L A P := by
  have : {v | P v} = s := Set.ext fun v => (h v).symm
  unfold DPred; rw [this]; exact hs

lemma DPred.and {P Q : (α → R) → Prop} (hP : DPred L A P) (hQ : DPred L A Q) :
    DPred L A (fun v => P v ∧ Q v) :=
  dpred_of_set (Definable.inter hP hQ) fun _ => Iff.rfl

lemma DPred.or {P Q : (α → R) → Prop} (hP : DPred L A P) (hQ : DPred L A Q) :
    DPred L A (fun v => P v ∨ Q v) :=
  dpred_of_set (Definable.union hP hQ) fun _ => Iff.rfl

lemma DPred.not {P : (α → R) → Prop} (hP : DPred L A P) : DPred L A (fun v => ¬ P v) :=
  dpred_of_set (Definable.compl hP) fun _ => Iff.rfl

lemma DPred.imp {P Q : (α → R) → Prop} (hP : DPred L A P) (hQ : DPred L A Q) :
    DPred L A (fun v => P v → Q v) :=
  (hP.not.or hQ).congr fun _ => imp_iff_not_or.symm

/-- Renaming variables. -/
lemma DPred.comp {P : (α → R) → Prop} (h : DPred L A P) (e : α → β) :
    DPred L A (fun w : β → R => P (w ∘ e)) :=
  dpred_of_set (Definable.preimage_comp e h) fun _ => Iff.rfl

/-- Existential quantification over finitely many real variables. -/
lemma DPred.exists [Finite α] [Finite β] {P : (α ⊕ β → R) → Prop} (h : DPred L A P) :
    DPred L A (fun v : α → R => ∃ w : β → R, P (Sum.elim v w)) := by
  refine dpred_of_set (Definable.image_comp h (Sum.inl : α → α ⊕ β)) fun v => ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g ∘ Sum.inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]; exact hg
  · rintro ⟨w, hw⟩
    exact ⟨Sum.elim v w, hw, Sum.elim_comp_inl v w⟩

/-- Universal quantification over finitely many real variables. -/
lemma DPred.forall [Finite α] [Finite β] {P : (α ⊕ β → R) → Prop} (h : DPred L A P) :
    DPred L A (fun v : α → R => ∀ w : β → R, P (Sum.elim v w)) :=
  h.not.exists.not.congr fun _ => not_exists_not

/-- A finite conjunction. -/
lemma DPred.forall_fin {ι : Type} [Fintype ι] {P : ι → (α → R) → Prop}
    (h : ∀ i, DPred L A (P i)) : DPred L A (fun v => ∀ i, P i v) := by
  refine dpred_of_set (definable_finset_biInter (f := fun i => {v | P i v}) h Finset.univ)
    fun v => ?_
  simp

lemma dpred_eq (a b : α) : DPred L A (fun v : α → R => v a = v b) :=
  ⟨(Term.var a).equal (Term.var b), by ext v; simp⟩

lemma dpred_true : DPred L A (fun _ : α → R => True) :=
  dpred_of_set definable_univ fun _ => Iff.rfl

end Pred

/-! ### The field operations -/

section Field

variable {α : Type} (hF : FieldDef L A)
include hF

lemma dpred_add (a b c : α) : DPred L A (fun v : α → R => v a + v b = v c) :=
  dpred_of_set (Definable.preimage_comp ![a, b, c] hF.add) fun v => by simp

lemma dpred_mul (a b c : α) : DPred L A (fun v : α → R => v a * v b = v c) :=
  dpred_of_set (Definable.preimage_comp ![a, b, c] hF.mul) fun v => by simp

lemma dpred_le (a b : α) : DPred L A (fun v : α → R => v a ≤ v b) :=
  dpred_of_set (Definable.preimage_comp ![a, b] hF.le) fun v => by simp

lemma dpred_zero (a : α) : DPred L A (fun v : α → R => v a = 0) :=
  (dpred_add hF a a a).congr fun v => by constructor <;> intro h <;> linarith

lemma dpred_one (a : α) : DPred L A (fun v : α → R => v a = 1) := by
  refine ((dpred_mul hF a a a).and (dpred_zero hF a).not).congr fun v => ⟨?_, ?_⟩
  · rintro ⟨h1, h0⟩
    have : v a * v a = v a * 1 := by rw [h1, mul_one]
    exact mul_left_cancel₀ h0 this
  · intro h; rw [h]; norm_num

end Field

/-! ### Functions -/

section Fn

variable {α β : Type}

lemma DFn.congr {f g : (α → R) → R} (h : DFn L A f) (hfg : ∀ v, f v = g v) : DFn L A g := by
  have : f = g := funext hfg
  rwa [← this]

lemma dfn_var (a : α) : DFn L A (fun v : α → R => v a) := dpred_eq (some a) none

/-- Composing with a renaming of variables. -/
lemma DFn.comp_vars {f : (α → R) → R} (h : DFn L A f) (e : α → β) :
    DFn L A (fun w : β → R => f (w ∘ e)) :=
  (DPred.comp h (Option.map e)).congr fun _ => Iff.rfl

/-- **Substitution:** a definable predicate of definable functions is definable. -/
lemma DPred.subst [Finite α] [Fintype β] {Q : (β → R) → Prop} (hQ : DPred L A Q)
    {φ : β → (α → R) → R} (hφ : ∀ b, DFn L A (φ b)) :
    DPred L A (fun v : α → R => Q (fun b => φ b v)) := by
  have h1 : ∀ b, DPred L A (fun u : α ⊕ β → R => φ b (u ∘ Sum.inl) = u (Sum.inr b)) :=
    fun b => (DPred.comp (hφ b) (fun o : Option α => o.elim (Sum.inr b) Sum.inl)).congr
      fun _ => Iff.rfl
  have h2 : DPred L A (fun u : α ⊕ β → R =>
      (∀ b, φ b (u ∘ Sum.inl) = u (Sum.inr b)) ∧ Q (u ∘ Sum.inr)) :=
    (DPred.forall_fin h1).and (DPred.comp hQ Sum.inr)
  refine (DPred.exists h2).congr fun v => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr]
  constructor
  · rintro ⟨w, hw, hQw⟩
    have : w = fun b => φ b v := funext fun b => (hw b).symm
    rwa [this] at hQw
  · intro h; exact ⟨fun b => φ b v, fun b => rfl, h⟩

/-- **Composition** of definable functions. -/
lemma DFn.comp [Finite α] [Fintype β] {h : (β → R) → R} (hh : DFn L A h)
    {φ : β → (α → R) → R} (hφ : ∀ b, DFn L A (φ b)) :
    DFn L A (fun v => h (fun b => φ b v)) := by
  haveI : Fintype α := Fintype.ofFinite α
  have hψ : ∀ o : Option β, DFn L A
      (fun u : Option α → R => o.elim (u none) (fun b => φ b (fun a => u (some a)))) := by
    intro o
    cases o with
    | none => exact dfn_var none
    | some b => exact (hφ b).comp_vars some
  exact (DPred.subst hh hψ).congr fun _ => Iff.rfl

/-- A definable predicate of two definable functions. -/
lemma DPred.subst₂ [Finite α] {Q : (Fin 2 → R) → Prop} (hQ : DPred L A Q)
    {f g : (α → R) → R} (hf : DFn L A f) (hg : DFn L A g) :
    DPred L A (fun v => Q ![f v, g v]) := by
  refine (DPred.subst hQ (φ := ![f, g]) (fun b => ?_)).congr fun v => ?_
  · fin_cases b
    · exact hf
    · exact hg
  · have : (fun b => (![f, g] : Fin 2 → (α → R) → R) b v) = ![f v, g v] := by
      funext b; fin_cases b <;> rfl
    rw [this]

/-- A definable function of two definable functions. -/
lemma DFn.comp₂ [Finite α] {h : (Fin 2 → R) → R} (hh : DFn L A h)
    {f g : (α → R) → R} (hf : DFn L A f) (hg : DFn L A g) :
    DFn L A (fun v => h ![f v, g v]) := by
  refine (DFn.comp hh (φ := ![f, g]) (fun b => ?_)).congr fun v => ?_
  · fin_cases b
    · exact hf
    · exact hg
  · have : (fun b => (![f, g] : Fin 2 → (α → R) → R) b v) = ![f v, g v] := by
      funext b; fin_cases b <;> rfl
    rw [this]

/-- A definable function of three definable functions. -/
lemma DFn.comp₃ [Finite α] {h : (Fin 3 → R) → R} (hh : DFn L A h)
    {f g k : (α → R) → R} (hf : DFn L A f) (hg : DFn L A g) (hk : DFn L A k) :
    DFn L A (fun v => h ![f v, g v, k v]) := by
  refine (DFn.comp hh (φ := ![f, g, k]) (fun b => ?_)).congr fun v => ?_
  · fin_cases b
    · exact hf
    · exact hg
    · exact hk
  · have : (fun b => (![f, g, k] : Fin 3 → (α → R) → R) b v) = ![f v, g v, k v] := by
      funext b; fin_cases b <;> rfl
    rw [this]

variable (hF : FieldDef L A)
include hF

lemma dfn_zero : DFn L A (fun _ : α → R => 0) :=
  (dpred_zero hF (none : Option α)).congr fun _ => eq_comm

lemma dfn_one : DFn L A (fun _ : α → R => 1) :=
  (dpred_one hF (none : Option α)).congr fun _ => eq_comm

lemma dfn_add2 : DFn L A (fun w : Fin 2 → R => w 0 + w 1) := dpred_add hF (some 0) (some 1) none

lemma dfn_mul2 : DFn L A (fun w : Fin 2 → R => w 0 * w 1) := dpred_mul hF (some 0) (some 1) none

lemma dfn_sub2 : DFn L A (fun w : Fin 2 → R => w 0 - w 1) :=
  (dpred_add hF none (some 1) (some 0)).congr fun v => by
    show _ ↔ v (some 0) - v (some 1) = v none
    constructor <;> intro h <;> linarith

lemma dfn_div2 : DFn L A (fun w : Fin 2 → R => w 0 / w 1) := by
  refine (((dpred_zero hF (some 1)).and (dpred_zero hF none)).or
    ((dpred_zero hF (some 1)).not.and (dpred_mul hF none (some 1) (some 0)))).congr fun v => ?_
  by_cases hb : v (some 1) = 0
  · simp only [hb, div_zero, true_and, not_true_eq_false, false_and, or_false]
    exact eq_comm
  · simp only [hb, false_and, not_false_eq_true, true_and, false_or]
    rw [div_eq_iff hb]; exact eq_comm

lemma dfn_max2 : DFn L A (fun w : Fin 2 → R => max (w 0) (w 1)) := by
  refine (((dpred_le hF (some 0) (some 1)).and (dpred_eq (some 1) none)).or
    ((dpred_le hF (some 0) (some 1)).not.and (dpred_eq (some 0) none))).congr fun v => ?_
  by_cases hab : v (some 0) ≤ v (some 1)
  · simp only [hab, true_and, not_true_eq_false, false_and, or_false, max_eq_right hab]
  · simp only [hab, false_and, not_false_eq_true, true_and, false_or,
      max_eq_left (le_of_not_le hab)]

lemma dfn_ite3 : DFn L A (fun w : Fin 3 → R => if w 0 = 0 then w 1 else w 2) := by
  refine (((dpred_zero hF (some 0)).and (dpred_eq (some 1) none)).or
    ((dpred_zero hF (some 0)).not.and (dpred_eq (some 2) none))).congr fun v => ?_
  by_cases h0 : v (some 0) = 0
  · simp only [h0, true_and, not_true_eq_false, false_and, or_false, if_true]
  · simp only [h0, false_and, not_false_eq_true, true_and, false_or, if_false]

variable [Finite α] {f g k : (α → R) → R}

lemma DFn.add (hf : DFn L A f) (hg : DFn L A g) : DFn L A (fun v => f v + g v) :=
  (DFn.comp₂ (dfn_add2 hF) hf hg).congr fun _ => by simp

lemma DFn.sub (hf : DFn L A f) (hg : DFn L A g) : DFn L A (fun v => f v - g v) :=
  (DFn.comp₂ (dfn_sub2 hF) hf hg).congr fun _ => by simp

lemma DFn.mul (hf : DFn L A f) (hg : DFn L A g) : DFn L A (fun v => f v * g v) :=
  (DFn.comp₂ (dfn_mul2 hF) hf hg).congr fun _ => by simp

lemma DFn.div (hf : DFn L A f) (hg : DFn L A g) : DFn L A (fun v => f v / g v) :=
  (DFn.comp₂ (dfn_div2 hF) hf hg).congr fun _ => by simp

lemma DFn.max (hf : DFn L A f) (hg : DFn L A g) : DFn L A (fun v => max (f v) (g v)) :=
  (DFn.comp₂ (dfn_max2 hF) hf hg).congr fun _ => by simp

lemma DFn.ite_eq_zero (hk : DFn L A k) (hf : DFn L A f) (hg : DFn L A g) :
    DFn L A (fun v => if k v = 0 then f v else g v) :=
  (DFn.comp₃ (dfn_ite3 hF) hk hf hg).congr fun _ => by simp

lemma dfn_natCast (n : ℕ) : DFn L A (fun _ : α → R => (n : R)) := by
  induction n with
  | zero => exact (dfn_zero hF).congr fun _ => by simp
  | succ n ih => exact (DFn.add hF ih (dfn_one hF)).congr fun _ => by push_cast; ring

lemma dfn_intCast (z : ℤ) : DFn L A (fun _ : α → R => (z : R)) := by
  cases z with
  | ofNat n => exact (dfn_natCast hF n).congr fun _ => by simp
  | negSucc n =>
      exact (DFn.sub hF (dfn_zero hF) (dfn_natCast hF (n + 1))).congr fun _ => by
        rw [Int.cast_negSucc]; push_cast; ring

lemma dfn_ratCast (q : ℚ) : DFn L A (fun _ : α → R => (q : R)) :=
  (DFn.div hF (dfn_intCast hF q.num) (dfn_natCast hF q.den)).congr fun _ => by
    rw [Rat.cast_def]

end Fn

/-! ### Families of compact convex sets -/

section Family

variable [DefinableSectionCompactness R]

variable (L A) in
/-- An `A`-definable family of `DCC`s: the total set `{(t, x) | x ∈ F t}` is definable. -/
def DFam {p m : ℕ} (F : (Fin p → R) → DCC R m) : Prop :=
  DPred L A (fun v : Fin p ⊕ Fin m → R => (v ∘ Sum.inr) ∈ (F (v ∘ Sum.inl)).carrier)

variable {p m : ℕ} {F : (Fin p → R) → DCC R m}

/-- Membership in the family, with the parameter read from the `some` coordinates. -/
lemma dfam_mem (hFam : DFam L A F) :
    DPred L A (fun w : Option (Fin p) ⊕ Fin m → R =>
      (w ∘ Sum.inr) ∈ (F (fun a => w (Sum.inl (some a)))).carrier) :=
  (DPred.comp hFam (Sum.map some id)).congr fun _ => Iff.rfl

variable (hF : FieldDef L A)
include hF

theorem dfn_coordMin (hFam : DFam L A F) (i : Fin m) : DFn L A (fun t => (F t).coordMin i) := by
  have hM := dfam_mem hFam
  have hE : DPred L A (fun w : Option (Fin p) ⊕ Fin m → R =>
      w (Sum.inr i) = w (Sum.inl none)) := dpred_eq _ _
  have hLe : DPred L A (fun w : Option (Fin p) ⊕ Fin m → R =>
      w (Sum.inl none) ≤ w (Sum.inr i)) := dpred_le hF _ _
  refine ((hM.and hE).exists.and (hM.imp hLe).forall).congr fun u => ?_
  simp only [Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
  set K := F (fun a => u (some a))
  obtain ⟨y, hy, hyi⟩ := K.coordMin_attained i
  constructor
  · rintro ⟨⟨x, hx, hxi⟩, hall⟩
    apply le_antisymm
    · rw [← hxi]; exact K.coordMin_le i hx
    · have := hall y hy; rw [hyi] at this; exact this
  · intro h
    exact ⟨⟨y, hy, by rw [hyi, h]⟩, fun x hx => by rw [← h]; exact K.coordMin_le i hx⟩

theorem dfn_coordMax (hFam : DFam L A F) (i : Fin m) : DFn L A (fun t => (F t).coordMax i) := by
  have hM := dfam_mem hFam
  have hE : DPred L A (fun w : Option (Fin p) ⊕ Fin m → R =>
      w (Sum.inr i) = w (Sum.inl none)) := dpred_eq _ _
  have hLe : DPred L A (fun w : Option (Fin p) ⊕ Fin m → R =>
      w (Sum.inr i) ≤ w (Sum.inl none)) := dpred_le hF _ _
  refine ((hM.and hE).exists.and (hM.imp hLe).forall).congr fun u => ?_
  simp only [Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
  set K := F (fun a => u (some a))
  obtain ⟨y, hy, hyi⟩ := K.coordMax_attained i
  constructor
  · rintro ⟨⟨x, hx, hxi⟩, hall⟩
    apply le_antisymm
    · have := hall y hy; rw [hyi] at this; exact this
    · rw [← hxi]; exact K.le_coordMax i hx
  · intro h
    exact ⟨⟨y, hy, by rw [hyi, h]⟩, fun x hx => by rw [← h]; exact K.le_coordMax i hx⟩

theorem dfn_coordMid (hFam : DFam L A F) (i : Fin m) : DFn L A (fun t => coordMidR (F t) i) :=
  (DFn.div hF (DFn.add hF (dfn_coordMin hF hFam i) (dfn_coordMax hF hFam i))
    (dfn_natCast hF 2)).congr fun _ => by unfold coordMidR; push_cast; rfl

omit hF in
lemma mem_projSectionR_iff {n : ℕ} (K : DCC R (n + 1)) (i : Fin (n + 1)) (y : Fin n → R) :
    y ∈ projSectionR K i ↔ insertCoordR i (coordMidR K i) y ∈ K.carrier := by
  unfold projSectionR centralSectionR
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    have : insertCoordR i (coordMidR K i) (Fin.removeNth i x) = x := by
      rw [← hxi]; exact Fin.insertNth_self_removeNth i x
    rwa [this]
  · intro h
    exact ⟨_, ⟨h, by simp [insertCoordR]⟩, by simp [insertCoordR]⟩

theorem dfam_projSection {n : ℕ} {F : (Fin p → R) → DCC R (n + 1)} (hFam : DFam L A F)
    (i : Fin (n + 1)) :
    DFam L A (fun t => DefinableSectionCompactness.projSectionDCC (F t) i) := by
  -- variables `(t, y)` and one extra real `c`
  have hmid : DPred L A (fun w : (Fin p ⊕ Fin n) ⊕ Unit → R =>
      coordMidR (F (fun a => w (Sum.inl (Sum.inl a)))) i = w (Sum.inr ())) :=
    (DPred.comp (dfn_coordMid hF hFam i)
      (fun o : Option (Fin p) => o.elim (Sum.inr ()) (fun a => Sum.inl (Sum.inl a)))).congr
      fun _ => Iff.rfl
  have hmem : DPred L A (fun w : (Fin p ⊕ Fin n) ⊕ Unit → R =>
      insertCoordR i (w (Sum.inr ())) (fun j => w (Sum.inl (Sum.inr j))) ∈
        (F (fun a => w (Sum.inl (Sum.inl a)))).carrier) := by
    refine (DPred.comp hFam (Sum.elim (fun a => Sum.inl (Sum.inl a))
      (Fin.insertNth (α := fun _ => (Fin p ⊕ Fin n) ⊕ Unit) i (Sum.inr ())
        (fun j => Sum.inl (Sum.inr j))))).congr fun w => ?_
    have e1 : (w ∘ Sum.elim (fun a => Sum.inl (Sum.inl a))
        (Fin.insertNth (α := fun _ => (Fin p ⊕ Fin n) ⊕ Unit) i (Sum.inr ())
          (fun j => Sum.inl (Sum.inr j)))) ∘ Sum.inr =
        insertCoordR i (w (Sum.inr ())) (fun j => w (Sum.inl (Sum.inr j))) := by
      funext k
      refine Fin.succAboveCases i ?_ (fun j => ?_) k
      · simp [insertCoordR, Fin.insertNth_apply_same]
      · simp [insertCoordR, Fin.insertNth_apply_succAbove]
    rw [e1]
    rfl
  refine (hmid.and hmem).exists.congr fun v => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  show _ ↔ (fun j => v (Sum.inr j)) ∈ projSectionR (F fun a => v (Sum.inl a)) i
  rw [mem_projSectionR_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    rwa [← hc] at h
  · intro h
    exact ⟨fun _ => coordMidR (F fun a => v (Sum.inl a)) i, rfl, h⟩

end Family

/-! ### The instance and Theorem 2.1 over every ordered field with definable operations -/

section Instance

variable [DefinableSectionCompactness R]

/-- **The intended instance of the Layer 2 interface:** first-order definability in any language
in which the ordered-field operations of `R` are definable over `A`. -/
noncomputable def fieldDefinability (hF : FieldDef L A) (p : ℕ) :
    OMinimalDefinability R (Fin p → R) where
  DefScalar f := DFn L A f
  DefFamily F := DFam L A F
  defScalar_rat q := dfn_ratCast hF q
  defScalar_add hf hg := DFn.add hF hf hg
  defScalar_sub hf hg := DFn.sub hF hf hg
  defScalar_mul hf hg := DFn.mul hF hf hg
  defScalar_div hf hg := DFn.div hF hf hg
  defScalar_max hf hg := DFn.max hF hf hg
  defScalar_ite_eq_zero hh hf hg := DFn.ite_eq_zero hF hh hf hg
  defScalar_coordMin hFam i := dfn_coordMin hF hFam i
  defScalar_coordMax hFam i := dfn_coordMax hF hFam i
  defFamily_projSection hFam i := dfam_projSection hF hFam i

/-- **Theorem 2.1 over every ordered field with definable operations**, for every admissible
class (`DefinableSectionCompactness R`). For an `A`-definable family `F` of `DCC`s with a
Hausdorff–Lipschitz parametrization, `t ↦ s_m^{(θ)}(F t)` selects a point of each set, each of
its coordinates is `A`-definable, and it is Lipschitz with the constant `C_recR θ m`. -/
theorem theorem_2_1_field_definable (hF : FieldDef L A) {p m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1)
    {F : (Fin p → R) → DCC R m} (hFam : DFam L A F)
    {ρ : (Fin p → R) → (Fin p → R) → R} {Lc : R} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (F x).carrier (F y).carrier (Lc * ρ x y)) :
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    (∀ k : Fin m, DFn L A (fun x => selectorR θ (F x) k)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤ C_recR θ m * Lc * ρ x y) := by
  letI := fieldDefinability hF p
  exact theorem_2_1_ominimal hm hθ0 hθ1 hFam hL hρ hLip

/-- **The graph of the selector is definable:** `{(t, y) | y = s_m^{(θ)}(F t)}` is `A`-definable
in `R^p × R^m`. -/
theorem selector_graph_definable (hF : FieldDef L A) {p m : ℕ} (θ : ℚ)
    {F : (Fin p → R) → DCC R m} (hFam : DFam L A F) :
    DPred L A (fun v : Fin p ⊕ Fin m → R =>
      selectorR θ (F (v ∘ Sum.inl)) = v ∘ Sum.inr) := by
  have hk : ∀ k : Fin m, DFn L A (fun x => selectorR θ (F x) k) :=
    @selectorR_defFun R _ _ (Fin p → R) (fieldDefinability hF p) θ m F hFam
  have h1 : ∀ k : Fin m, DPred L A (fun v : Fin p ⊕ Fin m → R =>
      selectorR θ (F (v ∘ Sum.inl)) k = v (Sum.inr k)) := fun k =>
    (DPred.comp (hk k) (fun o : Option (Fin p) => o.elim (Sum.inr k) Sum.inl)).congr
      fun _ => Iff.rfl
  exact (DPred.forall_fin h1).congr fun v => by
    constructor
    · intro h; funext k; exact h k
    · intro h k; rw [h]; rfl

end Instance

/-- **The instance over `ℝ`**, with compact sets as the admissible class. -/
noncomputable def realDefinability {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}
    (hF : FieldDef L A) (p : ℕ) : OMinimalDefinability ℝ (Fin p → ℝ) :=
  fieldDefinability hF p

/-- **Theorem 2.1 over every first-order expansion of the real field.** -/
theorem theorem_2_1_real_definable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}
    (hF : FieldDef L A) {p m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : ℝ) < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {F : (Fin p → ℝ) → DCC ℝ m} (hFam : DFam L A F)
    {ρ : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {Lc : ℝ} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (F x).carrier (F y).carrier (Lc * ρ x y)) :
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    (∀ k : Fin m, DFn L A (fun x => selectorR θ (F x) k)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤ C_recR θ m * Lc * ρ x y) :=
  theorem_2_1_field_definable hF hm hθ0 hθ1 hFam hL hρ hLip

/-! ### Non-vacuity: the real field and its expansions -/

section Ring

/-- The language of rings with its standard structure on `ℝ`. -/
noncomputable abbrev ringStr : Language.ring.Structure ℝ := (compatibleRingOfRing ℝ).toStructure

/-- **The semialgebraic case:** in the language of rings, addition, multiplication and the
order of `ℝ` are definable without parameters (`x ≤ y ↔ ∃ z, y = x + z²`). -/
theorem fieldDef_ring : @FieldDef ℝ _ Language.ring ringStr ∅ := by
  letI : CompatibleRing ℝ := compatibleRingOfRing ℝ
  refine ⟨?_, ?_, ?_⟩
  · refine empty_definable_iff.mpr ⟨((Term.var 0 : Language.ring.Term (Fin 3)) + Term.var 1).equal
      (Term.var 2), ?_⟩
    ext v; simp
  · refine empty_definable_iff.mpr ⟨((Term.var 0 : Language.ring.Term (Fin 3)) * Term.var 1).equal
      (Term.var 2), ?_⟩
    ext v; simp
  · have h : (∅ : Set ℝ).Definable Language.ring {u : Fin 2 ⊕ Fin 1 → ℝ |
        u (Sum.inl 1) = u (Sum.inl 0) + u (Sum.inr 0) * u (Sum.inr 0)} := by
      refine empty_definable_iff.mpr ⟨(Term.var (Sum.inl 1) : Language.ring.Term (Fin 2 ⊕ Fin 1)).equal
        (Term.var (Sum.inl 0) + Term.var (Sum.inr 0) * Term.var (Sum.inr 0)), ?_⟩
      ext v; simp
    have h2 := DPred.exists (L := Language.ring) (A := ∅) (α := Fin 2) (β := Fin 1)
      (P := fun u => u (Sum.inl 1) = u (Sum.inl 0) + u (Sum.inr 0) * u (Sum.inr 0)) h
    refine dpred_of_set h2 fun v => ?_
    simp only [mem_setOf_eq, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨w, hw⟩; rw [hw]; nlinarith [mul_self_nonneg (w 0)]
    · intro hle
      refine ⟨fun _ => Real.sqrt (v 1 - v 0), ?_⟩
      rw [Real.mul_self_sqrt (by linarith)]; ring

/-- Definability passes to every expansion of a language. -/
theorem fieldDef_of_expansion {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {L' : FirstOrder.Language.{u, v}} [L'.Structure ℝ]
    {A : Set ℝ} (h : FieldDef L A) (φ : L →ᴸ L') [φ.IsExpansionOn ℝ] : FieldDef L' A :=
  ⟨h.add.map_expansion φ, h.mul.map_expansion φ, h.le.map_expansion φ⟩

/-- **Semialgebraic families have semialgebraic selectors.** For a family of compact convex
sets in `ℝ^m` whose total set is ∅-definable in the language of rings, with a
Hausdorff–Lipschitz parametrization, `t ↦ s_m^{(θ)}(F t)` selects, is ∅-definable in the
language of rings, and is Lipschitz. -/
theorem theorem_2_1_semialgebraic {p m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : ℝ) < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {F : (Fin p → ℝ) → DCC ℝ m} (hFam : @DFam ℝ _ Language.ring ringStr ∅ _ p m F)
    {ρ : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {Lc : ℝ} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (F x).carrier (F y).carrier (Lc * ρ x y)) :
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    (∀ k : Fin m, @DFn ℝ Language.ring ringStr ∅ _ (fun x => selectorR θ (F x) k)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤ C_recR θ m * Lc * ρ x y) :=
  @theorem_2_1_real_definable Language.ring ringStr ∅ fieldDef_ring p m hm θ hθ0 hθ1 F hFam ρ Lc
    hL hρ hLip

/-! ### A worked family: the moving box -/

/-- The box `∏ₖ [tₖ - 1, tₖ + 1]`. -/
noncomputable def movingBox {m : ℕ} (t : Fin m → ℝ) : CompactConvex m where
  carrier := Set.univ.pi fun k => Set.Icc (t k - 1) (t k + 1)
  nonempty := ⟨t, fun k _ => ⟨by linarith, by linarith⟩⟩
  isCompact := isCompact_univ_pi fun _ => isCompact_Icc
  convex := convex_pi fun _ _ => convex_Icc _ _

/-- The moving box is a semialgebraic family. -/
theorem movingBox_dfam (m : ℕ) :
    @DFam ℝ _ Language.ring ringStr ∅ _ m m (fun t => dccOfCompactConvex (movingBox t)) := by
  letI := ringStr
  have hF := fieldDef_ring
  have hk : ∀ k : Fin m, DPred Language.ring ∅ (fun v : Fin m ⊕ Fin m → ℝ =>
      v (Sum.inl k) - 1 ≤ v (Sum.inr k) ∧ v (Sum.inr k) ≤ v (Sum.inl k) + 1) := fun k =>
    (DPred.subst₂ (dpred_le hF 0 1) (DFn.sub hF (dfn_var (Sum.inl k)) (dfn_one hF))
      (dfn_var (Sum.inr k))).and
    (DPred.subst₂ (dpred_le hF 0 1) (dfn_var (Sum.inr k))
      (DFn.add hF (dfn_var (Sum.inl k)) (dfn_one hF)))
  refine (DPred.forall_fin hk).congr fun v => ?_
  show _ ↔ (fun k => v (Sum.inr k)) ∈ Set.univ.pi fun k => Set.Icc (v (Sum.inl k) - 1) (v (Sum.inl k) + 1)
  simp only [Set.mem_univ_pi, Set.mem_Icc]

/-- The moving box is `1`-Lipschitz for the `ℓ^∞` Hausdorff distance. -/
theorem movingBox_lip {m : ℕ} (x y : Fin m → ℝ) :
    HausdorffLeR (dccOfCompactConvex (movingBox x)).carrier
      (dccOfCompactConvex (movingBox y)).carrier (1 * infDistR x y) := by
  rw [one_mul]
  have key : ∀ x y : Fin m → ℝ, ∀ a ∈ (movingBox x).carrier,
      a + (y - x) ∈ (movingBox y).carrier ∧ infDistR a (a + (y - x)) ≤ infDistR x y := by
    intro x y a ha
    refine ⟨fun k _ => ?_, (infDistR_le_iff (infDistR_nonneg x y)).mpr fun k => ?_⟩
    · obtain ⟨h1, h2⟩ := ha k (Set.mem_univ k)
      simp only [Pi.add_apply, Pi.sub_apply]
      exact ⟨by linarith, by linarith⟩
    · simp only [Pi.add_apply, Pi.sub_apply]
      have := abs_sub_le_infDistR x y k
      rw [show a k - (a k + (y k - x k)) = x k - y k by ring]; exact this
  refine ⟨fun a ha => ⟨_, (key x y a ha).1, (key x y a ha).2⟩, fun b hb => ?_⟩
  refine ⟨_, (key y x b hb).1, ?_⟩
  rw [infDistR_comm x y]; exact (key y x b hb).2

/-- **Example.** On the moving box family, the `r02` selector is a semialgebraic
(∅-definable in the language of rings) Lipschitz selection. -/
theorem movingBox_selector {m : ℕ} (hm : 1 ≤ m) {θ : ℚ} (hθ0 : (0 : ℝ) < (θ : ℝ))
    (hθ1 : (θ : ℝ) < 1) :
    (∀ t : Fin m → ℝ, selectorR θ (dccOfCompactConvex (movingBox t)) ∈ (movingBox t).carrier) ∧
    (∀ k : Fin m, @DFn ℝ Language.ring ringStr ∅ _
      (fun t => selectorR θ (dccOfCompactConvex (movingBox t)) k)) ∧
    (∀ x y : Fin m → ℝ, infDistR (selectorR θ (dccOfCompactConvex (movingBox x)))
      (selectorR θ (dccOfCompactConvex (movingBox y))) ≤ C_recR θ m * 1 * infDistR x y) :=
  theorem_2_1_semialgebraic hm hθ0 hθ1 (movingBox_dfam m) zero_le_one
    (fun x y => infDistR_nonneg x y) movingBox_lip

end Ring

end RealDefinability
end DefinableSelector
