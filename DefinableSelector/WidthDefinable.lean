import DefinableSelector.FrameAlignedDefinable
import DefinableSelector.MinMaxWidth
import DefinableSelector.GlueLipschitz

/-!
# Support functions and min–max widths of definable families

Ingredients of the definability of the level-recursive selector `DesignSelector.Qsel`:

* `dfn_const`: real parameters from `A`; `DConst`: constants with an `A`-definable graph, with
  rational constants `∅`-definable (`dconst_rat`) and closure under the field operations;
* `DPred.exists_none`, `DPred.forall_none`: quantifiers over one new real variable, in the
  "graph" layout of `DFn` (new variable at `none`);
* `dfn_sSup_setOf`, `dfn_sInf_setOf`: the supremum and infimum of a definable family of sets of
  reals, with the conventions of `ℝ` (`0` for empty or unbounded sets);
* `DFamG`: families of compact convex bodies over any finite parameter type; `dfn_supp`,
  `dfn_halfW`: the support function and the half-width as functions of the parameter and the
  direction;
* `dfn_rhoW`: the min–max widths `MinMaxWidth.rhoW`, through `mem_widthSet_iff'` (a
  `j`-dimensional subspace is the span of `j` independent vectors);
* `dfn_rho`: the intrinsic widths `IntrinsicWidths.rho`;
* `dfn_cutW`, `dfn_prod`: cut weights and finite products.
-/

open Set Finset FirstOrder FirstOrder.Language Module

namespace DefinableSelector
namespace WidthDefinable

open RealDefinability FrameAlignedDefinable EuclideanGeometry MinMaxWidth

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

/-! ### Parameters and quantifiers -/

section Generic

variable {α : Type}

/-- A real parameter from `A`. -/
lemma dfn_const {c : ℝ} (hc : c ∈ A) : DFn L A (fun _ : α → ℝ => c) :=
  ⟨(Term.var none).equal (L.con (⟨c, hc⟩ : A)).term, by ext v; simp [eq_comm]⟩

variable (L A) in
/-- A real constant whose constant functions have `A`-definable graphs in every finite arity. -/
def DConst (c : ℝ) : Prop := ∀ (β : Type) [Finite β], DFn L A (fun _ : β → ℝ => c)

lemma dconst_of_mem {c : ℝ} (hc : c ∈ A) : DConst L A c := fun _ _ => dfn_const hc

/-- `∃` over a new variable, read at `none`. -/
lemma DPred.exists_none [Finite α] {P : (α → ℝ) → ℝ → Prop}
    (h : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (v none))) :
    DPred L A (fun t : α → ℝ => ∃ r : ℝ, P t r) :=
  (DPred.comp h (fun o : Option α => o.elim (Sum.inr () : α ⊕ Unit) Sum.inl)).exists.congr
    fun _ => ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨r, hr⟩ => ⟨fun _ => r, hr⟩⟩

/-- `∀` over a new variable, read at `none`. -/
lemma DPred.forall_none [Finite α] {P : (α → ℝ) → ℝ → Prop}
    (h : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (v none))) :
    DPred L A (fun t : α → ℝ => ∀ r : ℝ, P t r) :=
  (DPred.exists_none (P := fun t r => ¬ P t r) h.not).not.congr fun _ => not_exists_not

/-- A finite disjunction. -/
lemma DPred.exists_fin {ι : Type} [Fintype ι] {P : ι → (α → ℝ) → Prop}
    (h : ∀ i, DPred L A (P i)) : DPred L A (fun v => ∃ i, P i v) :=
  (DPred.forall_fin fun i => (h i).not).not.congr fun _ => not_forall_not

variable (hF : FieldDef L A)
include hF

/-- Upper bounds of a definable family of sets of reals (bound at `none`). -/
lemma dpred_upperBound [Finite α] {P : (α → ℝ) → ℝ → Prop}
    (hP : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (v none))) :
    DPred L A (fun v : Option α → ℝ => ∀ r : ℝ, P (fun a => v (some a)) r → r ≤ v none) := by
  haveI : Fintype α := Fintype.ofFinite α
  exact DPred.forall_none (P := fun (v : Option α → ℝ) r => P (fun a => v (some a)) r → r ≤ v none)
    ((hP.comp (Option.map some)).imp (dpred_le hF none (some none)))

/-- **The supremum of a definable family of sets of reals.** -/
theorem dfn_sSup_setOf [Finite α] {P : (α → ℝ) → ℝ → Prop}
    (hP : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (v none))) :
    DFn L A (fun t => sSup {r | P t r}) := by
  haveI : Fintype α := Fintype.ofFinite α
  have hub := dpred_upperBound hF hP
  have hleast : DPred L A (fun v : Option α → ℝ => ∀ b : ℝ,
      (∀ r : ℝ, P (fun a => v (some a)) r → r ≤ b) → v none ≤ b) :=
    DPred.forall_none (P := fun (v : Option α → ℝ) b =>
        (∀ r : ℝ, P (fun a => v (some a)) r → r ≤ b) → v none ≤ b)
      ((hub.comp (Option.map some)).imp (dpred_le hF (some none) none))
  have hne : DPred L A (fun v : Option α → ℝ => ∃ r, P (fun a => v (some a)) r) :=
    (DPred.exists_none hP).comp some
  have hbdd : DPred L A (fun v : Option α → ℝ =>
      ∃ b : ℝ, ∀ r : ℝ, P (fun a => v (some a)) r → r ≤ b) :=
    (DPred.exists_none (P := fun t b => ∀ r : ℝ, P t r → r ≤ b) hub).comp some
  refine (((hne.and hbdd).and (hub.and hleast)).or
    ((hne.and hbdd).not.and (dpred_zero hF none))).congr fun v => ?_
  set S : Set ℝ := {r | P (fun a => v (some a)) r} with hS
  show _ ↔ sSup S = v none
  by_cases h : S.Nonempty ∧ BddAbove S
  · have hlub := isLUB_csSup h.1 h.2
    constructor
    · rintro (⟨_, hu, hl⟩ | ⟨hn, _⟩)
      · exact hlub.unique ⟨fun r hr => hu r hr, fun b hb => hl b fun r hr => hb hr⟩
      · exact absurd ⟨h.1, h.2⟩ hn
    · intro hv
      rw [← hv]
      exact Or.inl ⟨⟨h.1, h.2⟩, fun r hr => hlub.1 hr, fun b hb => hlub.2 fun r hr => hb r hr⟩
  · have h0 : sSup S = 0 := by rw [Real.sSup_def, dif_neg h]
    rw [h0]
    constructor
    · rintro (⟨hn, _⟩ | ⟨_, hv⟩)
      · exact absurd ⟨hn.1, hn.2⟩ h
      · exact hv.symm
    · intro hv
      exact Or.inr ⟨fun hn => h ⟨hn.1, hn.2⟩, hv.symm⟩

/-- **The infimum of a definable family of sets of reals.** -/
theorem dfn_sInf_setOf [Finite α] {P : (α → ℝ) → ℝ → Prop}
    (hP : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (v none))) :
    DFn L A (fun t => sInf {r | P t r}) := by
  haveI : Fintype α := Fintype.ofFinite α
  have hφ : ∀ o : Option α, DFn L A (fun v : Option α → ℝ =>
      o.elim (-v none) (fun a => v (some a))) := by
    intro o
    cases o with
    | none => exact (DFn.sub hF (dfn_zero hF) (dfn_var none)).congr fun _ => by simp
    | some a => exact dfn_var (some a)
  have hneg : DPred L A (fun v : Option α → ℝ => P (fun a => v (some a)) (-v none)) :=
    (DPred.subst hP hφ).congr fun _ => Iff.rfl
  refine (DFn.sub hF (dfn_zero hF)
    (dfn_sSup_setOf hF (P := fun t r => P t (-r)) hneg)).congr fun t => ?_
  rw [Real.sInf_def, zero_sub]
  rfl

/-- Finite products. -/
lemma DFn.prod [Finite α] {ι : Type*} (s : Finset ι) {f : ι → (α → ℝ) → ℝ}
    (h : ∀ i ∈ s, DFn L A (f i)) : DFn L A (fun v => ∏ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (dfn_one hF).congr fun _ => by simp
  | @insert a s ha ih =>
      refine (DFn.mul hF (h a (mem_insert_self a s))
        (ih fun i hi => h i (mem_insert_of_mem hi))).congr fun v => ?_
      rw [Finset.prod_insert ha]

lemma dfn_eucNormSq [Finite α] {m : ℕ} {f : Fin m → (α → ℝ) → ℝ} (hf : ∀ k, DFn L A (f k)) :
    DFn L A (fun v => eucNormSq (fun k => f k v)) :=
  (DFn.sum hF univ fun k _ => DFn.mul hF (hf k) (hf k)).congr fun v => by
    simp only [eucNormSq, sq]

lemma dfn_dot [Finite α] {m : ℕ} {f g : Fin m → (α → ℝ) → ℝ} (hf : ∀ k, DFn L A (f k))
    (hg : ∀ k, DFn L A (g k)) : DFn L A (fun v => dot (fun k => f k v) (fun k => g k v)) :=
  (DFn.sum hF univ fun k _ => DFn.mul hF (hf k) (hg k)).congr fun _ => rfl

end Generic

/-! ### Families over a finite parameter type -/

section Family

variable (L A) in
/-- A family of compact convex bodies over `ℝ^α` whose total set is `A`-definable. -/
def DFamG {α : Type} {m : ℕ} (F : (α → ℝ) → CompactConvex m) : Prop :=
  DPred L A (fun v : α ⊕ Fin m → ℝ => (fun i => v (Sum.inr i)) ∈ (F (fun a => v (Sum.inl a))).carrier)

variable {α : Type} {m : ℕ} {F : (α → ℝ) → CompactConvex m}

/-- `DFamC` is the case `α = Fin p`. -/
lemma dfamG_of_dfamC {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m} (h : DFamC L A F) :
    DFamG L A F := h

/-- Reparametrizing a family by definable functions of a new parameter. -/
lemma DFamG.comp [Fintype α] {β : Type} [Fintype β] (hFam : DFamG L A F)
    {φ : α → (β → ℝ) → ℝ} (hφ : ∀ a, DFn L A (φ a)) :
    DFamG L A (fun s => F (fun a => φ a s)) := by
  have hψ : ∀ c : α ⊕ Fin m, DFn L A (fun w : β ⊕ Fin m → ℝ =>
      Sum.elim (fun a => φ a (fun b => w (Sum.inl b))) (fun i => w (Sum.inr i)) c) := by
    intro c
    cases c with
    | inl a => exact (hφ a).comp_vars Sum.inl
    | inr i => exact dfn_var (Sum.inr i)
  exact (DPred.subst hFam hψ).congr fun _ => Iff.rfl

variable (hF : FieldDef L A)
include hF

/-- **The support function** of a definable family, as a function of the parameter and the
direction. -/
theorem dfn_supp [Fintype α] (hFam : DFamG L A F) :
    DFn L A (fun v : α ⊕ Fin m → ℝ =>
      supp (F (fun a => v (Sum.inl a))) (fun i => v (Sum.inr i))) := by
  -- graph of `r ∈ {⟨x, u⟩ | x ∈ F t}`
  have hmem : DPred L A (fun z : Option (α ⊕ Fin m) ⊕ Fin m → ℝ =>
      (fun i => z (Sum.inr i)) ∈ (F (fun a => z (Sum.inl (some (Sum.inl a))))).carrier) :=
    (DPred.comp hFam (Sum.map (fun a => some (Sum.inl a)) id)).congr fun _ => Iff.rfl
  have hdot : DPred L A (fun z : Option (α ⊕ Fin m) ⊕ Fin m → ℝ =>
      dot (fun i => z (Sum.inr i)) (fun i => z (Sum.inl (some (Sum.inr i)))) =
        z (Sum.inl none)) :=
    dpred_eq_fn (dfn_dot hF (fun k => dfn_var _) (fun k => dfn_var _)) (dfn_var _)
  have hP := (hmem.and hdot).exists
  exact dfn_sSup_setOf hF (P := fun (v : α ⊕ Fin m → ℝ) r =>
    ∃ x : Fin m → ℝ, x ∈ (F (fun a => v (Sum.inl a))).carrier ∧
      dot x (fun i => v (Sum.inr i)) = r) hP

/-- The support function at a definable direction. -/
theorem dfn_supp_at [Fintype α] (hFam : DFamG L A F) {g : Fin m → (α → ℝ) → ℝ}
    (hg : ∀ i, DFn L A (g i)) : DFn L A (fun t => supp (F t) (fun i => g i t)) := by
  have hψ : ∀ c : α ⊕ Fin m, DFn L A (fun t : α → ℝ =>
      Sum.elim (fun a => t a) (fun i => g i t) c) := by
    intro c
    cases c with
    | inl a => exact dfn_var a
    | inr i => exact hg i
  exact (DFn.comp (dfn_supp hF hFam) hψ).congr fun _ => rfl

/-- The half-width at a definable direction. -/
theorem dfn_halfW_at [Fintype α] (hFam : DFamG L A F) {g : Fin m → (α → ℝ) → ℝ}
    (hg : ∀ i, DFn L A (g i)) : DFn L A (fun t => halfW (F t) (fun i => g i t)) := by
  have h1 := dfn_supp_at hF hFam hg
  have h2 := dfn_supp_at hF hFam (g := fun i t => -g i t)
    (fun i => (DFn.sub hF (dfn_zero hF) (hg i)).congr fun _ => by simp)
  refine (DFn.div hF (DFn.add hF h1 h2) (dfn_natCast hF 2)).congr fun t => ?_
  simp only [halfW]
  congr 3

/-- The full width `w_K(u) = h_K(u) + h_K(-u)` at a definable direction. -/
theorem dfn_cw_at [Fintype α] (hFam : DFamG L A F) {g : Fin m → (α → ℝ) → ℝ}
    (hg : ∀ i, DFn L A (g i)) :
    DFn L A (fun t => supp (F t) (fun i => g i t) + supp (F t) (-(fun i => g i t))) := by
  have h2 := dfn_supp_at hF hFam (g := fun i t => -g i t)
    (fun i => (DFn.sub hF (dfn_zero hF) (hg i)).congr fun _ => by simp)
  exact (DFn.add hF (dfn_supp_at hF hFam hg) h2).congr fun _ => rfl

end Family

/-! ### Subspaces through bases -/

section Subspace

variable {m j : ℕ}

/-- The combination `∑ᵢ aᵢ bᵢ` of the rows `bᵢ = w (i, ·)`. -/
def comb (w : Fin j × Fin m → ℝ) (a : Fin j → ℝ) : Fin m → ℝ := fun k => ∑ i, a i * w (i, k)

lemma comb_eq (w : Fin j × Fin m → ℝ) (a : Fin j → ℝ) :
    comb w a = ∑ i, a i • (fun k => w (i, k)) := by
  funext k
  simp [comb, Finset.sum_apply]

/-- The rows of `w` are linearly independent. -/
def RowsIndep (w : Fin j × Fin m → ℝ) : Prop := ∀ a : Fin j → ℝ, (∀ k, comb w a k = 0) → ∀ i, a i = 0

lemma rowsIndep_iff (w : Fin j × Fin m → ℝ) :
    RowsIndep w ↔ LinearIndependent ℝ (fun i => (fun k => w (i, k) : Fin m → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun a => ?_
  rw [← comb_eq, funext_iff]
  rfl

lemma mem_span_rows {w : Fin j × Fin m → ℝ} {u : Fin m → ℝ} :
    u ∈ Submodule.span ℝ (Set.range fun i => (fun k => w (i, k) : Fin m → ℝ)) ↔
      ∃ a, comb w a = u := by
  rw [mem_span_range_iff_exists_fun]
  simp only [comb_eq]

/-- Every `j`-dimensional subspace is spanned by `j` independent rows. -/
lemma exists_rows (V : Submodule ℝ (Fin m → ℝ)) (hV : finrank ℝ V = j) :
    ∃ w : Fin j × Fin m → ℝ, RowsIndep w ∧
      Submodule.span ℝ (Set.range fun i => (fun k => w (i, k) : Fin m → ℝ)) = V := by
  let B := Module.finBasisOfFinrankEq ℝ V hV
  refine ⟨fun p => (B p.1 : Fin m → ℝ) p.2, ?_, ?_⟩
  · rw [rowsIndep_iff]
    exact B.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  · have : (Set.range fun i => (fun k => (B i : Fin m → ℝ) k : Fin m → ℝ)) =
        V.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    show Submodule.span ℝ (Set.range fun i => (fun k => (B i : Fin m → ℝ) k : Fin m → ℝ)) = V
    rw [this, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma finrank_span_rows {w : Fin j × Fin m → ℝ} (hw : RowsIndep w) :
    finrank ℝ (Submodule.span ℝ (Set.range fun i => (fun k => w (i, k) : Fin m → ℝ))) = j := by
  rw [finrank_span_eq_card ((rowsIndep_iff w).mp hw), Fintype.card_fin]

lemma eucNorm_eq_one_iff {u : Fin m → ℝ} : eucNorm u = 1 ↔ eucNormSq u = 1 := by
  rw [eucNorm, Real.sqrt_eq_one]

/-- **`widthSet` through bases.** -/
lemma mem_widthSet_iff' (K : CompactConvex m) (j : ℕ) (r : ℝ) :
    r ∈ widthSet K j ↔ ∃ w : Fin j × Fin m → ℝ, RowsIndep w ∧
      ∀ a : Fin j → ℝ, eucNormSq (comb w a) = 1 → r ≤ halfW K (comb w a) := by
  constructor
  · rintro ⟨V, hV, hr⟩
    obtain ⟨w, hw, hspan⟩ := exists_rows V hV
    refine ⟨w, hw, fun a ha => hr _ ?_ (eucNorm_eq_one_iff.mpr ha)⟩
    rw [← hspan]
    exact mem_span_rows.mpr ⟨a, rfl⟩
  · rintro ⟨w, hw, hr⟩
    refine ⟨_, finrank_span_rows hw, fun u hu hu1 => ?_⟩
    obtain ⟨a, rfl⟩ := mem_span_rows.mp hu
    exact hr a (eucNorm_eq_one_iff.mp hu1)

/-- The minimal half-width on the unit sphere of the span of the rows. -/
lemma minHalfWidth_span (K : CompactConvex m) (w : Fin j × Fin m → ℝ) :
    IntrinsicWidths.minHalfWidth K
        (Submodule.span ℝ (Set.range fun i => (fun k => w (i, k) : Fin m → ℝ))) =
      sInf {s | ∃ a : Fin j → ℝ, eucNormSq (comb w a) = 1 ∧ halfW K (comb w a) = s} := by
  unfold IntrinsicWidths.minHalfWidth
  congr 1
  ext s
  constructor
  · rintro ⟨u, ⟨hu, hu1⟩, rfl⟩
    obtain ⟨a, rfl⟩ := mem_span_rows.mp hu
    exact ⟨a, hu1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨comb w a, ⟨mem_span_rows.mpr ⟨a, rfl⟩, ha⟩, rfl⟩

/-- **`ρ_j` through bases.** -/
lemma mem_rho_image_iff (K : CompactConvex m) (j : ℕ) (r : ℝ) :
    r ∈ (fun V => IntrinsicWidths.minHalfWidth K V) ''
        {V : Submodule ℝ (Fin m → ℝ) | finrank ℝ V = j} ↔
      ∃ w : Fin j × Fin m → ℝ, RowsIndep w ∧
        sInf {s | ∃ a : Fin j → ℝ, eucNormSq (comb w a) = 1 ∧ halfW K (comb w a) = s} = r := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨w, hw, hspan⟩ := exists_rows V hV
    exact ⟨w, hw, by rw [← minHalfWidth_span, hspan]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, finrank_span_rows hw, minHalfWidth_span K w⟩

end Subspace

/-! ### The widths of a definable family -/

section Widths

variable {α : Type} [Fintype α] {m : ℕ} {F : (α → ℝ) → CompactConvex m}

variable (hF : FieldDef L A)
include hF

/-- `(rows, coefficients) ↦ ∑ᵢ aᵢ bᵢ` in any variable layout. -/
lemma dfn_comb {γ : Type} [Finite γ] {j : ℕ} (W : Fin j × Fin m → γ) (a : Fin j → γ) (k : Fin m) :
    DFn L A (fun z : γ → ℝ => comb (fun p => z (W p)) (fun i => z (a i)) k) :=
  DFn.sum hF univ fun _ _ => DFn.mul hF (dfn_var _) (dfn_var _)

lemma dpred_rowsIndep {γ : Type} [Finite γ] {j : ℕ} (W : Fin j × Fin m → γ) :
    DPred L A (fun z : γ → ℝ => RowsIndep (fun p => z (W p))) := by
  have h : DPred L A (fun z : γ ⊕ Fin j → ℝ =>
      (∀ k, comb (fun p => z (Sum.inl (W p))) (fun i => z (Sum.inr i)) k = 0) →
        ∀ i, z (Sum.inr i) = 0) :=
    (DPred.forall_fin fun k => dpred_eq_fn (dfn_comb hF _ _ k) (dfn_zero hF)).imp
      (DPred.forall_fin fun i => dpred_zero hF (Sum.inr i))
  exact h.forall.congr fun _ => Iff.rfl

/-- **The min–max widths `ρ_j` of a definable family are definable.** -/
theorem dfn_rhoW (hFam : DFamG L A F) (j : ℕ) : DFn L A (fun t => rhoW (F t) j) := by
  -- variables: `t` at `inl (inl (some ·))`, `r` at `inl (inl none)`, rows at `inl (inr ·)`,
  -- coefficients at `inr ·`
  let W : Fin j × Fin m → (Option α ⊕ (Fin j × Fin m)) ⊕ Fin j := fun p => Sum.inl (Sum.inr p)
  let a : Fin j → (Option α ⊕ (Fin j × Fin m)) ⊕ Fin j := Sum.inr
  have hH := dfn_halfW_at hF (hFam.comp (β := (Option α ⊕ (Fin j × Fin m)) ⊕ Fin j)
      (φ := fun b z => z (Sum.inl (Sum.inl (some b)))) fun b => dfn_var _)
    (g := fun k z => comb (fun p => z (W p)) (fun i => z (a i)) k) (dfn_comb hF W a)
  have hunit : DPred L A (fun z : (Option α ⊕ (Fin j × Fin m)) ⊕ Fin j → ℝ =>
      eucNormSq (comb (fun p => z (W p)) (fun i => z (a i))) = 1 →
        z (Sum.inl (Sum.inl none)) ≤
          halfW (F fun b => z (Sum.inl (Sum.inl (some b))))
            (comb (fun p => z (W p)) (fun i => z (a i)))) :=
    (dpred_eq_fn (dfn_eucNormSq hF (dfn_comb hF W a)) (dfn_one hF)).imp
      (dpred_le_fn hF (dfn_var _) hH)
  have hli : DPred L A (fun z : Option α ⊕ (Fin j × Fin m) → ℝ =>
      RowsIndep (fun p => z (Sum.inr p))) := dpred_rowsIndep hF Sum.inr
  have hP := (hli.and hunit.forall).exists
  refine (dfn_sSup_setOf hF (P := fun t r => r ∈ widthSet (F t) j) (hP.congr fun v => ?_)).congr
    fun t => by simp only [Set.setOf_mem_eq]; rfl
  exact (mem_widthSet_iff' (F fun b => v (some b)) j (v none)).symm

/-- **The intrinsic widths `ρ_j` of a definable family are definable.** -/
theorem dfn_rho (hFam : DFamG L A F) (j : ℕ) :
    DFn L A (fun t => IntrinsicWidths.rho (F t) j) := by
  -- the inner infimum, a function of `(t, rows)`
  have hH := dfn_halfW_at hF (hFam.comp (β := Option (α ⊕ (Fin j × Fin m)) ⊕ Fin j)
      (φ := fun b z => z (Sum.inl (some (Sum.inl b)))) fun b => dfn_var _)
    (g := fun k z => comb (fun p => z (Sum.inl (some (Sum.inr p)))) (fun i => z (Sum.inr i)) k)
    (dfn_comb hF _ _)
  have hin : DPred L A (fun z : Option (α ⊕ (Fin j × Fin m)) ⊕ Fin j → ℝ =>
      eucNormSq (comb (fun p => z (Sum.inl (some (Sum.inr p)))) (fun i => z (Sum.inr i))) = 1 ∧
        halfW (F fun b => z (Sum.inl (some (Sum.inl b))))
          (comb (fun p => z (Sum.inl (some (Sum.inr p)))) (fun i => z (Sum.inr i))) =
          z (Sum.inl none)) :=
    (dpred_eq_fn (dfn_eucNormSq hF (dfn_comb hF _ _)) (dfn_one hF)).and
      (dpred_eq_fn hH (dfn_var _))
  have hMH := dfn_sInf_setOf hF (P := fun (v : α ⊕ (Fin j × Fin m) → ℝ) s =>
    ∃ a : Fin j → ℝ, eucNormSq (comb (fun p => v (Sum.inr p)) a) = 1 ∧
      halfW (F fun b => v (Sum.inl b)) (comb (fun p => v (Sum.inr p)) a) = s) hin.exists
  -- the outer supremum over independent rows
  have hli : DPred L A (fun z : Option α ⊕ (Fin j × Fin m) → ℝ =>
      RowsIndep (fun p => z (Sum.inr p))) := dpred_rowsIndep hF Sum.inr
  have hval : DPred L A (fun z : Option α ⊕ (Fin j × Fin m) → ℝ =>
      sInf {s | ∃ a : Fin j → ℝ, eucNormSq (comb (fun p => z (Sum.inr p)) a) = 1 ∧
        halfW (F fun b => z (Sum.inl (some b))) (comb (fun p => z (Sum.inr p)) a) = s} =
        z (Sum.inl none)) := by
    have hψ : ∀ c : α ⊕ (Fin j × Fin m), DFn L A (fun z : Option α ⊕ (Fin j × Fin m) → ℝ =>
        Sum.elim (fun b => z (Sum.inl (some b))) (fun p => z (Sum.inr p)) c) := by
      intro c
      cases c with
      | inl b => exact dfn_var _
      | inr p => exact dfn_var _
    refine (dpred_eq_fn (DFn.comp hMH hψ) (dfn_var (Sum.inl none))).congr fun z => ?_
    simp only [Sum.elim_inl, Sum.elim_inr]
  have hP := (hli.and hval).exists
  refine (dfn_sSup_setOf hF (P := fun t r => r ∈ (fun V => IntrinsicWidths.minHalfWidth (F t) V) ''
      {V : Submodule ℝ (Fin m → ℝ) | finrank ℝ V = j}) (hP.congr fun v => ?_)).congr
    fun t => by simp only [Set.setOf_mem_eq]; rfl
  exact (mem_rho_image_iff (F fun b => v (some b)) j (v none)).symm

end Widths

/-! ### Cut weights -/

section Cut

variable {α : Type} [Finite α]

variable (hF : FieldDef L A)
include hF

lemma dconst_rat (q : ℚ) : DConst L A (q : ℝ) := fun _ _ => dfn_ratCast hF q

lemma dconst_of_eq {c : ℝ} (q : ℚ) (h : (q : ℝ) = c) : DConst L A c := h ▸ dconst_rat hF q

lemma dconst_nat (n : ℕ) : DConst L A (n : ℝ) := fun _ _ => dfn_natCast hF n

lemma DConst.add {a b : ℝ} (ha : DConst L A a) (hb : DConst L A b) : DConst L A (a + b) :=
  fun β _ => DFn.add hF (ha β) (hb β)

lemma DConst.mul {a b : ℝ} (ha : DConst L A a) (hb : DConst L A b) : DConst L A (a * b) :=
  fun β _ => DFn.mul hF (ha β) (hb β)

lemma DConst.div {a b : ℝ} (ha : DConst L A a) (hb : DConst L A b) : DConst L A (a / b) :=
  fun β _ => DFn.div hF (ha β) (hb β)

lemma DConst.max {a b : ℝ} (ha : DConst L A a) (hb : DConst L A b) : DConst L A (max a b) :=
  fun β _ => DFn.max hF (ha β) (hb β)

lemma dfn_clamp01 {f : (α → ℝ) → ℝ} (hf : DFn L A f) :
    DFn L A (fun v => GlueLipschitz.clamp01 (f v)) :=
  DFn.max hF (dfn_zero hF) (DFn.min hF (dfn_one hF) hf)

/-- **Cut weights of definable widths, at `A`-definable thresholds.** -/
theorem dfn_cutW {c lam : ℝ} (hc : DConst L A c) (hlam : DConst L A lam) {f g : (α → ℝ) → ℝ}
    (hf : DFn L A f) (hg : DFn L A g) :
    DFn L A (fun v => GlueLipschitz.cutW c lam (f v) (g v)) := by
  have hin : DFn L A (fun v => (f v / g v - c) / ((lam - 1) * c)) :=
    DFn.div hF (DFn.sub hF (DFn.div hF hf hg) (hc α))
      (DFn.mul hF (DFn.sub hF (hlam α) (dfn_one hF)) (hc α))
  refine (DFn.ite_eq_zero hF hg (DFn.ite_eq_zero hF hf (dfn_zero hF) (dfn_one hF))
    (dfn_clamp01 hF hin)).congr fun v => ?_
  simp only [GlueLipschitz.cutW]

end Cut

end WidthDefinable
end DefinableSelector
