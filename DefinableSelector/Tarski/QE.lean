import DefinableSelector.Tarski.Param
import DefinableSelector.Tarski.Translate

/-!
# Tarski's theorem: quantifier elimination for real closed fields

`tarski_qe`: every formula of the language of ordered rings is equivalent, in every real closed
field, to a quantifier-free formula with the same free variables.

For one existential quantifier over a quantifier-free `θ` (`qe_ex`), the atoms of `θ` are
polynomials in the last variable over the free commutative ring of the parameters. The
parametric cell correspondence (`param`) gives a finite set `D` of parameter polynomials whose
signs decide, through `Corr.transfer`, whether `∃ x θ` holds. The eliminating formula is the
disjunction, over the sign vectors on `D` that occur with a witness in some real closed field,
of the conjunction of the corresponding sign atoms.

The statements quantify over real closed fields in two universes at once, so the same
quantifier-free formula serves both; this is what transfers sentences between real closed fields
of different universes (`RCF.lean`).
-/

namespace DefinableSelector
namespace Tarski

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial
open DefinableSelector.OMinimal.Polytope (orderedRing orderedRingStr)

attribute [local instance] orderedRingStr

universe u v w

variable {α : Type w}

/-- `φ` and `ψ` hold at the same points of every real closed field in universe `u`. -/
def RCFEquiv {n : ℕ} (φ ψ : orderedRing.BoundedFormula α n) : Prop :=
  ∀ (R : Type u) [LinearOrderedField R] [IsRCF R] (v : α → R) (xs : Fin n → R),
    φ.Realize v xs ↔ ψ.Realize v xs

/-- The coefficient ring for one elimination step: polynomials in the parameters. -/
abbrev PA (α : Type w) (n : ℕ) : Type w := FreeCommRing (α ⊕ Fin n)

/-- The variables of a formula with one more bound variable: the parameters are constants and
the last bound variable is `X`. -/
noncomputable def lastVar (n : ℕ) : α ⊕ Fin (n + 1) → (PA α n)[X] :=
  Sum.elim (fun a => C (FreeCommRing.of (Sum.inl a)))
    (Fin.snoc (fun j => C (FreeCommRing.of (Sum.inr j))) X)

/-- Evaluation at the parameters `(v, xs)` and the point `a`. -/
noncomputable def evalAt {R : Type*} [CommRing R] {n : ℕ} (v : α → R) (xs : Fin n → R) (a : R) :
    (PA α n)[X] →+* R :=
  (evalRingHom a).comp (mapRingHom (FreeCommRing.lift (Sum.elim v xs)))

lemma evalAt_lastVar {R : Type*} [CommRing R] {n : ℕ} (v : α → R) (xs : Fin n → R) (a : R)
    (b : α ⊕ Fin (n + 1)) : evalAt v xs a (lastVar n b) = Sum.elim v (Fin.snoc xs a) b := by
  rcases b with b | i
  · simp [evalAt, lastVar]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [evalAt, lastVar]
    · simp [evalAt, lastVar]

section Elim

open Classical

variable {n : ℕ}

/-- A quantifier-free formula with one more variable is a sign condition on its atom
polynomials at the specialized point. -/
lemma realize_theta {R : Type*} [LinearOrderedField R] {θ : orderedRing.BoundedFormula α (n + 1)}
    (hθ : θ.IsQF) (v : α → R) (xs : Fin n → R) (a : R) :
    θ.Realize v (Fin.snoc xs a) ↔
      semG (evalT (lastVar n)) (fun q => sg (FreeCommRing.lift (Sum.elim v xs)) q a) θ :=
  realize_semG hθ (lastVar n) (evalAt v xs a) v (Fin.snoc xs a) (evalAt_lastVar v xs a)

/-- **Transfer of `∃ x θ`** along a cell correspondence for the atoms of `θ`. -/
lemma ex_transfer {M N : Type*} [LinearOrderedField M] [IsRCF M] [LinearOrderedField N]
    [IsRCF N] {θ : orderedRing.BoundedFormula α (n + 1)} (hθ : θ.IsQF) {w : α → M}
    {ys : Fin n → M} {v : α → N} {xs : Fin n → N} {e : M → N}
    (hC : Corr (FreeCommRing.lift (Sum.elim w ys)) (FreeCommRing.lift (Sum.elim v xs))
      (polysG (evalT (lastVar n)) θ) e)
    (h : θ.ex.Realize w ys) : θ.ex.Realize v xs := by
  rw [BoundedFormula.realize_ex] at h ⊢
  obtain ⟨a, ha⟩ := h
  obtain ⟨y, hy⟩ := hC.transfer a
  exact ⟨y, (realize_theta hθ v xs y).2
    ((semG_congr hθ fun q hq => hy q hq).1 ((realize_theta hθ w ys a).1 ha))⟩

/-- The signs of the parameter polynomials in `D` at `(v, xs)`. -/
noncomputable def signVec {R : Type*} [LinearOrderedField R] (D : Finset (PA α n)) (v : α → R)
    (xs : Fin n → R) : D → SignType :=
  fun d => SignType.sign (FreeCommRing.lift (Sum.elim v xs) d.1)

lemma agree_of_signVec {M N : Type*} [LinearOrderedField M] [LinearOrderedField N]
    {D D' : Finset (PA α n)} (hD' : D' ⊆ D) {w : α → M} {ys : Fin n → M} {v : α → N}
    {xs : Fin n → N} (h : signVec D w ys = signVec D v xs) :
    ∀ d ∈ D', SignType.sign (FreeCommRing.lift (Sum.elim w ys) d) =
      SignType.sign (FreeCommRing.lift (Sum.elim v xs) d) :=
  fun d hd => congrFun h ⟨d, hD' hd⟩

/-- The sign vector `σ` occurs, with a witness of `∃ x θ`, in a real closed field of
universe `u`. -/
def GoodIn (θ : orderedRing.BoundedFormula α (n + 1)) (D : Finset (PA α n)) (σ : D → SignType) :
    Prop :=
  ∃ (M : Type u) (_ : LinearOrderedField M) (_ : IsRCF M) (w : α → M) (ys : Fin n → M),
    signVec D w ys = σ ∧ θ.ex.Realize w ys

/-- The disjunction of the sign conditions `σ` on `D` with `Good σ`. -/
noncomputable def qeFormula (D : Finset (PA α n)) (Good : (D → SignType) → Prop) :
    orderedRing.BoundedFormula α n :=
  BoundedFormula.iSup fun σ : {σ : D → SignType // Good σ} =>
    BoundedFormula.iInf fun d : D => signF (Classical.choose (exists_term d.1)) (σ.1 d)

lemma isQF_qeFormula (D : Finset (PA α n)) (Good : (D → SignType) → Prop) :
    (qeFormula D Good).IsQF :=
  isQF_iSup fun _ => isQF_iInf fun _ => isQF_signF _ _

lemma realize_qeFormula {R : Type*} [LinearOrderedField R] (D : Finset (PA α n))
    (Good : (D → SignType) → Prop) (v : α → R) (xs : Fin n → R) :
    (qeFormula D Good).Realize v xs ↔ Good (signVec D v xs) := by
  simp only [qeFormula, BoundedFormula.realize_iSup, BoundedFormula.realize_iInf, realize_signF,
    realize_eq_evalT]
  have hd : ∀ d : D, evalT (Sum.elim v xs) (Classical.choose (exists_term d.1)) =
      FreeCommRing.lift (Sum.elim v xs) d.1 :=
    fun d => evalT_of_term (Classical.choose_spec (exists_term d.1)) _
  simp only [hd]
  constructor
  · rintro ⟨σ, hσ⟩
    have : signVec D v xs = σ.1 := funext hσ
    exact this ▸ σ.2
  · intro h
    exact ⟨⟨_, h⟩, fun _ => rfl⟩

/-- **Elimination of one existential quantifier.** -/
theorem qe_ex {θ : orderedRing.BoundedFormula α (n + 1)} (hθ : θ.IsQF) :
    ∃ χ : orderedRing.BoundedFormula α n, χ.IsQF ∧ RCFEquiv.{u} θ.ex χ ∧ RCFEquiv.{v} θ.ex χ := by
  set P := polysG (evalT (lastVar n)) θ
  obtain ⟨D₁, h₁⟩ := param.{u, u} P
  obtain ⟨D₂, h₂⟩ := param.{u, v} P
  obtain ⟨D₃, h₃⟩ := param.{v, u} P
  obtain ⟨D₄, h₄⟩ := param.{v, v} P
  set D := D₁ ∪ D₂ ∪ D₃ ∪ D₄
  have s₁ : D₁ ⊆ D := fun d hd =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hd))
  have s₂ : D₂ ⊆ D := fun d hd =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hd))
  have s₃ : D₃ ⊆ D := fun d hd => Finset.mem_union_left _ (Finset.mem_union_right _ hd)
  have s₄ : D₄ ⊆ D := fun d hd => Finset.mem_union_right _ hd
  refine ⟨qeFormula D fun σ => GoodIn.{u} θ D σ ∨ GoodIn.{v} θ D σ, isQF_qeFormula _ _,
    fun R _ _ v xs => ?_, fun R _ _ v xs => ?_⟩
  · rw [realize_qeFormula]
    refine ⟨fun h => Or.inl ⟨R, inferInstance, inferInstance, v, xs, rfl, h⟩, ?_⟩
    rintro (⟨M, _, _, w, ys, hσ, hM⟩ | ⟨M, _, _, w, ys, hσ, hM⟩)
    · obtain ⟨e, he⟩ := h₁ M R _ _ (agree_of_signVec s₁ hσ)
      exact ex_transfer hθ he hM
    · obtain ⟨e, he⟩ := h₃ M R _ _ (agree_of_signVec s₃ hσ)
      exact ex_transfer hθ he hM
  · rw [realize_qeFormula]
    refine ⟨fun h => Or.inr ⟨R, inferInstance, inferInstance, v, xs, rfl, h⟩, ?_⟩
    rintro (⟨M, _, _, w, ys, hσ, hM⟩ | ⟨M, _, _, w, ys, hσ, hM⟩)
    · obtain ⟨e, he⟩ := h₂ M R _ _ (agree_of_signVec s₂ hσ)
      exact ex_transfer hθ he hM
    · obtain ⟨e, he⟩ := h₄ M R _ _ (agree_of_signVec s₄ hσ)
      exact ex_transfer hθ he hM

end Elim

/-- **Tarski's theorem (quantifier elimination for real closed fields).** Every formula of the
language of ordered rings is equivalent to a quantifier-free formula with the same free
variables, in every real closed field of either of two given universes. -/
theorem tarski_qe {n : ℕ} (φ : orderedRing.BoundedFormula α n) :
    ∃ ψ : orderedRing.BoundedFormula α n, ψ.IsQF ∧ RCFEquiv.{u} φ ψ ∧ RCFEquiv.{v} φ ψ := by
  induction φ with
  | falsum =>
    exact ⟨_, BoundedFormula.IsQF.falsum, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨_, (BoundedFormula.IsAtomic.equal t₁ t₂).isQF, fun _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ => Iff.rfl⟩
  | rel R ts =>
    exact ⟨_, (BoundedFormula.IsAtomic.rel R ts).isQF, fun _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ => Iff.rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, h₁, e₁, e₁'⟩ := ih₁
    obtain ⟨ψ₂, h₂, e₂, e₂'⟩ := ih₂
    refine ⟨ψ₁.imp ψ₂, h₁.imp h₂, fun R _ _ v xs => ?_, fun R _ _ v xs => ?_⟩
    · simp only [BoundedFormula.realize_imp, e₁ R v xs, e₂ R v xs]
    · simp only [BoundedFormula.realize_imp, e₁' R v xs, e₂' R v xs]
  | all θ ih =>
    obtain ⟨ψ, hψ, e, e'⟩ := ih
    obtain ⟨χ, hχ, c, c'⟩ := qe_ex.{u, v} hψ.not
    refine ⟨χ.not, hχ.not, fun R _ _ v xs => ?_, fun R _ _ v xs => ?_⟩
    · rw [BoundedFormula.realize_all, BoundedFormula.realize_not, ← c R v xs,
        BoundedFormula.realize_ex]
      simp only [BoundedFormula.realize_not, e R, not_exists, not_not]
    · rw [BoundedFormula.realize_all, BoundedFormula.realize_not, ← c' R v xs,
        BoundedFormula.realize_ex]
      simp only [BoundedFormula.realize_not, e' R, not_exists, not_not]

end Tarski
end DefinableSelector
