import DefinableSelector.RealDefinability

/-!
# Uniform formulas for polynomial relations

The definability calculus of `RealDefinability` shows sets are definable in one structure at a
time. To move a statement between structures we need a single formula that means the same thing
in each of them. This module gives one for polynomial relations.

Fix formulas `Φ.add`, `Φ.mul` (in three variables) and `Φ.le` (in two). An ordered field `N` with
an `L`-structure *has its field defined by `Φ`* (`DefinesField Φ N`) when these formulas define
`+`, `·` and `≤` of `N`. For every polynomial expression `e` with rational coefficients
(`PExpr`), `valF Φ e` is a formula built only from `Φ`, and `realize_valF` shows that in every
such `N` it defines the graph of `e`. The relations `leF` and `eqF` follow.
-/

namespace DefinableSelector
namespace Transfer

open FirstOrder FirstOrder.Language

universe u v

/-- Polynomial expressions over variables `α` with constants `0`, `1` and division by positive
integers. -/
inductive PExpr (α : Type) : Type
  | var : α → PExpr α
  | zero : PExpr α
  | one : PExpr α
  | add : PExpr α → PExpr α → PExpr α
  | mul : PExpr α → PExpr α → PExpr α
  | neg : PExpr α → PExpr α
  | divSucc : PExpr α → ℕ → PExpr α

namespace PExpr

variable {α : Type} {N : Type*} [LinearOrderedField N]

/-- The value of an expression. `divSucc e b` is `e / (b + 1)`. -/
def eval (w : α → N) : PExpr α → N
  | var a => w a
  | zero => 0
  | one => 1
  | add e f => e.eval w + f.eval w
  | mul e f => e.eval w * f.eval w
  | neg e => -e.eval w
  | divSucc e b => e.eval w / ((b : N) + 1)

/-- Rename the variables of an expression. -/
def map {β : Type} (f : α → β) : PExpr α → PExpr β
  | var a => var (f a)
  | zero => zero
  | one => one
  | add e g => add (e.map f) (g.map f)
  | mul e g => mul (e.map f) (g.map f)
  | neg e => neg (e.map f)
  | divSucc e b => divSucc (e.map f) b

@[simp] lemma eval_map {β : Type} (f : α → β) (w : β → N) (e : PExpr α) :
    (e.map f).eval w = e.eval (w ∘ f) := by
  induction e with
  | var a => rfl
  | zero => rfl
  | one => rfl
  | add e g he hg => simp only [map, eval, he, hg]
  | mul e g he hg => simp only [map, eval, he, hg]
  | neg e he => simp only [map, eval, he]
  | divSucc e b he => simp only [map, eval, he]

/-- `e - f`. -/
def sub (e f : PExpr α) : PExpr α := add e (neg f)

/-- The integer `z`. -/
def int (z : ℤ) : PExpr α :=
  match z with
  | Int.ofNat n => Nat.rec zero (fun _ e => add e one) n
  | Int.negSucc n => neg (Nat.rec one (fun _ e => add e one) n)

/-- The rational `q`. -/
def rat (q : ℚ) : PExpr α := divSucc (int q.num) (q.den - 1)

@[simp] lemma eval_sub (w : α → N) (e f : PExpr α) : (sub e f).eval w = e.eval w - f.eval w := by
  simp [sub, eval, sub_eq_add_neg]

lemma eval_natRec (w : α → N) (n : ℕ) :
    (Nat.rec zero (fun _ e => add e one) n : PExpr α).eval w = n := by
  induction n with
  | zero => simp [eval]
  | succ n ih => simp only [eval] at ih ⊢; rw [ih]; push_cast; ring

lemma eval_natRec_one (w : α → N) (n : ℕ) :
    (Nat.rec one (fun _ e => add e one) n : PExpr α).eval w = n + 1 := by
  induction n with
  | zero => simp [eval]
  | succ n ih => simp only [eval] at ih ⊢; rw [ih]; push_cast; ring

@[simp] lemma eval_int (w : α → N) (z : ℤ) : (int z : PExpr α).eval w = z := by
  cases z with
  | ofNat n => simp only [int]; rw [eval_natRec]; simp
  | negSucc n => simp only [int, eval]; rw [eval_natRec_one]; push_cast [Int.negSucc_eq]; ring

@[simp] lemma eval_rat (w : α → N) (q : ℚ) : (rat q : PExpr α).eval w = q := by
  simp only [rat, eval, eval_int]
  have hd : ((q.den - 1 : ℕ) : N) + 1 = (q.den : N) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : N)) (Nat.sub_add_cancel q.den_pos)
  rw [hd, Rat.cast_def]

end PExpr

/-- Formulas for addition, multiplication and the order. -/
structure FieldForms (L : Language.{u, v}) where
  add : L.Formula (Fin 3)
  mul : L.Formula (Fin 3)
  le : L.Formula (Fin 2)

variable {L : Language.{u, v}} (Φ : FieldForms L)

/-- The formulas `Φ` define `+`, `·` and `≤` of the ordered field `N`. -/
structure DefinesField (N : Type*) [LinearOrderedField N] [L.Structure N] : Prop where
  add : ∀ v : Fin 3 → N, Φ.add.Realize v ↔ v 0 + v 1 = v 2
  mul : ∀ v : Fin 3 → N, Φ.mul.Realize v ↔ v 0 * v 1 = v 2
  le : ∀ v : Fin 2 → N, Φ.le.Realize v ↔ v 0 ≤ v 1

/-- `w = 1`, as `∀ x, w x = x`. -/
noncomputable def oneF : L.Formula (Fin 1) :=
  Formula.iAlls (Fin 1) (Φ.mul.relabel ![Sum.inl 0, Sum.inr 0, Sum.inr 0])

/-- `w = n`. -/
noncomputable def natF : ℕ → L.Formula (Fin 1)
  | 0 => Φ.add.relabel fun _ => 0
  | n + 1 => Formula.iExs (Fin 2) ((natF n).relabel (fun _ => Sum.inr 0) ⊓
      (oneF Φ).relabel (fun _ => Sum.inr 1) ⊓ Φ.add.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl 0])

/-- Put the output of a value formula at `o` and its inputs along `g`. -/
abbrev place {α β : Type} (φ : L.Formula (Option α)) (o : β) (g : α → β) : L.Formula β :=
  φ.relabel (Option.elim' o g)

/-- **The value formula of an expression**: the output variable `none` equals the value. -/
noncomputable def valF {α : Type} : PExpr α → L.Formula (Option α)
  | .var a => (Term.var none).equal (Term.var (some a))
  | .zero => (natF Φ 0).relabel fun _ => none
  | .one => (oneF Φ).relabel fun _ => none
  | .add e f => Formula.iExs (Fin 2) (place (valF e) (Sum.inr 0) (Sum.inl ∘ some) ⊓
      place (valF f) (Sum.inr 1) (Sum.inl ∘ some) ⊓
      Φ.add.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl none])
  | .mul e f => Formula.iExs (Fin 2) (place (valF e) (Sum.inr 0) (Sum.inl ∘ some) ⊓
      place (valF f) (Sum.inr 1) (Sum.inl ∘ some) ⊓
      Φ.mul.relabel ![Sum.inr 0, Sum.inr 1, Sum.inl none])
  | .neg e => Formula.iExs (Fin 2) (place (valF e) (Sum.inr 0) (Sum.inl ∘ some) ⊓
      (natF Φ 0).relabel (fun _ => Sum.inr 1) ⊓
      Φ.add.relabel ![Sum.inr 0, Sum.inl none, Sum.inr 1])
  | .divSucc e b => Formula.iExs (Fin 2) (place (valF e) (Sum.inr 0) (Sum.inl ∘ some) ⊓
      (natF Φ (b + 1)).relabel (fun _ => Sum.inr 1) ⊓
      Φ.mul.relabel ![Sum.inl none, Sum.inr 1, Sum.inr 0])

/-- `e ≤ f`. -/
noncomputable def leF {α : Type} (e f : PExpr α) : L.Formula α :=
  Formula.iExs (Fin 2) (place (valF Φ e) (Sum.inr 0) Sum.inl ⊓ place (valF Φ f) (Sum.inr 1) Sum.inl ⊓
    Φ.le.relabel ![Sum.inr 0, Sum.inr 1])

/-- `e = f`. -/
noncomputable def eqF {α : Type} (e f : PExpr α) : L.Formula α :=
  Formula.iExs (Fin 1) (place (valF Φ e) (Sum.inr 0) Sum.inl ⊓ place (valF Φ f) (Sum.inr 0) Sum.inl)

section Realize

variable {Φ} {N : Type*} [LinearOrderedField N] [L.Structure N] (hN : DefinesField Φ N)
include hN

lemma realize_oneF (v : Fin 1 → N) : (oneF Φ).Realize v ↔ v 0 = 1 := by
  simp only [oneF, Formula.realize_iAlls, Formula.realize_relabel, hN.mul]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h; simpa using h (fun _ => 1)
  · intro h i; rw [h, one_mul]

lemma realize_natF (n : ℕ) (v : Fin 1 → N) : (natF Φ n).Realize v ↔ v 0 = n := by
  induction n generalizing v with
  | zero =>
    simp only [natF, Formula.realize_relabel, hN.add, Function.comp_apply, Nat.cast_zero]
    exact add_right_eq_self
  | succ n ih =>
    simp only [natF, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel, hN.add]
    simp only [Function.comp_def, ih, realize_oneF hN, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, h⟩; rw [← h, h0, h1]; push_cast; ring
    · intro h
      refine ⟨![(n : N), 1], ⟨rfl, rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [h]; push_cast; ring

/-- **The value formula defines the value of the expression in every `N` with `DefinesField`.** -/
theorem realize_valF {α : Type} (e : PExpr α) (v : Option α → N) :
    (valF Φ e).Realize v ↔ v none = e.eval (v ∘ some) := by
  induction e generalizing v with
  | var a => simp [valF, PExpr.eval]
  | zero =>
    simp only [valF, Formula.realize_relabel, realize_natF hN, PExpr.eval, Function.comp_apply,
      Nat.cast_zero]
  | one =>
    simp only [valF, Formula.realize_relabel, realize_oneF hN, PExpr.eval, Function.comp_apply]
  | add e f ihe ihf =>
    simp only [valF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      hN.add, ihe, ihf]
    simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PExpr.eval]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, h⟩; rw [← h, h0, h1]
    · intro h; exact ⟨![_, _], ⟨rfl, rfl⟩, h.symm⟩
  | mul e f ihe ihf =>
    simp only [valF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      hN.mul, ihe, ihf]
    simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PExpr.eval]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, h⟩; rw [← h, h0, h1]
    · intro h; exact ⟨![_, _], ⟨rfl, rfl⟩, h.symm⟩
  | neg e ihe =>
    simp only [valF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      hN.add, ihe, realize_natF hN]
    simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PExpr.eval,
      Nat.cast_zero]
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, h⟩; rw [h0, h1] at h; linarith
    · intro h; refine ⟨![_, 0], ⟨rfl, rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rw [h]; ring
  | divSucc e b ihe =>
    simp only [valF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      hN.mul, ihe, realize_natF hN]
    simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PExpr.eval]
    have hb : ((b : N) + 1) ≠ 0 := by positivity
    constructor
    · rintro ⟨i, ⟨h0, h1⟩, h⟩
      rw [h0, h1] at h; push_cast at h
      rw [eq_div_iff hb]; exact h
    · intro h
      refine ⟨![_, (b : N) + 1], ⟨rfl, by push_cast; rfl⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [h, div_mul_cancel₀ _ hb]

theorem realize_leF {α : Type} (e f : PExpr α) (v : α → N) :
    (leF Φ e f).Realize v ↔ e.eval v ≤ f.eval v := by
  simp only [leF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    hN.le, realize_valF hN]
  simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  constructor
  · rintro ⟨i, ⟨h0, h1⟩, h⟩; rw [h0, h1] at h; exact h
  · intro h; exact ⟨![_, _], ⟨rfl, rfl⟩, h⟩

theorem realize_eqF {α : Type} (e f : PExpr α) (v : α → N) :
    (eqF Φ e f).Realize v ↔ e.eval v = f.eval v := by
  simp only [eqF, place, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
    realize_valF hN]
  simp only [Function.comp_def, Option.elim', Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨i, h0, h1⟩; rw [← h0, ← h1]
  · intro h; exact ⟨fun _ => e.eval v, rfl, h⟩

end Realize

end Transfer
end DefinableSelector
