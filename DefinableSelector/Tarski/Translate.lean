import DefinableSelector.PolytopeDefinable
import Mathlib.RingTheory.FreeCommRing

/-!
# Ordered-ring formulas as sign conditions

Terms of the language of ordered rings are evaluated in any commutative ring (`evalT`), and a
quantifier-free formula is decided by the signs of finitely many ring elements (`polysG`,
`semG`): `realize_semG` says that in an ordered field the formula holds iff `semG` holds for the
signs of the images of these elements under any ring map that sends each variable to its value.
`exists_term` writes every element of a free commutative ring as a term, and `signF` is the
quantifier-free formula "the sign of `t` is `s`".
-/

namespace DefinableSelector
namespace Tarski

open FirstOrder FirstOrder.Language FirstOrder.Ring
open DefinableSelector.OMinimal.Polytope (orderedRing orderedRingStr)

attribute [local instance] orderedRingStr

variable {α β : Type*}

/-! ### Terms -/

/-- The ring operation named by a ring function symbol. -/
def ringOp {S : Type*} [CommRing S] : {k : ℕ} → ringFunc k → (Fin k → S) → S
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1
  | _, .neg, x => -x 0
  | _, .zero, _ => 0
  | _, .one, _ => 1

lemma map_ringOp {S S' : Type*} [CommRing S] [CommRing S'] (h : S →+* S') {k : ℕ}
    (o : ringFunc k) (x : Fin k → S) : h (ringOp o x) = ringOp o fun i => h (x i) := by
  cases o <;> simp [ringOp]

/-- Evaluation of an ordered-ring term in a commutative ring. -/
def evalT {S : Type*} [CommRing S] (ρ : β → S) : orderedRing.Term β → S
  | .var b => ρ b
  | .func (Sum.inl o) ts => ringOp o fun i => evalT ρ (ts i)
  | .func (Sum.inr o) _ => Empty.elim o

lemma map_evalT {S S' : Type*} [CommRing S] [CommRing S'] (h : S →+* S') (ρ : β → S)
    (t : orderedRing.Term β) : h (evalT ρ t) = evalT (fun b => h (ρ b)) t := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    rcases f with o | o
    · simp only [evalT]
      rw [map_ringOp]
      simp only [ih]
    · exact Empty.elim o

/-- In an ordered field, the value of a term is its evaluation. -/
lemma realize_eq_evalT {R : Type*} [LinearOrderedField R] (t : orderedRing.Term β) (w : β → R) :
    t.realize w = evalT w t := by
  induction t with
  | var b => rfl
  | func f ts ih =>
    rcases f with o | o
    · have : (fun i => (ts i).realize w) = fun i => evalT w (ts i) := funext ih
      show @Structure.funMap orderedRing R _ _ (Sum.inl o) (fun i => (ts i).realize w) = _
      rw [this]
      cases o <;> rfl
    · exact Empty.elim o

/-- The term `t₁ + t₂`. -/
def addT (t₁ t₂ : orderedRing.Term β) : orderedRing.Term β :=
  Term.func (L := orderedRing) (Sum.inl ringFunc.add) ![t₁, t₂]

/-- The term `t₁ * t₂`. -/
def mulT (t₁ t₂ : orderedRing.Term β) : orderedRing.Term β :=
  Term.func (L := orderedRing) (Sum.inl ringFunc.mul) ![t₁, t₂]

/-- The term `-t`. -/
def negT (t : orderedRing.Term β) : orderedRing.Term β :=
  Term.func (L := orderedRing) (Sum.inl ringFunc.neg) ![t]

/-- The term `0`. -/
def zeroT : orderedRing.Term β := Term.func (L := orderedRing) (Sum.inl ringFunc.zero) ![]

/-- The term `1`. -/
def oneT : orderedRing.Term β := Term.func (L := orderedRing) (Sum.inl ringFunc.one) ![]

@[simp] lemma evalT_zeroT {S : Type*} [CommRing S] (ρ : β → S) : evalT ρ zeroT = 0 := rfl

/-- Every element of a free commutative ring is the value of a term. -/
theorem exists_term (d : FreeCommRing β) :
    ∃ t : orderedRing.Term β, evalT FreeCommRing.of t = d := by
  refine FreeCommRing.induction_on d ⟨negT oneT, rfl⟩ (fun b => ⟨Term.var b, rfl⟩) ?_ ?_
  · rintro x y ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨addT t₁ t₂, rfl⟩
  · rintro x y ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨mulT t₁ t₂, rfl⟩

/-- The value of a term for a free-ring element under any assignment. -/
lemma evalT_of_term {S : Type*} [CommRing S] {t : orderedRing.Term β} {d : FreeCommRing β}
    (ht : evalT FreeCommRing.of t = d) (w : β → S) : evalT w t = FreeCommRing.lift w d := by
  rw [← ht, map_evalT]
  simp only [FreeCommRing.lift_of]

/-! ### Quantifier-free formulas -/

variable {S : Type*} [CommRing S]

/-- The ring element whose sign decides a relation atom: `t₁ - t₀` for `t₀ ≤ t₁`. -/
def relT : {l : ℕ} → orderedRing.Relations l → (Fin l → S) → S
  | _, Sum.inl r, _ => Empty.elim r
  | _, Sum.inr .le, x => x 1 - x 0

/-- The ring elements whose signs decide the atoms of a formula. -/
noncomputable def polysG [DecidableEq S] {m : ℕ} (tp : orderedRing.Term (α ⊕ Fin m) → S) :
    orderedRing.BoundedFormula α m → Finset S
  | .falsum => ∅
  | .equal t₁ t₂ => {tp t₁ - tp t₂}
  | .rel R ts => {relT R fun i => tp (ts i)}
  | .imp φ₁ φ₂ => polysG tp φ₁ ∪ polysG tp φ₂
  | .all _ => ∅

/-- The truth value of a quantifier-free formula, given the signs `σ` of ring elements. -/
def semG {m : ℕ} (tp : orderedRing.Term (α ⊕ Fin m) → S) (σ : S → SignType) :
    orderedRing.BoundedFormula α m → Prop
  | .falsum => False
  | .equal t₁ t₂ => σ (tp t₁ - tp t₂) = 0
  | .rel R ts => σ (relT R fun i => tp (ts i)) ≠ -1
  | .imp φ₁ φ₂ => semG tp σ φ₁ → semG tp σ φ₂
  | .all _ => False

/-- `semG` only reads the signs of the elements in `polysG`. -/
theorem semG_congr [DecidableEq S] {m : ℕ} {tp : orderedRing.Term (α ⊕ Fin m) → S}
    {φ : orderedRing.BoundedFormula α m} (hφ : φ.IsQF) {σ σ' : S → SignType}
    (h : ∀ s ∈ polysG tp φ, σ s = σ' s) : semG tp σ φ ↔ semG tp σ' φ := by
  revert h
  induction hφ with
  | falsum => exact fun _ => Iff.rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      intro h
      show σ _ = 0 ↔ σ' _ = 0
      rw [h _ (Finset.mem_singleton_self _)]
    | rel R ts =>
      intro h
      show σ _ ≠ -1 ↔ σ' _ ≠ -1
      rw [h _ (Finset.mem_singleton_self _)]
  | imp _ _ ih₁ ih₂ =>
    intro h
    exact imp_congr (ih₁ fun s hs => h s (Finset.mem_union_left _ hs))
      (ih₂ fun s hs => h s (Finset.mem_union_right _ hs))

/-- **Quantifier-free formulas are sign conditions.** If the ring map `h` sends the
evaluation `ρ` of each variable to its value, a quantifier-free formula holds iff `semG` holds
for the signs of the images. -/
theorem realize_semG {R : Type*} [LinearOrderedField R] {m : ℕ}
    {φ : orderedRing.BoundedFormula α m} (hφ : φ.IsQF) (ρ : α ⊕ Fin m → S) (h : S →+* R)
    (v : α → R) (xs : Fin m → R) (hρ : ∀ b, h (ρ b) = Sum.elim v xs b) :
    φ.Realize v xs ↔ semG (evalT ρ) (fun s => SignType.sign (h s)) φ := by
  have ht : ∀ t : orderedRing.Term (α ⊕ Fin m), t.realize (Sum.elim v xs) = h (evalT ρ t) := by
    intro t
    rw [realize_eq_evalT, map_evalT]
    congr 1
    funext b
    exact (hρ b).symm
  induction hφ with
  | falsum => exact Iff.rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      show t₁.realize _ = t₂.realize _ ↔ SignType.sign (h (evalT ρ t₁ - evalT ρ t₂)) = 0
      rw [ht, ht, map_sub, sign_eq_zero_iff, sub_eq_zero]
    | rel R ts =>
      show Structure.RelMap R (fun i => (ts i).realize _) ↔
        SignType.sign (h (relT R fun i => evalT ρ (ts i))) ≠ -1
      rcases R with r | r
      · exact Empty.elim r
      · cases r
        show (ts 0).realize _ ≤ (ts 1).realize _ ↔
          SignType.sign (h (evalT ρ (ts 1) - evalT ρ (ts 0))) ≠ -1
        rw [ht, ht, map_sub, Ne, sign_eq_neg_one_iff, not_lt, sub_nonneg]
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

/-! ### Sign atoms -/

/-- The quantifier-free formula "the sign of `t` is `s`". -/
def signF {n : ℕ} (t : orderedRing.Term (α ⊕ Fin n)) : SignType → orderedRing.BoundedFormula α n
  | .zero => BoundedFormula.equal t zeroT
  | .pos => (BoundedFormula.rel (L := orderedRing) (Sum.inr orderRel.le) ![t, zeroT]).not
  | .neg => (BoundedFormula.rel (L := orderedRing) (Sum.inr orderRel.le) ![zeroT, t]).not

lemma isQF_signF {n : ℕ} (t : orderedRing.Term (α ⊕ Fin n)) (s : SignType) :
    (signF t s).IsQF := by
  cases s
  · exact (BoundedFormula.IsAtomic.equal _ _).isQF
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  · exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

lemma realize_signF {R : Type*} [LinearOrderedField R] {n : ℕ} (t : orderedRing.Term (α ⊕ Fin n))
    (s : SignType) (v : α → R) (xs : Fin n → R) :
    (signF t s).Realize v xs ↔ SignType.sign (t.realize (Sum.elim v xs)) = s := by
  have h0 : (zeroT : orderedRing.Term (α ⊕ Fin n)).realize (Sum.elim v xs) = 0 := by
    rw [realize_eq_evalT]; rfl
  cases s
  · show t.realize _ = zeroT.realize _ ↔ _ = 0
    rw [h0, sign_eq_zero_iff]
  · show ¬ ((zeroT : orderedRing.Term (α ⊕ Fin n)).realize (Sum.elim v xs) ≤
        t.realize (Sum.elim v xs)) ↔ SignType.sign (t.realize (Sum.elim v xs)) = -1
    rw [h0, sign_eq_neg_one_iff, not_le]
  · show ¬ (t.realize (Sum.elim v xs) ≤
        (zeroT : orderedRing.Term (α ⊕ Fin n)).realize (Sum.elim v xs)) ↔
        SignType.sign (t.realize (Sum.elim v xs)) = 1
    rw [h0, sign_eq_one_iff, not_le]

/-! ### Finite disjunctions and conjunctions -/

section Combine

variable {L : Language} {γ : Type*} {n : ℕ}

lemma isQF_foldr_sup {l : List (L.BoundedFormula α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊔ ·) ⊥).IsQF := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons φ l ih =>
    exact (h φ (List.mem_cons_self _ _)).sup (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

lemma isQF_foldr_inf {l : List (L.BoundedFormula α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ l ih =>
    exact (h φ (List.mem_cons_self _ _)).inf (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

lemma isQF_iSup [Finite γ] {f : γ → L.BoundedFormula α n} (h : ∀ b, (f b).IsQF) :
    (BoundedFormula.iSup f).IsQF := by
  simp only [BoundedFormula.iSup]
  exact isQF_foldr_sup fun φ hφ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
    exact h b

lemma isQF_iInf [Finite γ] {f : γ → L.BoundedFormula α n} (h : ∀ b, (f b).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  simp only [BoundedFormula.iInf]
  exact isQF_foldr_inf fun φ hφ => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hφ
    exact h b

end Combine

end Tarski
end DefinableSelector
