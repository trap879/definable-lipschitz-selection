import DefinableSelector.UniformFormulas

/-!
# First-order formulas for the hypotheses and conclusion of Theorem 2.1

For a formula `φD` in variables `(w, t, x)` (outer parameters `w ∈ N^P`, family parameter
`t ∈ N^p`, point `x ∈ N^m`) and a polynomial `cE(w)` for the Lipschitz constant:

* `hypF Φ φD cE` says the fibres `D_{w,t} = {x | φD(w,t,x)}` are nonempty, convex, closed and
  bounded, and `t ↦ D_{w,t}` is Hausdorff–Lipschitz with constant `cE(w)` for the `ℓ^∞`
  distances;
* `conclF Φ φD cE C Σ` says `Σ(w, ·, ·)` is the graph of a selection of `D_{w,·}` that is
  Lipschitz with constant `C · cE(w)`.

`realize_hypF` and `realize_conclF` evaluate them in every ordered field whose operations are
defined by `Φ` (`HypSem`, `ConclSem`). Every formula here is built only from `Φ`, `φD` and `Σ`,
so it means the same thing in all such fields.
-/

set_option linter.unusedSectionVars false

namespace DefinableSelector
namespace Transfer

open FirstOrder FirstOrder.Language Set
open DefinableSelector.OMinimal

universe u v

variable {L : Language.{u, v}} (Φ : FieldForms L)

/-! ### Finite conjunctions and placement -/

/-- A finite conjunction. -/
noncomputable def fall {γ ι : Type} [Finite ι] (f : ι → L.Formula γ) : L.Formula γ :=
  BoundedFormula.iInf f

/-- A finite disjunction. -/
noncomputable def fany {γ ι : Type} [Finite ι] (f : ι → L.Formula γ) : L.Formula γ :=
  BoundedFormula.iSup f

@[simp] lemma realize_fall {N : Type*} [L.Structure N] {γ ι : Type} [Finite ι]
    (f : ι → L.Formula γ) (v : γ → N) : (fall f).Realize v ↔ ∀ i, (f i).Realize v :=
  BoundedFormula.realize_iInf f v default

@[simp] lemma realize_fany {N : Type*} [L.Structure N] {γ ι : Type} [Finite ι]
    (f : ι → L.Formula γ) (v : γ → N) : (fany f).Realize v ↔ ∃ i, (f i).Realize v :=
  BoundedFormula.realize_iSup f v default

variable {P p m : ℕ}

/-- `φ` at outer parameters `wv`, family parameter `tv` and point `xv`. -/
def at3 {γ : Type} (φ : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (wv : Fin P → γ) (tv : Fin p → γ)
    (xv : Fin m → γ) : L.Formula γ :=
  φ.relabel (Sum.elim (Sum.elim wv tv) xv)

@[simp] lemma realize_at3 {N : Type*} [L.Structure N] {γ : Type}
    (φ : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (wv : Fin P → γ) (tv : Fin p → γ)
    (xv : Fin m → γ) (v : γ → N) :
    (at3 φ wv tv xv).Realize v ↔ φ.Realize (Sum.elim (Sum.elim (v ∘ wv) (v ∘ tv)) (v ∘ xv)) := by
  have h : v ∘ Sum.elim (Sum.elim wv tv) xv = Sum.elim (Sum.elim (v ∘ wv) (v ∘ tv)) (v ∘ xv) := by
    funext i; rcases i with (i | i) | i <;> rfl
  rw [at3, Formula.realize_relabel, h]

/-- The fibre `{x | φ(w, t, x)}`. -/
def Dfib {N : Type*} [L.Structure N] (φ : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (w : Fin P → N)
    (t : Fin p → N) : Set (Fin m → N) :=
  {x | φ.Realize (Sum.elim (Sum.elim w t) x)}

/-! ### Absolute values and distances -/

/-- The empty admissible class. The `ℓ^∞` lemmas of `OMinimalLipschitz` carry an (unused)
admissible-class argument, which this supplies on any ordered field. -/
noncomputable def emptySectionCompactness (R : Type*) [LinearOrderedField R] :
    DefinableSectionCompactness R where
  Adm := fun _ => False
  exists_coordMin := fun h _ _ => h.elim
  exists_coordMax := fun h _ _ => h.elim
  adm_projSection := fun h _ _ => h

/-- `|e| ≤ f`. -/
noncomputable def absLeF {γ : Type} (e f : PExpr γ) : L.Formula γ :=
  leF Φ (.neg f) e ⊓ leF Φ e f

/-- `e < f`. -/
noncomputable def ltF {γ : Type} (e f : PExpr γ) : L.Formula γ :=
  (leF Φ f e).not

/-- `d = ‖a - b‖_∞`. -/
noncomputable def distF {γ : Type} (ta tb : Fin p → γ) (dv : γ) : L.Formula γ :=
  leF Φ .zero (.var dv) ⊓
    (fall (fun j => absLeF Φ (.sub (.var (ta j)) (.var (tb j))) (.var dv)) ⊓
      (eqF Φ (.var dv) .zero ⊔ fany (fun j => leF Φ (.var dv) (.sub (.var (ta j)) (.var (tb j))) ⊔
        leF Φ (.var dv) (.neg (.sub (.var (ta j)) (.var (tb j)))))))

/-- The `ℓ^∞` distance, characterised by finitely many inequalities. -/
lemma eq_infDistR_iff {N : Type*} [LinearOrderedField N] (a b : Fin p → N) (d : N) :
    (0 ≤ d ∧ (∀ j, |a j - b j| ≤ d) ∧ (d = 0 ∨ ∃ j, d ≤ a j - b j ∨ d ≤ -(a j - b j))) ↔
      d = infDistR a b := by
  letI := emptySectionCompactness N
  constructor
  · rintro ⟨h0, hle, hor⟩
    refine le_antisymm ?_ ((infDistR_le_iff h0).mpr hle)
    rcases hor with rfl | ⟨j, hj⟩
    · exact infDistR_nonneg a b
    · exact (le_abs.mpr hj).trans (abs_sub_le_infDistR a b j)
  · rintro rfl
    refine ⟨infDistR_nonneg a b, fun j => abs_sub_le_infDistR a b j, ?_⟩
    by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
    · right
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne (fun i => |a i - b i|)
      refine ⟨j, le_abs.mp (le_of_eq ?_)⟩
      simp only [infDistR, hne, dite_true]; exact hj
    · left; simp only [infDistR, hne, dite_false]

section Realize

variable {Φ} {N : Type*} [LinearOrderedField N] [L.Structure N] (hN : DefinesField Φ N)
include hN

lemma realize_absLeF {γ : Type} (e f : PExpr γ) (v : γ → N) :
    (absLeF Φ e f).Realize v ↔ |e.eval v| ≤ f.eval v := by
  simp only [absLeF, Formula.realize_inf, realize_leF hN, PExpr.eval, abs_le]

lemma realize_ltF {γ : Type} (e f : PExpr γ) (v : γ → N) :
    (ltF Φ e f).Realize v ↔ e.eval v < f.eval v := by
  simp only [ltF, Formula.realize_not, realize_leF hN, not_le]

lemma realize_distF {γ : Type} (ta tb : Fin p → γ) (dv : γ) (v : γ → N) :
    (distF Φ ta tb dv).Realize v ↔ v dv = infDistR (v ∘ ta) (v ∘ tb) := by
  rw [← eq_infDistR_iff]
  simp only [distF, Formula.realize_inf, Formula.realize_sup, realize_fall, realize_fany,
    realize_leF hN, realize_eqF hN, realize_absLeF hN, PExpr.eval, PExpr.eval_sub,
    Function.comp_apply]

end Realize

/-! ### The hypotheses -/

variable (φD : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m)) (cE : PExpr (Fin P))

/-- The fibres are nonempty. -/
noncomputable def nonemptyF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) (Formula.iExs (Fin m) φD)

/-- The fibres are convex. Variables: `t`, then `x`, `y`, then `(a, b)`, then `z`. -/
noncomputable def convexF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) <| Formula.iAlls (Fin m) <| Formula.iAlls (Fin m) <|
    Formula.iAlls (Fin 2) <|
      (at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
          (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) (fun k => Sum.inl (Sum.inl (Sum.inr k))) ⊓
        (at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
          (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) (fun k => Sum.inl (Sum.inr k)) ⊓
        (leF Φ .zero (.var (Sum.inr 0)) ⊓ (leF Φ .zero (.var (Sum.inr 1)) ⊓
          eqF Φ (.add (.var (Sum.inr 0)) (.var (Sum.inr 1))) .one)))).imp <|
      Formula.iExs (Fin m) <|
        fall (fun k => eqF Φ (.var (Sum.inr k))
          (.add (.mul (.var (Sum.inl (Sum.inr 0))) (.var (Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))))
            (.mul (.var (Sum.inl (Sum.inr 1))) (.var (Sum.inl (Sum.inl (Sum.inr k))))))) ⊓
        at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
          (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))) Sum.inr

/-- The fibres are closed: outside each fibre point `y` there is `ε > 0` whose box misses it. -/
noncomputable def closedF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) <| Formula.iAlls (Fin m) <|
    (at3 φD (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr j)) Sum.inr).not.imp <|
      Formula.iExs (Fin 1) <|
        ltF Φ .zero (.var (Sum.inr 0)) ⊓
        Formula.iAlls (Fin m)
          ((at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
              (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) Sum.inr).imp <|
            fany fun k =>
              (ltF Φ (.sub (.var (Sum.inl (Sum.inl (Sum.inr k)))) (.var (Sum.inl (Sum.inr 0))))
                  (.var (Sum.inr k)) ⊓
                ltF Φ (.var (Sum.inr k))
                  (.add (.var (Sum.inl (Sum.inl (Sum.inr k)))) (.var (Sum.inl (Sum.inr 0))))).not)

/-- The fibres are bounded. -/
noncomputable def boundedF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) <| Formula.iExs (Fin 1) <| Formula.iAlls (Fin m) <|
    (at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl i))) (fun j => Sum.inl (Sum.inl (Sum.inr j)))
        Sum.inr).imp <|
      fall fun k => absLeF Φ (.var (Sum.inr k)) (.var (Sum.inl (Sum.inr 0)))

/-- The fibres move Hausdorff–Lipschitz with constant `cE(w)`. Variables: `(t, t')`, then `d`,
then a point and its partner. -/
noncomputable def lipF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p ⊕ Fin p) <| Formula.iExs (Fin 1) <|
    distF Φ (fun j => Sum.inl (Sum.inr (Sum.inl j))) (fun j => Sum.inl (Sum.inr (Sum.inr j)))
        (Sum.inr 0) ⊓
      (Formula.iAlls (Fin m)
        ((at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl i))) (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))
            Sum.inr).imp <|
          Formula.iExs (Fin m) <|
            at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
                (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr j))))) Sum.inr ⊓
              fall fun k => absLeF Φ (.sub (.var (Sum.inl (Sum.inr k))) (.var (Sum.inr k)))
                (.mul ((cE.map fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
                  (.var (Sum.inl (Sum.inl (Sum.inr 0)))))) ⊓
      Formula.iAlls (Fin m)
        ((at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl i))) (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr j))))
            Sum.inr).imp <|
          Formula.iExs (Fin m) <|
            at3 φD (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
                (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))) Sum.inr ⊓
              fall fun k => absLeF Φ (.sub (.var (Sum.inl (Sum.inr k))) (.var (Sum.inr k)))
                (.mul ((cE.map fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))
                  (.var (Sum.inl (Sum.inl (Sum.inr 0)))))))

/-- All hypotheses. -/
noncomputable def hypF : L.Formula (Fin P) :=
  leF Φ .zero cE ⊓ (nonemptyF φD ⊓ (convexF Φ φD ⊓ (closedF Φ φD ⊓ (boundedF Φ φD ⊓ lipF Φ φD cE))))

/-- The hypotheses, in an ordered field. -/
structure HypSem {N : Type*} [LinearOrderedField N] [L.Structure N] (w : Fin P → N) : Prop where
  c_nonneg : 0 ≤ cE.eval w
  nonempty : ∀ t, (Dfib φD w t).Nonempty
  convex : ∀ t, Convex N (Dfib φD w t)
  closed : ∀ t, ∀ y ∉ Dfib φD w t, ∃ ε : N, 0 < ε ∧
    ∀ x ∈ Dfib φD w t, ∃ k, ¬ (y k - ε < x k ∧ x k < y k + ε)
  bounded : ∀ t, ∃ R : N, ∀ x ∈ Dfib φD w t, ∀ k, |x k| ≤ R
  lip : ∀ t t', HausdorffLeR (Dfib φD w t) (Dfib φD w t') (cE.eval w * infDistR t t')

/-! ### The conclusion -/

variable (Cq : ℚ) (Sg : L.Formula ((Fin P ⊕ Fin p) ⊕ Fin m))

/-- `Sg(w, t, ·)` has exactly one point for every `t`. -/
noncomputable def funcF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) <| Formula.iExs (Fin m) Sg ⊓
    Formula.iAlls (Fin m ⊕ Fin m)
      ((at3 Sg (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr j)) (fun k => Sum.inr (Sum.inl k)) ⊓
          at3 Sg (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr j)) (fun k => Sum.inr (Sum.inr k))).imp
        (fall fun k => eqF Φ (.var (Sum.inr (Sum.inl k))) (.var (Sum.inr (Sum.inr k)))))

/-- `Sg` selects points of the fibres. -/
noncomputable def selF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p) <| Formula.iAlls (Fin m) (Sg.imp φD)

/-- `Sg` is Lipschitz with constant `Cq · cE(w)`. -/
noncomputable def slipF : L.Formula (Fin P) :=
  Formula.iAlls (Fin p ⊕ Fin p) <| Formula.iAlls (Fin m ⊕ Fin m) <|
    (at3 Sg (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr (Sum.inl j)))
        (fun k => Sum.inr (Sum.inl k)) ⊓
      at3 Sg (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr (Sum.inr j)))
        (fun k => Sum.inr (Sum.inr k))).imp <|
    Formula.iExs (Fin 1) <|
      distF Φ (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))
          (fun j => Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) (Sum.inr 0) ⊓
        fall fun k => absLeF Φ (.sub (.var (Sum.inl (Sum.inr (Sum.inl k))))
            (.var (Sum.inl (Sum.inr (Sum.inr k)))))
          (.mul (.rat Cq) (.mul (cE.map fun i => Sum.inl (Sum.inl (Sum.inl i))) (.var (Sum.inr 0))))

/-- All conclusions. -/
noncomputable def conclF : L.Formula (Fin P) :=
  funcF Φ Sg ⊓ (selF φD Sg ⊓ slipF Φ cE Cq Sg)

/-- The conclusion, in an ordered field. -/
structure ConclSem {N : Type*} [LinearOrderedField N] [L.Structure N] (w : Fin P → N) : Prop where
  func : ∀ t, ∃! y, y ∈ Dfib Sg w t
  sel : ∀ t, Dfib Sg w t ⊆ Dfib φD w t
  lip : ∀ t t' y y', y ∈ Dfib Sg w t → y' ∈ Dfib Sg w t' →
    infDistR y y' ≤ (Cq : N) * cE.eval w * infDistR t t'

/-! ### Evaluation of the formulas -/

section RealizeAll

variable {Φ φD cE Cq Sg} {N : Type*} [LinearOrderedField N] [L.Structure N] (hN : DefinesField Φ N)
include hN

lemma realize_nonemptyF (w : Fin P → N) :
    (nonemptyF φD).Realize w ↔ ∀ t, (Dfib φD w t).Nonempty := by
  simp only [nonemptyF, Formula.realize_iAlls, Formula.realize_iExs]
  rfl

lemma realize_convexF (w : Fin P → N) :
    (convexF Φ φD).Realize w ↔ ∀ t, Convex N (Dfib φD w t) := by
  simp only [convexF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    realize_at3, realize_leF hN, realize_eqF hN, Formula.realize_iExs, realize_fall, PExpr.eval,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun t => ⟨fun h x hx y hy a b ha hb hab => ?_, fun h x y ab hxy => ?_⟩
  · obtain ⟨z, hz, hzD⟩ := h x y ![a, b] ⟨hx, hy, ha, hb, hab⟩
    have : z = a • x + b • y := funext fun k => by simpa using hz k
    rw [← this]; exact hzD
  · obtain ⟨hx, hy, ha, hb, hab⟩ := hxy
    exact ⟨ab 0 • x + ab 1 • y, fun k => by simp, h hx hy ha hb hab⟩

lemma realize_closedF (w : Fin P → N) :
    (closedF Φ φD).Realize w ↔ ∀ t, ∀ y ∉ Dfib φD w t, ∃ ε : N, 0 < ε ∧
      ∀ x ∈ Dfib φD w t, ∃ k, ¬ (y k - ε < x k ∧ x k < y k + ε) := by
  simp only [closedF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_not, realize_at3, realize_ltF hN, Formula.realize_iExs, realize_fany,
    PExpr.eval, PExpr.eval_sub, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun t => forall_congr' fun y => imp_congr_right fun _ =>
    ⟨fun ⟨e, he⟩ => ⟨e 0, he⟩, fun ⟨ε, hε⟩ => ⟨fun _ => ε, hε⟩⟩

lemma realize_boundedF (w : Fin P → N) :
    (boundedF Φ φD).Realize w ↔ ∀ t, ∃ R : N, ∀ x ∈ Dfib φD w t, ∀ k, |x k| ≤ R := by
  simp only [boundedF, Formula.realize_iAlls, Formula.realize_imp, realize_at3,
    Formula.realize_iExs, realize_fall, realize_absLeF hN, PExpr.eval, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  exact forall_congr' fun t => ⟨fun ⟨e, he⟩ => ⟨e 0, he⟩, fun ⟨R, hR⟩ => ⟨fun _ => R, hR⟩⟩

lemma realize_lipF (w : Fin P → N) (hc : 0 ≤ cE.eval w) :
    (lipF Φ φD cE).Realize w ↔
      ∀ t t', HausdorffLeR (Dfib φD w t) (Dfib φD w t') (cE.eval w * infDistR t t') := by
  letI := emptySectionCompactness N
  simp only [lipF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf, realize_at3,
    Formula.realize_iExs, realize_fall, realize_absLeF hN, realize_distF hN, PExpr.eval,
    PExpr.eval_sub, PExpr.eval_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have key : ∀ t t' : Fin p → N, (∃ d : Fin 1 → N, d 0 = infDistR t t' ∧
      (∀ x : Fin m → N, x ∈ Dfib φD w t → ∃ y, y ∈ Dfib φD w t' ∧
        ∀ k, |x k - y k| ≤ cE.eval w * d 0) ∧
      (∀ y : Fin m → N, y ∈ Dfib φD w t' → ∃ x, x ∈ Dfib φD w t ∧
        ∀ k, |y k - x k| ≤ cE.eval w * d 0)) ↔
      HausdorffLeR (Dfib φD w t) (Dfib φD w t') (cE.eval w * infDistR t t') := by
    intro t t'
    have hδ : 0 ≤ cE.eval w * infDistR t t' := mul_nonneg hc (infDistR_nonneg t t')
    constructor
    · rintro ⟨d, hd, h1, h2⟩
      rw [hd] at h1 h2
      exact ⟨fun x hx => let ⟨y, hy, hk⟩ := h1 x hx; ⟨y, hy, (infDistR_le_iff hδ).mpr hk⟩,
        fun y hy => let ⟨x, hx, hk⟩ := h2 y hy; ⟨x, hx, (infDistR_le_iff hδ).mpr hk⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ => infDistR t t', rfl,
        fun x hx => let ⟨y, hy, hk⟩ := h1 x hx; ⟨y, hy, (infDistR_le_iff hδ).mp hk⟩,
        fun y hy => let ⟨x, hx, hk⟩ := h2 y hy; ⟨x, hx, (infDistR_le_iff hδ).mp hk⟩⟩
  constructor
  · intro h t t'
    exact (key t t').mp (h (Sum.elim t t'))
  · intro h tt
    have := (key (fun j => tt (Sum.inl j)) (fun j => tt (Sum.inr j))).mpr (h _ _)
    exact this

theorem realize_hypF (w : Fin P → N) : (hypF Φ φD cE).Realize w ↔ HypSem φD cE w := by
  simp only [hypF, Formula.realize_inf, realize_leF hN, PExpr.eval]
  rw [realize_nonemptyF hN, realize_convexF hN, realize_closedF hN, realize_boundedF hN]
  constructor
  · rintro ⟨hc, h1, h2, h3, h4, h5⟩
    exact ⟨hc, h1, h2, h3, h4, (realize_lipF hN w hc).mp h5⟩
  · rintro ⟨hc, h1, h2, h3, h4, h5⟩
    exact ⟨hc, h1, h2, h3, h4, (realize_lipF hN w hc).mpr h5⟩

lemma realize_funcF (w : Fin P → N) :
    (funcF Φ Sg).Realize w ↔ ∀ t, ∃! y, y ∈ Dfib Sg w t := by
  simp only [funcF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf, realize_at3,
    Formula.realize_iExs, realize_fall, realize_eqF hN, PExpr.eval, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  refine forall_congr' fun t => ⟨fun ⟨⟨y, hy⟩, h⟩ => ⟨y, hy, fun y' hy' => ?_⟩,
    fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, fun yy hyy => ?_⟩⟩
  · exact funext fun k => h (Sum.elim y' y) ⟨hy', hy⟩ k
  · intro k
    have h1 := h _ hyy.1
    have h2 := h _ hyy.2
    exact congrFun (h1.trans h2.symm) k

lemma realize_selF (w : Fin P → N) :
    (selF φD Sg).Realize w ↔ ∀ t, Dfib Sg w t ⊆ Dfib φD w t := by
  simp only [selF, Formula.realize_iAlls, Formula.realize_imp]
  rfl

lemma realize_slipF (w : Fin P → N) (hc : 0 ≤ cE.eval w) (hCq : 0 ≤ Cq) :
    (slipF Φ cE Cq Sg).Realize w ↔ ∀ t t' y y', y ∈ Dfib Sg w t → y' ∈ Dfib Sg w t' →
      infDistR y y' ≤ (Cq : N) * cE.eval w * infDistR t t' := by
  letI := emptySectionCompactness N
  simp only [slipF, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf, realize_at3,
    Formula.realize_iExs, realize_fall, realize_absLeF hN, realize_distF hN, PExpr.eval,
    PExpr.eval_sub, PExpr.eval_map, PExpr.eval_rat, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  have hC : (0 : N) ≤ Cq := by exact_mod_cast hCq
  have key : ∀ (t t' : Fin p → N) (y y' : Fin m → N),
      (∃ d : Fin 1 → N, d 0 = infDistR t t' ∧ ∀ k, |y k - y' k| ≤ (Cq : N) * (cE.eval w * d 0)) ↔
        infDistR y y' ≤ (Cq : N) * cE.eval w * infDistR t t' := by
    intro t t' y y'
    have hδ : 0 ≤ (Cq : N) * cE.eval w * infDistR t t' :=
      mul_nonneg (mul_nonneg hC hc) (infDistR_nonneg t t')
    rw [infDistR_le_iff hδ]
    constructor
    · rintro ⟨d, hd, hk⟩ k; rw [hd] at hk; linarith [hk k]
    · intro hk; exact ⟨fun _ => infDistR t t', rfl, fun k => by linarith [hk k]⟩
  constructor
  · intro h t t' y y' hy hy'
    exact (key t t' y y').mp (h (Sum.elim t t') (Sum.elim y y') ⟨hy, hy'⟩)
  · intro h tt yy hyy
    exact (key _ _ _ _).mpr (h _ _ _ _ hyy.1 hyy.2)

theorem realize_conclF (w : Fin P → N) (hc : 0 ≤ cE.eval w) (hCq : 0 ≤ Cq) :
    (conclF Φ φD cE Cq Sg).Realize w ↔ ConclSem φD cE Cq Sg w := by
  simp only [conclF, Formula.realize_inf]
  rw [realize_funcF hN, realize_selF hN, realize_slipF hN w hc hCq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

end RealizeAll

/-! ### The transfer sentence -/

/-- **The transfer sentence:** for all outer parameters, the hypotheses imply that `Sg` is the
graph of a Lipschitz selection. -/
noncomputable def transferSentence : L.Sentence :=
  Formula.iAlls (Fin P) (((hypF Φ φD cE).imp (conclF Φ φD cE Cq Sg)).relabel Sum.inr)

theorem realize_transferSentence {N : Type*} [LinearOrderedField N] [L.Structure N]
    (hN : DefinesField Φ N) (hCq : 0 ≤ Cq) :
    N ⊨ transferSentence Φ φD cE Cq Sg ↔
      ∀ w : Fin P → N, HypSem φD cE w → ConclSem φD cE Cq Sg w := by
  simp only [transferSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp]
  refine forall_congr' fun w => ?_
  have hw : (fun a => Sum.elim (default : Empty → N) w a) ∘ Sum.inr = w := rfl
  rw [hw, realize_hypF hN]
  exact ⟨fun h hH => (realize_conclF hN w hH.c_nonneg hCq).mp (h hH),
    fun h hH => (realize_conclF hN w hH.c_nonneg hCq).mpr (h hH)⟩

end Transfer
end DefinableSelector
