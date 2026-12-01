import DefinableSelector.PolytopeDefinable

/-!
# Theorem 2.1 in every definably complete expansion of an ordered field

Let `R` be a linearly ordered field with an `L`-structure in which `+`, `·` and `≤` are definable.
`R` is *definably complete* (`DefinablyComplete`) when every nonempty definable subset of `R` that
is bounded above has a least upper bound. Every expansion of `ℝ` and every o-minimal expansion of
an ordered field (`definablyComplete_of_oMinimal`) is definably complete; no Archimedean or
saturation hypothesis is involved.

The admissible class is `Adm`: definable (with parameters), closed (`IsClosedR`, the
order-topology condition written as a closure condition), bounded (`IsBddR`) and convex. Two
statements are proved together by induction on the dimension `k`:

* `NestedProp k`: a definable family `(T_ε)_{ε > 0}` of nonempty closed bounded convex subsets of
  `R^k`, nested as `ε` decreases, has a point in every `T_ε`. For `k + 1`: let `t` be the supremum
  of the minima of the first coordinate on `T_ε`; convexity puts a point with first coordinate `t`
  in every `T_ε`, and the fibres over `t` form a nested family in `R^k`.
* `MinProp k`: a nonempty closed bounded convex definable subset of `R^k` attains each coordinate
  minimum. For `k + 1` and coordinate `i`: let `c` be the infimum of `x_i`; the closures of the
  projections of `S ∩ {x_i ≤ c + ε}` form a nested family in `R^k`, and a common point `y` gives
  `(c, y) ∈ S` by closedness.

`dcSectionCompactness` is the resulting instance of the admissible-set interface, and
`theorem_2_1_definablyComplete` is Theorem 2.1 for every definable family of nonempty closed
bounded convex sets with a Hausdorff–Lipschitz parametrization. `theorem_2_1_oMinimal` states it
for o-minimal expansions, with o-minimality (`IsOMinimal`: every definable subset of `R` is a finite
union of points and open intervals with endpoints in `R ∪ {±∞}`) as the only hypothesis.
-/

namespace DefinableSelector
namespace OMinimal
namespace DefComplete

open Set FirstOrder FirstOrder.Language RealDefinability
open scoped Pointwise

set_option linter.unusedSectionVars false

universe u v

variable {R : Type*} [LinearOrderedField R] {L : Language.{u, v}} [L.Structure R]

/-! ### Definitions -/

variable (R L) in
/-- **Definable completeness:** every nonempty definable subset of `R` that is bounded above has a
least upper bound. -/
def DefinablyComplete : Prop :=
  ∀ s : Set R, DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ s) → s.Nonempty → BddAbove s →
    ∃ c, IsLUB s c

/-- Closedness for the order topology of `R^k`: a point approximated by points of `S` in every box
of positive radius lies in `S`. -/
def IsClosedR {k : ℕ} (S : Set (Fin k → R)) : Prop :=
  ∀ y : Fin k → R, (∀ δ : R, 0 < δ → ∃ x ∈ S, ∀ j, |x j - y j| < δ) → y ∈ S

/-- Boundedness in `R^k`. -/
def IsBddR {k : ℕ} (S : Set (Fin k → R)) : Prop :=
  ∃ B : R, ∀ x ∈ S, ∀ j, |x j| ≤ B

variable (L) in
/-- The admissible class: definable with parameters, closed, bounded and convex. -/
def Adm {k : ℕ} (S : Set (Fin k → R)) : Prop :=
  (univ : Set R).Definable L S ∧ IsClosedR S ∧ IsBddR S ∧ Convex R S

variable (L) in
/-- A definable family `(T_ε)_{ε > 0}` of nonempty closed bounded convex sets, nested as `ε`
decreases. -/
structure AdmFamily {k : ℕ} (T : R → Set (Fin k → R)) : Prop where
  definable : DPred L (univ : Set R)
    (fun v : Fin 1 ⊕ Fin k → R => (fun j => v (Sum.inr j)) ∈ T (v (Sum.inl 0)))
  nonempty : ∀ ε, 0 < ε → (T ε).Nonempty
  closed : ∀ ε, 0 < ε → IsClosedR (T ε)
  bdd : ∀ ε, 0 < ε → IsBddR (T ε)
  convex : ∀ ε, 0 < ε → Convex R (T ε)
  mono : ∀ ε ε', 0 < ε → ε ≤ ε' → T ε ⊆ T ε'

variable (R L) in
/-- Nested definable families in `R^k` have a common point. -/
def NestedProp (k : ℕ) : Prop :=
  ∀ T : R → Set (Fin k → R), AdmFamily L T → ∃ y, ∀ ε, 0 < ε → y ∈ T ε

variable (R L) in
/-- Admissible sets in `R^k` attain their coordinate minima. -/
def MinProp (k : ℕ) : Prop :=
  ∀ S : Set (Fin k → R), Adm L S → S.Nonempty → ∀ i, ∃ x ∈ S, ∀ y ∈ S, x i ≤ y i

@[simp] lemma insertCoordR_same {n : ℕ} (i : Fin (n + 1)) (c : R) (u : Fin n → R) :
    insertCoordR i c u i = c :=
  Fin.insertNth_apply_same _ _ _

@[simp] lemma insertCoordR_succAbove {n : ℕ} (i : Fin (n + 1)) (c : R) (u : Fin n → R)
    (j : Fin n) : insertCoordR i c u (i.succAbove j) = u j :=
  Fin.insertNth_apply_succAbove _ _ _ _

/-! ### The definability calculus over all parameters -/

section Calculus

variable {α : Type}

lemma fin_one_fun (w : Fin 1 → R) : (fun _ : Fin 1 => w 0) = w :=
  funext fun j => by rw [Fin.fin_one_eq_zero j]

lemma dfn_const (c : R) : DFn L (univ : Set R) (fun _ : α → R => c) :=
  Polytope.dfn_const' (mem_univ c)

/-- An existential quantifier over one real variable. -/
lemma DPred.exists1 {A : Set R} [Finite α] {P : (α ⊕ Fin 1 → R) → Prop} (h : DPred L A P) :
    DPred L A (fun v => ∃ r : R, P (Sum.elim v (fun _ => r))) := by
  refine h.exists.congr fun v => ⟨fun ⟨w, hw⟩ => ⟨w 0, ?_⟩, fun ⟨r, hr⟩ => ⟨_, hr⟩⟩
  rwa [fin_one_fun w]

/-- A universal quantifier over one real variable. -/
lemma DPred.forall1 {A : Set R} [Finite α] {P : (α ⊕ Fin 1 → R) → Prop} (h : DPred L A P) :
    DPred L A (fun v => ∀ r : R, P (Sum.elim v (fun _ => r))) := by
  refine h.forall.congr fun v => ⟨fun hw r => hw _, fun hr w => ?_⟩
  rw [← fin_one_fun w]
  exact hr _

/-- Membership of a vector of definable functions in a definable set. -/
lemma dpred_mem [Finite α] {n : ℕ} {S : Set (Fin n → R)} (hS : (univ : Set R).Definable L S)
    {φ : Fin n → (α → R) → R} (hφ : ∀ j, DFn L (univ : Set R) (φ j)) :
    DPred L (univ : Set R) (fun v => (fun j => φ j v) ∈ S) :=
  DPred.subst (Q := fun x => x ∈ S) hS hφ

/-- Membership in a member of a definable family, with definable index and coordinates. -/
lemma AdmFamily.dpred_mem {k : ℕ} {T : R → Set (Fin k → R)} (hT : AdmFamily L T) [Finite α]
    {e : (α → R) → R} (he : DFn L (univ : Set R) e) {φ : Fin k → (α → R) → R}
    (hφ : ∀ j, DFn L (univ : Set R) (φ j)) :
    DPred L (univ : Set R) (fun v => (fun j => φ j v) ∈ T (e v)) :=
  (DPred.subst hT.definable (φ := Sum.elim (fun _ => e) φ) fun b => by
    cases b with
    | inl _ => exact he
    | inr j => exact hφ j).congr fun _ => Iff.rfl

lemma dfn_insertCoordR [Finite α] {n : ℕ} (i : Fin (n + 1)) (c : R) {φ : Fin n → (α → R) → R}
    (hφ : ∀ j, DFn L (univ : Set R) (φ j)) (j' : Fin (n + 1)) :
    DFn L (univ : Set R) (fun v => insertCoordR i c (fun j => φ j v) j') := by
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j'
  · exact (dfn_const c).congr fun v => (insertCoordR_same _ _ _).symm
  · exact (hφ j).congr fun v => (insertCoordR_succAbove i c (fun j => φ j v) j).symm

variable (hF : FieldDef L (univ : Set R))
include hF

lemma dpred_le_fn [Finite α] {f g : (α → R) → R} (hf : DFn L (univ : Set R) f)
    (hg : DFn L (univ : Set R) g) : DPred L (univ : Set R) (fun v => f v ≤ g v) :=
  (DPred.subst₂ (dpred_le hF (0 : Fin 2) 1) hf hg).congr fun v => by simp

lemma dpred_lt_fn [Finite α] {f g : (α → R) → R} (hf : DFn L (univ : Set R) f)
    (hg : DFn L (univ : Set R) g) : DPred L (univ : Set R) (fun v => f v < g v) :=
  (DPred.subst₂ (dpred_le hF (1 : Fin 2) 0) hf hg).not.congr fun v => by simp

lemma dpred_abs_lt [Finite α] {f g h : (α → R) → R} (hf : DFn L (univ : Set R) f)
    (hg : DFn L (univ : Set R) g) (hh : DFn L (univ : Set R) h) :
    DPred L (univ : Set R) (fun v => |f v - g v| < h v) :=
  ((dpred_lt_fn hF (DFn.sub hF hf hg) hh).and (dpred_lt_fn hF (DFn.sub hF hg hf) hh)).congr
    fun _ => abs_sub_lt_iff.symm

end Calculus

/-! ### Sections, reflections and slices of admissible sets -/

section Sections

variable {n : ℕ} {S : Set (Fin (n + 1) → R)}

lemma image_removeNth_eq (S : Set (Fin (n + 1) → R)) (i : Fin (n + 1)) (c : R) :
    Fin.removeNth i '' (S ∩ {x | x i = c}) = {y | insertCoordR i c y ∈ S} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
    show insertCoordR i c (Fin.removeNth i x) ∈ S
    rw [← hxi]
    unfold insertCoordR
    rwa [Fin.insertNth_self_removeNth]
  · intro h
    exact ⟨_, ⟨h, by simp⟩, by simp [insertCoordR]⟩

lemma isClosedR_sec (hS : IsClosedR S) (i : Fin (n + 1)) (c : R) :
    IsClosedR {y | insertCoordR i c y ∈ S} := by
  intro y hy
  apply hS
  intro δ hδ
  obtain ⟨y', hy', h⟩ := hy δ hδ
  refine ⟨_, hy', fun j' => ?_⟩
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j'
  · simp [hδ]
  · simpa using h j

lemma isBddR_sec (hS : IsBddR S) (i : Fin (n + 1)) (c : R) :
    IsBddR {y | insertCoordR i c y ∈ S} := by
  obtain ⟨B, hB⟩ := hS
  exact ⟨B, fun y hy j => by simpa using hB _ hy (i.succAbove j)⟩

lemma convex_sec (hS : Convex R S) (i : Fin (n + 1)) (c : R) :
    Convex R {y | insertCoordR i c y ∈ S} := by
  intro y hy z hz a b ha hb hab
  show insertCoordR i c (a • y + b • z) ∈ S
  convert hS hy hz ha hb hab using 1
  funext j'
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j'
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, insertCoordR_same]
    rw [← add_mul, hab, one_mul]
  · simp

lemma definable_sec (hS : (univ : Set R).Definable L S) (i : Fin (n + 1)) (c : R) :
    (univ : Set R).Definable L {y : Fin n → R | insertCoordR i c y ∈ S} :=
  show DPred L (univ : Set R) (fun y : Fin n → R => insertCoordR i c y ∈ S) from
    (dpred_mem hS (dfn_insertCoordR i c (φ := fun j y => y j) fun j => dfn_var j)).congr
      fun _ => Iff.rfl

lemma Adm.sec (hS : Adm L S) (i : Fin (n + 1)) (c : R) : Adm L {y | insertCoordR i c y ∈ S} :=
  ⟨definable_sec hS.1 i c, isClosedR_sec hS.2.1 i c, isBddR_sec hS.2.2.1 i c,
    convex_sec hS.2.2.2 i c⟩

/-- Reflection `x ↦ -x` preserves admissibility. -/
lemma Adm.neg (hF : FieldDef L (univ : Set R)) {k : ℕ} {S : Set (Fin k → R)} (hS : Adm L S) :
    Adm L (-S) := by
  refine ⟨?_, fun y hy => ?_, ?_, hS.2.2.2.neg⟩
  · refine show DPred L (univ : Set R) (fun v : Fin k → R => v ∈ -S) from
      (dpred_mem hS.1 (φ := fun j v => 0 - v j)
        fun j => DFn.sub hF (dfn_zero hF) (dfn_var j)).congr fun v => ?_
    have e : (fun j => 0 - v j) = -v := by funext j; simp
    rw [e, Set.mem_neg]
  · rw [Set.mem_neg]
    apply hS.2.1
    intro δ hδ
    obtain ⟨x, hx, h⟩ := hy δ hδ
    refine ⟨-x, Set.mem_neg.1 hx, fun j => ?_⟩
    have e : (-x) j - (-y) j = -(x j - y j) := by simp only [Pi.neg_apply]; ring
    rw [e, abs_neg]
    exact h j
  · obtain ⟨B, hB⟩ := hS.2.2.1
    exact ⟨B, fun x hx j => by simpa using hB _ (Set.mem_neg.1 hx) j⟩

end Sections

/-- A convex set meets every hyperplane `x_i = t` lying between two of its points. -/
lemma exists_coord_eq_of_convex {n : ℕ} {S : Set (Fin n → R)} (hS : Convex R S)
    {x y : Fin n → R} (hx : x ∈ S) (hy : y ∈ S) (i : Fin n) {t : R} (h1 : x i ≤ t)
    (h2 : t ≤ y i) : ∃ z ∈ S, z i = t := by
  have hc : Convex R ((fun z : Fin n → R => z i) '' S) :=
    hS.linear_image (LinearMap.proj (R := R) (φ := fun _ : Fin n => R) i)
  obtain ⟨z, hz, rfl⟩ := (convex_iff_ordConnected.1 hc).out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h1, h2⟩
  exact ⟨z, hz, rfl⟩

/-- A convex combination of two numbers below `δ` in absolute value is below `δ`. -/
lemma abs_convex_comb_lt {a b u w δ : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| < δ) (hw : |w| < δ) : |a * u + b * w| < δ := by
  calc |a * u + b * w| ≤ |a * u| + |b * w| := abs_add _ _
    _ = a * |u| + b * |w| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * max |u| |w| + b * max |u| |w| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max |u| |w| := by rw [← add_mul, hab, one_mul]
    _ < δ := max_lt hu hw

/-! ### Infima, slices and the first induction step -/

section Induction

variable (hF : FieldDef L (univ : Set R)) (hDC : DefinablyComplete R L)
include hF

omit hF in
/-- A definable family, evaluated at one index, is admissible. -/
lemma AdmFamily.adm {k : ℕ} {T : R → Set (Fin k → R)} (hT : AdmFamily L T) {ε : R}
    (hε : 0 < ε) : Adm L (T ε) :=
  ⟨(DPred.subst hT.definable (φ := Sum.elim (fun _ _ => ε) (fun j v => v j)) fun b => by
      cases b with
      | inl _ => exact dfn_const ε
      | inr j => exact dfn_var j :
      DPred L (univ : Set R) (fun v : Fin k → R => v ∈ T ε)),
    hT.closed ε hε, hT.bdd ε hε, hT.convex ε hε⟩

omit hF in
/-- Coordinate values of a definable set form a definable subset of `R`. -/
lemma dpred_coord_image {n : ℕ} {S : Set (Fin n → R)} (hS : (univ : Set R).Definable L S)
    (i : Fin n) : DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ (fun x => x i) '' S) := by
  have h1 : DPred L (univ : Set R) (fun w : Fin 1 ⊕ Fin n → R => (fun j => w (Sum.inr j)) ∈ S) :=
    dpred_mem hS fun j => dfn_var (Sum.inr j)
  have h2 : DPred L (univ : Set R) (fun w : Fin 1 ⊕ Fin n → R => w (Sum.inr i) = w (Sum.inl 0)) :=
    dpred_eq _ _
  exact (h1.and h2).exists.congr fun v => Iff.rfl

include hDC in
/-- **Definable greatest lower bounds**, by reflection. -/
lemma exists_isGLB {s : Set R} (hs : DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ s))
    (hne : s.Nonempty) (hb : BddBelow s) : ∃ c, IsGLB s c := by
  have hs' : DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ -s) :=
    (DPred.subst hs (φ := fun _ v => 0 - v 0)
      fun _ => DFn.sub hF (dfn_zero hF) (dfn_var 0)).congr fun v => by simp [Set.mem_neg]
  obtain ⟨c, hc⟩ := hDC (-s) hs' (Set.nonempty_neg.2 hne) (bddAbove_neg.2 hb)
  exact ⟨-c, isLUB_neg.1 hc⟩

/-- Maxima from minima, by reflection. -/
lemma exists_coordMax_of {k : ℕ} (hM : MinProp R L k) {S : Set (Fin k → R)} (hS : Adm L S)
    (hne : S.Nonempty) (i : Fin k) : ∃ x ∈ S, ∀ y ∈ S, y i ≤ x i := by
  obtain ⟨x, hx, hmin⟩ := hM (-S) (hS.neg hF) (Set.nonempty_neg.2 hne) i
  refine ⟨-x, Set.mem_neg.1 hx, fun y hy => ?_⟩
  have := hmin (-y) (by rwa [Set.mem_neg, neg_neg])
  simp only [Pi.neg_apply] at this ⊢
  linarith

/-- The closure of the projection, forgetting coordinate `i`, of `S ∩ {x_i ≤ c + ε}`. -/
def slab {k : ℕ} (S : Set (Fin (k + 1) → R)) (i : Fin (k + 1)) (c ε : R) : Set (Fin k → R) :=
  {y | ∀ δ : R, 0 < δ → ∃ x ∈ S, x i ≤ c + ε ∧ ∀ j, |x (i.succAbove j) - y j| < δ}

omit hF in
lemma mem_slab {k : ℕ} {S : Set (Fin (k + 1) → R)} {i : Fin (k + 1)} {c ε : R}
    {y : Fin k → R} : y ∈ slab S i c ε ↔
      ∀ δ : R, 0 < δ → ∃ x ∈ S, x i ≤ c + ε ∧ ∀ j, |x (i.succAbove j) - y j| < δ :=
  Iff.rfl

include hDC in
/-- **Minima from nested intersections:** `NestedProp k → MinProp (k + 1)`. -/
theorem minProp_succ {k : ℕ} (hN : NestedProp R L k) : MinProp R L (k + 1) := by
  intro S hS ⟨x0, hx0⟩ i
  obtain ⟨B, hB⟩ := hS.2.2.1
  obtain ⟨c, hc⟩ := exists_isGLB hF hDC (dpred_coord_image hS.1 i) ⟨_, x0, hx0, rfl⟩
    ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_of_abs_le (hB x hx i)⟩
  have hcx : ∀ x ∈ S, c ≤ x i := fun x hx => hc.1 ⟨x, hx, rfl⟩
  have hT : AdmFamily L (slab S i c) :=
    { definable := by
        have hmem : DPred L (univ : Set R)
            (fun w : ((Fin 1 ⊕ Fin k) ⊕ Fin 1) ⊕ Fin (k + 1) → R => (fun j => w (Sum.inr j)) ∈ S) :=
          dpred_mem hS.1 fun j => dfn_var _
        have hle : DPred L (univ : Set R)
            (fun w : ((Fin 1 ⊕ Fin k) ⊕ Fin 1) ⊕ Fin (k + 1) → R =>
              w (Sum.inr i) ≤ c + w (Sum.inl (Sum.inl (Sum.inl 0)))) :=
          dpred_le_fn hF (dfn_var _) (DFn.add hF (dfn_const c) (dfn_var _))
        have hab : DPred L (univ : Set R)
            (fun w : ((Fin 1 ⊕ Fin k) ⊕ Fin 1) ⊕ Fin (k + 1) → R => ∀ j,
              |w (Sum.inr (i.succAbove j)) - w (Sum.inl (Sum.inl (Sum.inr j)))| <
                w (Sum.inl (Sum.inr 0))) :=
          DPred.forall_fin fun j => dpred_abs_lt hF (dfn_var _) (dfn_var _) (dfn_var _)
        have hpos : DPred L (univ : Set R)
            (fun w : (Fin 1 ⊕ Fin k) ⊕ Fin 1 → R => 0 < w (Sum.inr 0)) :=
          dpred_lt_fn hF (dfn_zero hF) (dfn_var _)
        exact (DPred.forall1 (hpos.imp (hmem.and (hle.and hab)).exists)).congr fun v => Iff.rfl
      nonempty := fun ε hε => by
        obtain ⟨_, ⟨x, hx, rfl⟩, -, hlt⟩ := hc.exists_between (lt_add_of_pos_right c hε)
        exact ⟨Fin.removeNth i x, fun δ hδ =>
          ⟨x, hx, hlt.le, fun j => by simp [Fin.removeNth, hδ]⟩⟩
      closed := fun ε _ y hy => by
        rw [mem_slab]
        intro δ hδ
        obtain ⟨y', hy', hyy'⟩ := hy (δ / 2) (half_pos hδ)
        obtain ⟨x, hx, hxi, hxj⟩ := (mem_slab.1 hy') (δ / 2) (half_pos hδ)
        refine ⟨x, hx, hxi, fun j => ?_⟩
        calc |x (i.succAbove j) - y j| ≤ |x (i.succAbove j) - y' j| + |y' j - y j| :=
              abs_sub_le _ _ _
          _ < δ / 2 + δ / 2 := add_lt_add (hxj j) (hyy' j)
          _ = δ := add_halves δ
      bdd := fun ε _ => ⟨B + 1, fun y hy j => by
        obtain ⟨x, hx, -, hxj⟩ := (mem_slab.1 hy) 1 one_pos
        obtain ⟨h1a, h1b⟩ := abs_le.1 (hB x hx (i.succAbove j))
        obtain ⟨h2a, h2b⟩ := abs_lt.1 (hxj j)
        exact abs_le.2 ⟨by linarith, by linarith⟩⟩
      convex := fun ε _ y1 hy1 y2 hy2 a b ha hb hab => by
        rw [mem_slab] at hy1 hy2 ⊢
        intro δ hδ
        obtain ⟨x1, hx1, hx1i, h1⟩ := hy1 δ hδ
        obtain ⟨x2, hx2, hx2i, h2⟩ := hy2 δ hδ
        refine ⟨a • x1 + b • x2, hS.2.2.2 hx1 hx2 ha hb hab, ?_, fun j => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc a * x1 i + b * x2 i ≤ a * (c + ε) + b * (c + ε) :=
                add_le_add (mul_le_mul_of_nonneg_left hx1i ha) (mul_le_mul_of_nonneg_left hx2i hb)
            _ = c + ε := by rw [← add_mul, hab, one_mul]
        · have e : (a • x1 + b • x2) (i.succAbove j) - (a • y1 + b • y2) j =
              a * (x1 (i.succAbove j) - y1 j) + b * (x2 (i.succAbove j) - y2 j) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [e]
          exact abs_convex_comb_lt ha hb hab (h1 j) (h2 j)
      mono := fun ε ε' _ h y hy => by
        rw [mem_slab] at hy ⊢
        intro δ hδ
        obtain ⟨x, hx, hxi, hxj⟩ := hy δ hδ
        exact ⟨x, hx, by linarith, hxj⟩ }
  obtain ⟨y, hy⟩ := hN _ hT
  refine ⟨insertCoordR i c y, ?_, fun z hz => by rw [insertCoordR_same]; exact hcx z hz⟩
  apply hS.2.1
  intro δ hδ
  obtain ⟨x, hx, hxi, hxj⟩ := (mem_slab.1 (hy (δ / 2) (half_pos hδ))) δ hδ
  refine ⟨x, hx, fun j' => ?_⟩
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i j'
  · rw [insertCoordR_same, abs_of_nonneg (sub_nonneg.2 (hcx x hx))]
    linarith
  · rw [insertCoordR_succAbove]
    exact hxj j

/-- The minimal values of the first coordinate on the members of a family. -/
def minVals {k : ℕ} (T : R → Set (Fin (k + 1) → R)) : Set R :=
  {r | ∃ ε, 0 < ε ∧ (∃ x ∈ T ε, x 0 = r) ∧ ∀ x ∈ T ε, r ≤ x 0}

lemma AdmFamily.dpred_minVals {k : ℕ} {T : R → Set (Fin (k + 1) → R)} (hT : AdmFamily L T) :
    DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ minVals T) := by
  have hpos : DPred L (univ : Set R) (fun w : Fin 1 ⊕ Fin 1 → R => 0 < w (Sum.inr 0)) :=
    dpred_lt_fn hF (dfn_zero hF) (dfn_var _)
  have hmem : DPred L (univ : Set R) (fun w : (Fin 1 ⊕ Fin 1) ⊕ Fin (k + 1) → R =>
      (fun j => w (Sum.inr j)) ∈ T (w (Sum.inl (Sum.inr 0)))) :=
    hT.dpred_mem (dfn_var _) fun j => dfn_var _
  have heq : DPred L (univ : Set R) (fun w : (Fin 1 ⊕ Fin 1) ⊕ Fin (k + 1) → R =>
      w (Sum.inr (0 : Fin (k + 1))) = w (Sum.inl (Sum.inl 0))) :=
    dpred_eq _ _
  have hle : DPred L (univ : Set R) (fun w : (Fin 1 ⊕ Fin 1) ⊕ Fin (k + 1) → R =>
      w (Sum.inl (Sum.inl 0)) ≤ w (Sum.inr (0 : Fin (k + 1)))) :=
    dpred_le hF _ _
  exact (DPred.exists1 (hpos.and ((hmem.and heq).exists.and (hmem.imp hle).forall))).congr
    fun v => Iff.rfl

include hDC in
/-- **Nested intersections from minima:** `MinProp (k + 1)` and `NestedProp k` give
`NestedProp (k + 1)`. -/
theorem nested_succ {k : ℕ} (hM : MinProp R L (k + 1)) (hN : NestedProp R L k) :
    NestedProp R L (k + 1) := by
  intro T hT
  have hmin : ∀ ε, 0 < ε → ∃ x ∈ T ε, ∀ y ∈ T ε, x 0 ≤ y 0 := fun ε hε =>
    hM _ (hT.adm hε) (hT.nonempty ε hε) 0
  have hmax : ∀ ε, 0 < ε → ∃ x ∈ T ε, ∀ y ∈ T ε, y 0 ≤ x 0 := fun ε hε =>
    exists_coordMax_of hF hM (hT.adm hε) (hT.nonempty ε hε) 0
  have hcommon : ∀ ε ε', 0 < ε → 0 < ε' → ∃ z, z ∈ T ε ∧ z ∈ T ε' := fun ε ε' hε hε' => by
    obtain ⟨z, hz⟩ := hT.nonempty (min ε ε') (lt_min hε hε')
    exact ⟨z, hT.mono _ _ (lt_min hε hε') (min_le_left _ _) hz,
      hT.mono _ _ (lt_min hε hε') (min_le_right _ _) hz⟩
  -- every maximal value bounds every minimal value
  have hub : ∀ ε, 0 < ε → ∀ xM ∈ T ε, (∀ y ∈ T ε, y 0 ≤ xM 0) → xM 0 ∈ upperBounds (minVals T) := by
    rintro ε hε xM - hxM r ⟨ε', hε', -, hr⟩
    obtain ⟨z, hz, hz'⟩ := hcommon ε ε' hε hε'
    exact (hr z hz').trans (hxM z hz)
  obtain ⟨x1, hx1, hx1max⟩ := hmax 1 one_pos
  obtain ⟨xm1, hxm1, hxm1min⟩ := hmin 1 one_pos
  obtain ⟨t, ht⟩ := hDC _ (hT.dpred_minVals hF) ⟨xm1 0, 1, one_pos, ⟨xm1, hxm1, rfl⟩, hxm1min⟩
    ⟨x1 0, hub 1 one_pos x1 hx1 hx1max⟩
  -- every member meets the hyperplane `x 0 = t`
  have hmeet : ∀ ε, 0 < ε → ∃ z ∈ T ε, z 0 = t := fun ε hε => by
    obtain ⟨xm, hxm, hxmmin⟩ := hmin ε hε
    obtain ⟨xM, hxM, hxMmax⟩ := hmax ε hε
    exact exists_coord_eq_of_convex (hT.convex ε hε) hxm hxM 0
      (ht.1 ⟨ε, hε, ⟨xm, hxm, rfl⟩, hxmmin⟩) (ht.2 (hub ε hε xM hxM hxMmax))
  have hU : AdmFamily L (fun ε => {y : Fin k → R | insertCoordR 0 t y ∈ T ε}) :=
    { definable := (hT.dpred_mem (dfn_var (Sum.inl 0))
        (dfn_insertCoordR 0 t (φ := fun j v => v (Sum.inr j)) fun j => dfn_var _)).congr
          fun _ => Iff.rfl
      nonempty := fun ε hε => by
        obtain ⟨z, hz, hz0⟩ := hmeet ε hε
        refine ⟨Fin.removeNth 0 z, ?_⟩
        show insertCoordR 0 t (Fin.removeNth 0 z) ∈ T ε
        rw [← hz0]
        unfold insertCoordR
        rwa [Fin.insertNth_self_removeNth]
      closed := fun ε hε => isClosedR_sec (hT.closed ε hε) 0 t
      bdd := fun ε hε => isBddR_sec (hT.bdd ε hε) 0 t
      convex := fun ε hε => convex_sec (hT.convex ε hε) 0 t
      mono := fun ε ε' hε h _ hy => hT.mono ε ε' hε h hy }
  obtain ⟨y, hy⟩ := hN _ hU
  exact ⟨insertCoordR 0 t y, hy⟩

omit hF in
/-- The base case: `R^0` is a point. -/
theorem nested_zero : NestedProp R L 0 := fun T hT =>
  ⟨Fin.elim0, fun ε hε => by
    obtain ⟨y, hy⟩ := hT.nonempty ε hε
    rwa [Subsingleton.elim (Fin.elim0 : Fin 0 → R) y]⟩

include hDC in
/-- **Nested definable families have a common point,** in every dimension. -/
theorem nested_all : ∀ k, NestedProp R L k
  | 0 => nested_zero
  | k + 1 => nested_succ hF hDC (minProp_succ hF hDC (nested_all k)) (nested_all k)

include hDC in
/-- **Closed bounded convex definable sets attain their coordinate minima,** in every dimension. -/
theorem minProp_all : ∀ k, MinProp R L k
  | 0 => fun _ _ _ i => i.elim0
  | k + 1 => minProp_succ hF hDC (nested_all hF hDC k)

end Induction

/-! ### The admissible class and Theorem 2.1 -/

section Theorem

variable (hF : FieldDef L (univ : Set R)) (hDC : DefinablyComplete R L)

/-- **Closed bounded convex definable sets are an admissible class** in every definably complete
expansion of an ordered field. -/
noncomputable def dcSectionCompactness : DefinableSectionCompactness R where
  Adm := fun S => Adm L S
  exists_coordMin := fun hS hne i => minProp_all hF hDC _ _ hS hne i
  exists_coordMax := fun hS hne i => exists_coordMax_of hF (minProp_all hF hDC _) hS hne i
  adm_projSection := fun hS i c => by rw [image_removeNth_eq]; exact hS.sec i c

/-- A nonempty admissible set, as a `DCC`. -/
noncomputable def dcDCC {m : ℕ} (S : Set (Fin m → R)) (hS : Adm L S) (hne : S.Nonempty) :
    @DCC R _ (dcSectionCompactness hF hDC) m :=
  letI := dcSectionCompactness hF hDC
  have hmin := fun j => minProp_all hF hDC m S hS hne j
  have hmax := fun j => exists_coordMax_of hF (minProp_all hF hDC m) hS hne j
  { carrier := S
    adm := hS
    nonempty := hne
    convex := hS.2.2.2
    coordMin := fun j => (Classical.choose (hmin j)) j
    coordMax := fun j => (Classical.choose (hmax j)) j
    coordMin_attained := fun j => ⟨_, (Classical.choose_spec (hmin j)).1, rfl⟩
    coordMax_attained := fun j => ⟨_, (Classical.choose_spec (hmax j)).1, rfl⟩
    coordMin_le := fun j _ hy => (Classical.choose_spec (hmin j)).2 _ hy
    le_coordMax := fun j _ hy => (Classical.choose_spec (hmax j)).2 _ hy }

end Theorem

/-- The fibre of `D ⊆ R^p × R^m` over `t`. -/
def fiber {p m : ℕ} (D : Set (Fin p ⊕ Fin m → R)) (t : Fin p → R) : Set (Fin m → R) :=
  {x | Sum.elim t x ∈ D}

/-- Fibres of a definable set are definable with parameters. -/
lemma definable_fiber {A : Set R} {p m : ℕ} {D : Set (Fin p ⊕ Fin m → R)}
    (hD : A.Definable L D) (t : Fin p → R) : (univ : Set R).Definable L (fiber D t) := by
  have hD' : DPred L (univ : Set R) (fun v : Fin p ⊕ Fin m → R => v ∈ D) :=
    hD.mono (subset_univ A)
  have h := DPred.subst (α := Fin m) hD'
    (φ := fun b v => Sum.elim (fun k => t k) (fun j => v j) b)
    (fun b => by
      cases b with
      | inl k => exact dfn_const (t k)
      | inr j => exact dfn_var j)
  refine h.congr fun v => ?_
  show _ ↔ Sum.elim t v ∈ D
  have : (fun b => Sum.elim (fun k => t k) (fun j => v j) b) = Sum.elim t v := by
    funext b; cases b <;> rfl
  rw [this]

/-- **Theorem 2.1 in every definably complete expansion of an ordered field.** Let `R` be a
linearly ordered field with an `L`-structure in which `+`, `·`, `≤` are `A`-definable and every
nonempty definable subset of `R` bounded above has a supremum. Let `D ⊆ R^p × R^m` be
`A`-definable with every fibre `D_t` nonempty, convex, closed and bounded, and `t ↦ D_t`
Hausdorff–Lipschitz with constant `Lc` for a gauge `ρ`. Then there is a selection `s(t) ∈ D_t`
whose coordinates are `A`-definable and which is Lipschitz with the constant `C_recR θ m · Lc`. -/
theorem theorem_2_1_definablyComplete {A : Set R} (hF : FieldDef L A)
    (hDC : DefinablyComplete R L) {p m : ℕ} (hm : 1 ≤ m) {θ : ℚ} (hθ0 : (0 : R) < (θ : R))
    (hθ1 : (θ : R) < 1) {D : Set (Fin p ⊕ Fin m → R)} (hD : A.Definable L D)
    (hne : ∀ t, (fiber D t).Nonempty) (hconv : ∀ t, Convex R (fiber D t))
    (hcl : ∀ t, IsClosedR (fiber D t)) (hbd : ∀ t, IsBddR (fiber D t))
    {ρ : (Fin p → R) → (Fin p → R) → R} {Lc : R} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (fiber D x) (fiber D y) (Lc * ρ x y)) :
    ∃ s : (Fin p → R) → Fin m → R,
      (∀ t, s t ∈ fiber D t) ∧
      (∀ k : Fin m, DFn L A (fun t => s t k)) ∧
      (∀ x y, infDistR (s x) (s y) ≤ C_recR θ m * Lc * ρ x y) := by
  have hU : FieldDef L (univ : Set R) :=
    ⟨hF.add.mono (subset_univ A), hF.mul.mono (subset_univ A), hF.le.mono (subset_univ A)⟩
  letI := dcSectionCompactness hU hDC
  let F : (Fin p → R) → DCC R m := fun t =>
    dcDCC hU hDC (fiber D t) ⟨definable_fiber hD t, hcl t, hbd t, hconv t⟩ (hne t)
  have hFam : DFam L A F := by
    refine (show DPred L A (fun v : Fin p ⊕ Fin m → R => v ∈ D) from hD).congr fun v => ?_
    show v ∈ D ↔ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ∈ D
    rw [Sum.elim_comp_inl_inr]
  obtain ⟨h1, h2, h3⟩ := theorem_2_1_field_definable hF hm hθ0 hθ1 hFam hL hρ hLip
  exact ⟨fun t => selectorR θ (F t), h1, h2, h3⟩

/-! ### Instances: expansions of `ℝ` and o-minimal expansions -/

/-- **Every expansion of `ℝ` is definably complete.** -/
theorem definablyComplete_real {L : Language.{u, v}} [L.Structure ℝ] : DefinablyComplete ℝ L :=
  fun s _ hne hb => ⟨sSup s, isLUB_csSup hne hb⟩

variable (R L) in
/-- **O-minimality:** every definable subset of `R` is a finite union of points and open intervals
with endpoints in `R ∪ {±∞}`. -/
def IsOMinimal : Prop :=
  ∀ s : Set R, DPred L (univ : Set R) (fun v : Fin 1 → R => v 0 ∈ s) →
    ∃ (I : Finset (WithBot R × WithTop R)) (P : Finset R),
      s = (⋃ q ∈ I, {x : R | q.1 < (x : WithBot R) ∧ (x : WithTop R) < q.2}) ∪ (P : Set R)

section OMinimalComplete

/-- A subset of `R` that, when bounded above by `B`, is empty or has a least upper bound. -/
def GoodB (B : R) (s : Set R) : Prop := s ⊆ Iic B → s = ∅ ∨ ∃ c, IsLUB s c

lemma goodB_union {B : R} {s t : Set R} (hs : GoodB B s) (ht : GoodB B t) : GoodB B (s ∪ t) := by
  intro h
  rcases hs (subset_union_left.trans h) with hs0 | ⟨a, ha⟩
  · rw [hs0, empty_union]; exact ht (subset_union_right.trans h)
  rcases ht (subset_union_right.trans h) with ht0 | ⟨b, hb⟩
  · rw [ht0, union_empty]; exact Or.inr ⟨a, ha⟩
  exact Or.inr ⟨a ⊔ b, ha.union hb⟩

lemma goodB_biUnion {B : R} {ι : Type*} (I : Finset ι) {f : ι → Set R}
    (hf : ∀ q ∈ I, GoodB B (f q)) : GoodB B (⋃ q ∈ I, f q) := by
  classical
  induction I using Finset.induction_on with
  | empty => intro _; left; simp
  | insert ha ih =>
    rw [Finset.set_biUnion_insert]
    exact goodB_union (hf _ (Finset.mem_insert_self _ _))
      (ih fun q hq => hf q (Finset.mem_insert_of_mem hq))

lemma goodB_finset {B : R} (P : Finset R) : GoodB B (P : Set R) := by
  have : (P : Set R) = ⋃ p ∈ P, ({p} : Set R) := by ext x; simp
  rw [this]
  exact goodB_biUnion P fun p _ _ => Or.inr ⟨p, isLUB_singleton⟩

lemma goodB_interval {B : R} (lo : WithBot R) (hi : WithTop R) :
    GoodB B {x : R | lo < (x : WithBot R) ∧ (x : WithTop R) < hi} := by
  intro h
  rcases Set.eq_empty_or_nonempty {x : R | lo < (x : WithBot R) ∧ (x : WithTop R) < hi} with
    h0 | ⟨x0, hlo, hhi⟩
  · exact Or.inl h0
  right
  induction hi using WithTop.recTopCoe with
  | top =>
    exfalso
    have hmem : max x0 B + 1 ∈ {x : R | lo < (x : WithBot R) ∧ (x : WithTop R) < ⊤} :=
      ⟨hlo.trans_le (WithBot.coe_le_coe.2 ((le_max_left x0 B).trans (le_add_of_nonneg_right
        zero_le_one))), WithTop.coe_lt_top _⟩
    have := h hmem
    simp only [mem_Iic] at this
    linarith [le_max_right x0 B]
  | coe b =>
    have hx0b : x0 < b := WithTop.coe_lt_coe.1 hhi
    refine ⟨b, fun x hx => (WithTop.coe_lt_coe.1 hx.2).le, fun u hu => ?_⟩
    by_contra hub
    push_neg at hub
    have hm : max x0 u < b := max_lt hx0b hub
    have hmid : (max x0 u + b) / 2 ∈
        {x : R | lo < (x : WithBot R) ∧ (x : WithTop R) < (b : WithTop R)} := by
      refine ⟨hlo.trans_le (WithBot.coe_le_coe.2 ?_), WithTop.coe_lt_coe.2 ?_⟩
      · linarith [le_max_left x0 u]
      · linarith
    have := hu hmid
    linarith [le_max_right x0 u]

/-- **Every o-minimal expansion of an ordered field is definably complete.** -/
theorem definablyComplete_of_oMinimal (hO : IsOMinimal R L) : DefinablyComplete R L := by
  intro s hs hne ⟨B, hB⟩
  obtain ⟨I, P, hsIP⟩ := hO s hs
  have hgood : GoodB B s := by
    rw [hsIP]
    exact goodB_union (goodB_biUnion I fun q _ => goodB_interval q.1 q.2) (goodB_finset P)
  rcases hgood fun a ha => hB ha with h0 | h
  · exact absurd h0 hne.ne_empty
  · exact h

end OMinimalComplete

/-- **Theorem 2.1 in every o-minimal expansion of an ordered field.** The hypotheses are those of
`theorem_2_1_definablyComplete`, with o-minimality in place of definable completeness. -/
theorem theorem_2_1_oMinimal {A : Set R} (hF : FieldDef L A) (hO : IsOMinimal R L) {p m : ℕ}
    (hm : 1 ≤ m) {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1)
    {D : Set (Fin p ⊕ Fin m → R)} (hD : A.Definable L D)
    (hne : ∀ t, (fiber D t).Nonempty) (hconv : ∀ t, Convex R (fiber D t))
    (hcl : ∀ t, IsClosedR (fiber D t)) (hbd : ∀ t, IsBddR (fiber D t))
    {ρ : (Fin p → R) → (Fin p → R) → R} {Lc : R} (hL : 0 ≤ Lc) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (fiber D x) (fiber D y) (Lc * ρ x y)) :
    ∃ s : (Fin p → R) → Fin m → R,
      (∀ t, s t ∈ fiber D t) ∧
      (∀ k : Fin m, DFn L A (fun t => s t k)) ∧
      (∀ x y, infDistR (s x) (s y) ≤ C_recR θ m * Lc * ρ x y) :=
  theorem_2_1_definablyComplete hF (definablyComplete_of_oMinimal hO) hm hθ0 hθ1 hD hne hconv
    hcl hbd hL hρ hLip

end DefComplete
end OMinimal
end DefinableSelector
