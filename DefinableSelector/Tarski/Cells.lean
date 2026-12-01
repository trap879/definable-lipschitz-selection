import DefinableSelector.Tarski.RealClosed

/-!
# Cell correspondences

Fix a commutative ring `A`, two real closed fields `M`, `N` and ring maps `f : A → M`,
`g : A → N`. For a finite family `P` of polynomials over `A`, `Z f P ⊆ M` is the finite set of
roots of the nonzero specializations `q^f`, and the sign vector of `P` at `x ∈ M` is
`q ↦ sign q^f(x)`.

`Corr f g P e` says that `e : M → N` is an order isomorphism from `Z f P` onto `Z g P` that
preserves the sign vector at the roots, and that points of `M` and `N` lying in corresponding open
cells (the same position relative to the roots) have the same sign vector. Then every sign vector
of `P` realized in `M` is realized in `N` (`Corr.transfer`), and the correspondence restricts to
subfamilies (`Corr.restrict`).
-/

namespace DefinableSelector
namespace Tarski

open Polynomial Finset

set_option linter.unusedSectionVars false

/-! ### Positions relative to finite sets -/

section Position

variable {M N : Type*} [LinearOrderedField M] [LinearOrderedField N]

/-- An order-preserving bijection between finite sets has an order-preserving inverse. -/
lemma exists_inv (S : Finset M) (T : Finset N) (e : M → N)
    (hmaps : ∀ z ∈ S, e z ∈ T) (hsurj : ∀ w ∈ T, ∃ z ∈ S, e z = w)
    (hmono : ∀ z ∈ S, ∀ z' ∈ S, z < z' → e z < e z') :
    ∃ e' : N → M, (∀ w ∈ T, e' w ∈ S) ∧ (∀ z ∈ S, ∃ w ∈ T, e' w = z) ∧
      (∀ w ∈ T, ∀ w' ∈ T, w < w' → e' w < e' w') ∧ (∀ z ∈ S, e' (e z) = z) ∧
      (∀ w ∈ T, e (e' w) = w) := by
  classical
  have hinj : ∀ z ∈ S, ∀ z' ∈ S, e z = e z' → z = z' := by
    intro z hz z' hz' h
    rcases lt_trichotomy z z' with h1 | h1 | h1
    · exact absurd h (hmono z hz z' hz' h1).ne
    · exact h1
    · exact absurd h (hmono z' hz' z hz h1).ne'
  let e' : N → M := fun w => if h : ∃ z ∈ S, e z = w then h.choose else 0
  have he'spec : ∀ w ∈ T, e' w ∈ S ∧ e (e' w) = w := by
    intro w hw
    have h := hsurj w hw
    simp only [e', dif_pos h]
    exact h.choose_spec
  have hee' : ∀ z ∈ S, e' (e z) = z := by
    intro z hz
    have := he'spec (e z) (hmaps z hz)
    exact hinj _ this.1 z hz this.2
  refine ⟨e', fun w hw => (he'spec w hw).1, fun z hz => ⟨e z, hmaps z hz, hee' z hz⟩,
    fun w hw w' hw' hlt => ?_, hee', fun w hw => (he'spec w hw).2⟩
  rcases lt_trichotomy (e' w) (e' w') with h1 | h1 | h1
  · exact h1
  · have := congrArg e h1
    rw [(he'spec w hw).2, (he'spec w' hw').2] at this
    exact absurd this hlt.ne
  · have := hmono _ (he'spec w' hw').1 _ (he'spec w hw).1 h1
    rw [(he'spec w hw).2, (he'spec w' hw').2] at this
    exact absurd this (not_lt.2 hlt.le)

/-- **Every open cell of `S` has a corresponding cell of `T`.** -/
lemma exists_pos_right (S : Finset M) (T : Finset N) (e : M → N)
    (hmaps : ∀ z ∈ S, e z ∈ T) (hsurj : ∀ w ∈ T, ∃ z ∈ S, e z = w)
    (hmono : ∀ z ∈ S, ∀ z' ∈ S, z < z' → e z < e z') {x : M} (hx : x ∉ S) :
    ∃ y, y ∉ T ∧ ∀ z ∈ S, z < x ↔ e z < y := by
  classical
  have hle : ∀ z ∈ S, ∀ z' ∈ S, z ≤ z' → e z ≤ e z' := fun z hz z' hz' h =>
    h.lt_or_eq.elim (fun h => (hmono z hz z' hz' h).le) (fun h => h ▸ le_rfl)
  have hne : ∀ z ∈ S, z ≠ x := fun z hz h => hx (h ▸ hz)
  set lo := S.filter (· < x)
  set hi := S.filter (x < ·)
  by_cases hlo : lo.Nonempty <;> by_cases hhi : hi.Nonempty
  · set a := lo.max' hlo
    set b := hi.min' hhi
    have ha : a ∈ S ∧ a < x := Finset.mem_filter.1 (lo.max'_mem hlo)
    have hb : b ∈ S ∧ x < b := Finset.mem_filter.1 (hi.min'_mem hhi)
    have hza : ∀ z ∈ S, z < x → z ≤ a := fun z hz h => lo.le_max' z (by simp [lo, hz, h])
    have hzb : ∀ z ∈ S, x < z → b ≤ z := fun z hz h => hi.min'_le z (by simp [hi, hz, h])
    have hab : e a < e b := hmono a ha.1 b hb.1 (ha.2.trans hb.2)
    refine ⟨(e a + e b) / 2, ?_, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
    · intro hT
      obtain ⟨z, hz, hzeq⟩ := hsurj _ hT
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · have := hle z hz a ha.1 (hza z hz h); linarith
      · have := hle b hb.1 z hz (hzb z hz h); linarith
    · have := hle z hz a ha.1 (hza z hz h); linarith
    · by_contra hzx
      have h' : x < z := lt_of_le_of_ne (not_lt.1 hzx) (hne z hz).symm
      have := hle b hb.1 z hz (hzb z hz h'); linarith
  · set a := lo.max' hlo
    have ha : a ∈ S ∧ a < x := Finset.mem_filter.1 (lo.max'_mem hlo)
    have hall : ∀ z ∈ S, z < x := by
      intro z hz
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · exact h
      · exact absurd ⟨z, by simp [hi, hz, h]⟩ hhi
    have hza : ∀ z ∈ S, z ≤ a := fun z hz => lo.le_max' z (by simp [lo, hz, hall z hz])
    refine ⟨e a + 1, ?_, fun z hz => ⟨fun _ => ?_, fun _ => hall z hz⟩⟩
    · intro hT
      obtain ⟨z, hz, hzeq⟩ := hsurj _ hT
      have := hle z hz a ha.1 (hza z hz); linarith
    · have := hle z hz a ha.1 (hza z hz); linarith
  · set b := hi.min' hhi
    have hb : b ∈ S ∧ x < b := Finset.mem_filter.1 (hi.min'_mem hhi)
    have hall : ∀ z ∈ S, x < z := by
      intro z hz
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · exact absurd ⟨z, by simp [lo, hz, h]⟩ hlo
      · exact h
    have hzb : ∀ z ∈ S, b ≤ z := fun z hz => hi.min'_le z (by simp [hi, hz, hall z hz])
    refine ⟨e b - 1, ?_, fun z hz => ⟨fun h => absurd h (not_lt.2 (hall z hz).le), fun h => ?_⟩⟩
    · intro hT
      obtain ⟨z, hz, hzeq⟩ := hsurj _ hT
      have := hle b hb.1 z hz (hzb z hz); linarith
    · have := hle b hb.1 z hz (hzb z hz); linarith
  · have hS : ∀ z ∈ S, False := by
      intro z hz
      rcases lt_or_gt_of_ne (hne z hz) with h | h
      · exact hlo ⟨z, by simp [lo, hz, h]⟩
      · exact hhi ⟨z, by simp [hi, hz, h]⟩
    refine ⟨0, fun hT => ?_, fun z hz => (hS z hz).elim⟩
    obtain ⟨z, hz, -⟩ := hsurj _ hT
    exact hS z hz

/-- The converse direction: every open cell of `T` comes from a cell of `S`. -/
lemma exists_pos_left (S : Finset M) (T : Finset N) (e : M → N)
    (hmaps : ∀ z ∈ S, e z ∈ T) (hsurj : ∀ w ∈ T, ∃ z ∈ S, e z = w)
    (hmono : ∀ z ∈ S, ∀ z' ∈ S, z < z' → e z < e z') {y : N} (hy : y ∉ T) :
    ∃ x, x ∉ S ∧ ∀ z ∈ S, z < x ↔ e z < y := by
  obtain ⟨e', h1, h2, h3, h4, h5⟩ := exists_inv S T e hmaps hsurj hmono
  obtain ⟨x, hx, hpos⟩ := exists_pos_right T S e' h1 h2 h3 hy
  refine ⟨x, hx, fun z hz => ?_⟩
  have := hpos (e z) (hmaps z hz)
  rw [h4 z hz] at this
  exact this.symm

end Position

/-! ### Constancy of sign on cells -/

section Constancy

variable {M : Type*} [LinearOrderedField M] [IsRCF M]

/-- Two points in the same open cell of a finite set containing the roots of `q` give `q` the
same sign. -/
lemma sign_eq_of_samePos {Zs : Finset M} {q : M[X]} (hroots : q ≠ 0 → ∀ c, q.eval c = 0 → c ∈ Zs)
    {x w : M} (hx : x ∉ Zs) (hw : w ∉ Zs) (hpos : ∀ z ∈ Zs, z < x ↔ z < w) :
    SignType.sign (q.eval x) = SignType.sign (q.eval w) := by
  by_cases hq : q = 0
  · simp [hq]
  refine sign_eq_of_no_root' q fun c h1 h2 h0 => ?_
  have hc := hroots hq c h0
  have hcx : c ≠ x := fun h => hx (h ▸ hc)
  have hcw : c ≠ w := fun h => hw (h ▸ hc)
  rcases le_total x w with hxw | hxw
  · rw [min_eq_left hxw] at h1; rw [max_eq_right hxw] at h2
    have h1' := lt_of_le_of_ne h1 hcx.symm
    have h2' := lt_of_le_of_ne h2 hcw
    exact absurd ((hpos c hc).2 h2') (not_lt.2 h1'.le)
  · rw [min_eq_right hxw] at h1; rw [max_eq_left hxw] at h2
    have h1' := lt_of_le_of_ne h1 hcw.symm
    have h2' := lt_of_le_of_ne h2 hcx
    exact absurd ((hpos c hc).1 h2') (not_lt.2 h1'.le)

/-- Cells are convex: a point between two points of a cell lies in it. -/
lemma samePos_between {Zs : Finset M} {x w c : M} (hx : x ∉ Zs) (hw : w ∉ Zs)
    (hpos : ∀ z ∈ Zs, z < x ↔ z < w) (h1 : x < c) (h2 : c < w) :
    c ∉ Zs ∧ ∀ z ∈ Zs, z < c ↔ z < x := by
  refine ⟨fun hc => ?_, fun z hz => ⟨fun h => ?_, fun h => h.trans h1⟩⟩
  · exact absurd ((hpos c hc).2 h2) (not_lt.2 h1.le)
  · exact (hpos z hz).2 (h.trans h2)

end Constancy

/-! ### Families, roots and sign vectors -/

variable {A : Type*} [CommRing A] [DecidableEq A]
variable {M N : Type*} [LinearOrderedField M] [LinearOrderedField N]

/-- The roots in `M` of the nonzero specializations of the members of `P`. -/
noncomputable def Z (f : A →+* M) (P : Finset A[X]) : Finset M :=
  P.biUnion fun q => (q.map f).roots.toFinset

lemma mem_Z {f : A →+* M} {P : Finset A[X]} {x : M} :
    x ∈ Z f P ↔ ∃ q ∈ P, q.map f ≠ 0 ∧ (q.map f).eval x = 0 := by
  simp [Z, mem_roots', IsRoot.def]

lemma Z_mono {f : A →+* M} {S P : Finset A[X]} (h : S ⊆ P) : Z f S ⊆ Z f P := by
  intro x hx
  obtain ⟨q, hq, h1, h2⟩ := mem_Z.1 hx
  exact mem_Z.2 ⟨q, h hq, h1, h2⟩

/-- The sign of a specialized polynomial at a point. -/
noncomputable def sg (f : A →+* M) (q : A[X]) (x : M) : SignType :=
  SignType.sign ((q.map f).eval x)

/-- `x ∈ M` and `y ∈ N` have the same sign vector on `P`. -/
def SameOn (f : A →+* M) (g : A →+* N) (P : Finset A[X]) (x : M) (y : N) : Prop :=
  ∀ q ∈ P, sg f q x = sg g q y

lemma SameOn.mono {f : A →+* M} {g : A →+* N} {S P : Finset A[X]} {x : M} {y : N}
    (h : SameOn f g P x y) (hS : S ⊆ P) : SameOn f g S x y := fun q hq => h q (hS hq)

/-- **A cell correspondence** between the root configurations of `P` in `M` and in `N`. -/
structure Corr (f : A →+* M) (g : A →+* N) (P : Finset A[X]) (e : M → N) : Prop where
  zero_iff : ∀ q ∈ P, q.map f = 0 ↔ q.map g = 0
  maps : ∀ z ∈ Z f P, e z ∈ Z g P
  surj : ∀ w ∈ Z g P, ∃ z ∈ Z f P, e z = w
  mono : ∀ z ∈ Z f P, ∀ z' ∈ Z f P, z < z' → e z < e z'
  label : ∀ z ∈ Z f P, SameOn f g P z (e z)
  cell : ∀ x y, x ∉ Z f P → y ∉ Z g P → (∀ z ∈ Z f P, z < x ↔ e z < y) → SameOn f g P x y

variable {f : A →+* M} {g : A →+* N}

/-- **Realized sign vectors transfer** along a cell correspondence. -/
theorem Corr.transfer {P : Finset A[X]} {e : M → N} (hC : Corr f g P e) (x : M) :
    ∃ y : N, SameOn f g P x y := by
  by_cases hx : x ∈ Z f P
  · exact ⟨e x, hC.label x hx⟩
  · obtain ⟨y, hy, hpos⟩ := exists_pos_right _ _ e hC.maps hC.surj hC.mono hx
    exact ⟨y, hC.cell x y hx hy hpos⟩

lemma Corr.le {P : Finset A[X]} {e : M → N} (hC : Corr f g P e) {z z' : M} (hz : z ∈ Z f P)
    (hz' : z' ∈ Z f P) (h : z ≤ z') : e z ≤ e z' :=
  h.lt_or_eq.elim (fun h => (hC.mono z hz z' hz' h).le) (fun h => h ▸ le_rfl)

lemma Corr.lt_iff {P : Finset A[X]} {e : M → N} (hC : Corr f g P e) {z z' : M} (hz : z ∈ Z f P)
    (hz' : z' ∈ Z f P) : e z < e z' ↔ z < z' := by
  refine ⟨fun h => ?_, hC.mono z hz z' hz'⟩
  by_contra h'
  exact absurd h (not_lt.2 (hC.le hz' hz (not_lt.1 h')))

lemma Corr.inj {P : Finset A[X]} {e : M → N} (hC : Corr f g P e) {z z' : M} (hz : z ∈ Z f P)
    (hz' : z' ∈ Z f P) (h : e z = e z') : z = z' := by
  rcases lt_trichotomy z z' with h1 | h1 | h1
  · exact absurd h (hC.mono z hz z' hz' h1).ne
  · exact h1
  · exact absurd h (hC.mono z' hz' z hz h1).ne'

section Restrict

variable [IsRCF M] [IsRCF N]

/-- Members of `S` have their roots in `Z f S`. -/
lemma roots_sub_Z {S : Finset A[X]} {q : A[X]} (hq : q ∈ S) :
    q.map f ≠ 0 → ∀ c, (q.map f).eval c = 0 → c ∈ Z f S :=
  fun h0 c hc => mem_Z.2 ⟨q, hq, h0, hc⟩

/-- Points in the same `S`-cell have the same sign vector on `S`. -/
lemma sameOn_self_of_samePos {S : Finset A[X]} {x w : M} (hx : x ∉ Z f S) (hw : w ∉ Z f S)
    (hpos : ∀ z ∈ Z f S, z < x ↔ z < w) (q : A[X]) (hq : q ∈ S) : sg f q x = sg f q w :=
  sign_eq_of_samePos (roots_sub_Z hq) hx hw hpos

/-- **Restriction to a subfamily.** -/
theorem Corr.restrict {P S : Finset A[X]} {e : M → N} (hC : Corr f g P e) (hSP : S ⊆ P) :
    Corr f g S e := by
  have hmaps : ∀ z ∈ Z f S, e z ∈ Z g S := by
    intro z hz
    obtain ⟨q, hq, h0, hr⟩ := mem_Z.1 hz
    have hl := hC.label z (Z_mono hSP hz) q (hSP hq)
    simp only [sg, hr, sign_zero] at hl
    exact mem_Z.2 ⟨q, hq, fun h => h0 ((hC.zero_iff q (hSP hq)).2 h),
      sign_eq_zero_iff.1 hl.symm⟩
  have hsurj : ∀ w ∈ Z g S, ∃ z ∈ Z f S, e z = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hC.surj w (Z_mono hSP hw)
    obtain ⟨q, hq, h0, hr⟩ := mem_Z.1 hw
    have hl := hC.label z hz q (hSP hq)
    simp only [sg, hr, sign_zero] at hl
    exact ⟨z, mem_Z.2 ⟨q, hq, fun h => h0 ((hC.zero_iff q (hSP hq)).1 h),
      sign_eq_zero_iff.1 hl⟩, rfl⟩
  refine ⟨fun q hq => hC.zero_iff q (hSP hq), hmaps, hsurj,
    fun z hz z' hz' h => hC.mono z (Z_mono hSP hz) z' (Z_mono hSP hz') h,
    fun z hz => (hC.label z (Z_mono hSP hz)).mono hSP, ?_⟩
  intro x y hx hy hpos
  by_cases hW : ∃ w ∈ Z f P, w ∉ Z f S ∧ ∀ z ∈ Z f S, z < w ↔ z < x
  · obtain ⟨w, hwP, hwS, hwpos⟩ := hW
    have hewS : e w ∉ Z g S := by
      intro h
      obtain ⟨z, hz, hzw⟩ := hsurj _ h
      exact hwS (hC.inj (Z_mono hSP hz) hwP hzw ▸ hz)
    intro q hq
    have h1 : sg f q x = sg f q w :=
      sameOn_self_of_samePos hx hwS (fun z hz => (hwpos z hz).symm) q hq
    have h2 : sg f q w = sg g q (e w) := hC.label w hwP q (hSP hq)
    have h3 : sg g q (e w) = sg g q y := by
      refine sameOn_self_of_samePos (f := g) hewS hy (fun z' hz' => ?_) q hq
      obtain ⟨z, hz, rfl⟩ := hsurj z' hz'
      rw [← hpos z hz, ← hwpos z hz, hC.lt_iff (Z_mono hSP hz) hwP]
    rw [h1, h2, h3]
  · push_neg at hW
    have hxP : x ∉ Z f P := fun h => by
      obtain ⟨z, hz, hzx⟩ := hW x h hx
      rcases hzx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 (not_lt.2 h2)
      · exact absurd h2 (not_lt.2 h1)
    have hyP : y ∉ Z g P := by
      intro h
      obtain ⟨w, hw, hwy⟩ := hC.surj y h
      have hwS : w ∉ Z f S := fun h' => hy (hwy ▸ hmaps w h')
      obtain ⟨z, hz, hzw⟩ := hW w hw hwS
      have : (z < w ↔ z < x) := by
        rw [← hC.lt_iff (Z_mono hSP hz) hw, hwy, hpos z hz]
      rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (this.1 h1) (not_lt.2 h2)
      · exact absurd (this.2 h2) (not_lt.2 h1)
    refine (hC.cell x y hxP hyP fun z hz => ?_).mono hSP
    by_cases hzS : z ∈ Z f S
    · exact hpos z hzS
    have hzx : z ≠ x := fun h => hxP (h ▸ hz)
    have hezy : e z ≠ y := fun h => hyP (h ▸ hC.maps z hz)
    obtain ⟨z₀, hz₀, hne⟩ := hW z hz hzS
    have hz₀P := Z_mono hSP hz₀
    have hz₀x : z₀ ≠ x := fun h => hx (h ▸ hz₀)
    constructor
    · intro h
      by_contra h'
      have h'' : y < e z := lt_of_le_of_ne (not_lt.1 h') hezy.symm
      rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1.trans h) (not_lt.2 h2)
      · have h3 := hC.le hz hz₀P h1
        have h4 := (hpos z₀ hz₀).1 h2
        exact absurd (lt_of_le_of_lt h3 h4) (not_lt.2 h''.le)
    · intro h
      by_contra h'
      have h'' : x < z := lt_of_le_of_ne (not_lt.1 h') hzx.symm
      rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxz₀ : x < z₀ := lt_of_le_of_ne h2 hz₀x.symm
        have h3 : ¬ e z₀ < y := fun h3 => (not_lt.2 hxz₀.le) ((hpos z₀ hz₀).2 h3)
        exact h3 ((hC.mono z₀ hz₀P z hz h1).trans h)
      · exact absurd (lt_of_le_of_lt h1 h2) (not_lt.2 h''.le)

end Restrict

end Tarski
end DefinableSelector
