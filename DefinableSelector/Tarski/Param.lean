import DefinableSelector.Tarski.Extend
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Data.Multiset.DershowitzManna

/-!
# The parametric cell correspondence

For a finite family `P` of polynomials over a commutative ring `A` there is a finite set
`D ⊆ A` such that any two specializations `f : A →+* M`, `g : A →+* N` into real closed fields
that give every member of `D` the same sign admit a cell correspondence for `P` (`param`).

The proof is the Hörmander recursion. If some member of positive degree loses its leading
coefficient under `f`, it is replaced by `eraseLead`. Otherwise a member `p` of maximal degree
is replaced by its derivative together with the pseudo-remainders of `p` by the remaining
members (`stepQ`); the signs of `p` at the roots of the remaining members are then read off the
remainders, and `Corr.extend` adds `p` back. Both replacements decrease the multiset of degrees
in the Dershowitz–Manna order.
-/

namespace DefinableSelector
namespace Tarski

open Polynomial Finset

set_option linter.unusedSectionVars false

variable {A : Type*} [CommRing A] [DecidableEq A]

/-! ### Pseudo-remainders -/

/-- One pseudo-division step by `q`: cancel the leading term of `r` after scaling by `lc q`. -/
noncomputable def premStep (q r : A[X]) : A[X] :=
  if q.natDegree ≤ r.natDegree ∧ r ≠ 0 then
    C q.leadingCoeff * r - C r.leadingCoeff * X ^ (r.natDegree - q.natDegree) * q
  else C q.leadingCoeff * r

/-- The pseudo-remainder of `p` by `q`. -/
noncomputable def prem (p q : A[X]) : A[X] := (premStep q)^[p.natDegree + 1] p

lemma premStep_spec (q r : A[X]) : ∃ s, premStep q r = C q.leadingCoeff * r - s * q := by
  unfold premStep
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

lemma iterate_premStep_spec (q p : A[X]) (k : ℕ) :
    ∃ s, (premStep q)^[k] p = C q.leadingCoeff ^ k * p - s * q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := premStep_spec q ((premStep q)^[k] p)
    refine ⟨C q.leadingCoeff * s + t, ?_⟩
    rw [Function.iterate_succ_apply', ht, hs]
    ring

/-- `lc(q)^(deg p + 1) * p = s * q + prem p q`. -/
lemma prem_spec (p q : A[X]) :
    ∃ s, prem p q = C q.leadingCoeff ^ (p.natDegree + 1) * p - s * q :=
  iterate_premStep_spec q p _

lemma natDegree_premStep_lt {q r : A[X]} (h : q.natDegree ≤ r.natDegree) (hr : r ≠ 0)
    (hq : 1 ≤ q.natDegree) : (premStep q r).natDegree < r.natDegree := by
  rw [premStep, if_pos ⟨h, hr⟩]
  set r' := C q.leadingCoeff * r - C r.leadingCoeff * X ^ (r.natDegree - q.natDegree) * q
  have hle : r'.natDegree ≤ r.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
    refine (natDegree_mul_le).trans ?_
    have := natDegree_C_mul_X_pow_le r.leadingCoeff (r.natDegree - q.natDegree)
    omega
  have hc : r'.coeff r.natDegree = 0 := by
    have : C r.leadingCoeff * X ^ (r.natDegree - q.natDegree) * q =
        C r.leadingCoeff * (q * X ^ (r.natDegree - q.natDegree)) := by ring
    rw [coeff_sub, this, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self h, coeff_natDegree, coeff_natDegree]
    ring
  by_contra hlt
  have hd : r'.natDegree = r.natDegree := le_antisymm hle (not_lt.1 hlt)
  have h0 : r' = 0 := by
    rw [← leadingCoeff_eq_zero, leadingCoeff, hd]
    exact hc
  rw [h0, natDegree_zero] at hd
  omega

lemma iterate_premStep_deg (p q : A[X]) (hq : 1 ≤ q.natDegree) (k : ℕ) :
    (premStep q)^[k] p = 0 ∨ ((premStep q)^[k] p).natDegree < q.natDegree ∨
      ((premStep q)^[k] p).natDegree + k ≤ p.natDegree := by
  induction k with
  | zero => exact Or.inr (Or.inr (by simp))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases ha : q.natDegree ≤ ((premStep q)^[k] p).natDegree ∧ (premStep q)^[k] p ≠ 0
    · have hk : ((premStep q)^[k] p).natDegree + k ≤ p.natDegree := by
        rcases ih with h | h | h
        · exact absurd h ha.2
        · omega
        · exact h
      have := natDegree_premStep_lt ha.1 ha.2 hq
      exact Or.inr (Or.inr (by omega))
    · rw [premStep, if_neg ha]
      rcases not_and_or.1 ha with h | h
      · exact Or.inr (Or.inl (lt_of_le_of_lt (natDegree_C_mul_le _ _) (not_le.1 h)))
      · exact Or.inl (by rw [not_not.1 h, mul_zero])

/-- The pseudo-remainder has degree below that of a nonconstant divisor. -/
lemma natDegree_prem_lt (p : A[X]) {q : A[X]} (hq : 1 ≤ q.natDegree) :
    (prem p q).natDegree < q.natDegree := by
  rcases iterate_premStep_deg p q hq (p.natDegree + 1) with h | h | h
  · rw [prem, h, natDegree_zero]; omega
  · exact h
  · omega

/-! ### The degree measure -/

lemma dm_replace {P T : Finset A[X]} {p : A[X]} (hp : p ∈ P)
    (hT : ∀ t ∈ T, t.natDegree < p.natDegree) :
    Multiset.IsDershowitzMannaLT ((P.erase p ∪ T).val.map natDegree)
      (P.val.map natDegree) := by
  refine ⟨(P.erase p).val.map natDegree, (T \ P.erase p).val.map natDegree, {p.natDegree},
    ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← Finset.union_sdiff_self_eq_union,
      ← Finset.disjUnion_eq_union _ _ Finset.disjoint_sdiff]
    show Multiset.map natDegree ((P.erase p).val + (T \ P.erase p).val) = _
    rw [Multiset.map_add]
  · conv_lhs => rw [← Multiset.cons_erase (Finset.mem_val.2 hp), ← Finset.erase_val]
    rw [Multiset.map_cons, ← Multiset.singleton_add, add_comm]
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨p.natDegree, Multiset.mem_singleton_self _,
      hT t (Finset.mem_sdiff.1 (Finset.mem_val.1 ht)).1⟩

lemma natDegree_eraseLead_lt {q : A[X]} (hq : 1 ≤ q.natDegree) :
    q.eraseLead.natDegree < q.natDegree := by
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero q with h | h
  · exact h
  · rw [h, natDegree_zero]; omega

/-! ### Correspondences that only depend on the specialized family -/

variable {M N : Type*} [LinearOrderedField M] [LinearOrderedField N]
variable {f : A →+* M} {g : A →+* N}

lemma Z_congr {P P' : Finset A[X]} (f : A →+* M)
    (h1 : ∀ q ∈ P, ∃ q' ∈ P', q.map f = q'.map f)
    (h2 : ∀ q' ∈ P', ∃ q ∈ P, q.map f = q'.map f) : Z f P = Z f P' := by
  ext x
  simp only [mem_Z]
  constructor
  · rintro ⟨q, hq, h0, hx⟩
    obtain ⟨q', hq', he⟩ := h1 q hq
    exact ⟨q', hq', by rwa [← he], by rwa [← he]⟩
  · rintro ⟨q', hq', h0, hx⟩
    obtain ⟨q, hq, he⟩ := h2 q' hq'
    exact ⟨q, hq, by rwa [he], by rwa [he]⟩

/-- A correspondence for `P'` is one for any `P` with the same specialized members. -/
theorem Corr.congr {P P' : Finset A[X]} {e : M → N} (hC : Corr f g P' e)
    (h1 : ∀ q ∈ P, ∃ q' ∈ P', q.map f = q'.map f ∧ q.map g = q'.map g)
    (h2 : ∀ q' ∈ P', ∃ q ∈ P, q.map f = q'.map f ∧ q.map g = q'.map g) : Corr f g P e := by
  have hZf : Z f P = Z f P' := Z_congr f (fun q hq => (h1 q hq).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun q' hq' => (h2 q' hq').imp fun _ h => ⟨h.1, h.2.1⟩)
  have hZg : Z g P = Z g P' := Z_congr g (fun q hq => (h1 q hq).imp fun _ h => ⟨h.1, h.2.2⟩)
    (fun q' hq' => (h2 q' hq').imp fun _ h => ⟨h.1, h.2.2⟩)
  have hS : ∀ x y, SameOn f g P' x y → SameOn f g P x y := by
    intro x y h q hq
    obtain ⟨q', hq', hf, hg⟩ := h1 q hq
    have := h q' hq'
    simp only [sg, hf, hg] at this ⊢
    exact this
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q', hq', hf, hg⟩ := h1 q hq
    rw [hf, hg]
    exact hC.zero_iff q' hq'
  · rw [hZf, hZg]; exact hC.maps
  · rw [hZf, hZg]; exact hC.surj
  · rw [hZf]; exact hC.mono
  · rw [hZf]; exact fun z hz => hS _ _ (hC.label z hz)
  · rw [hZf, hZg]; exact fun x y hx hy hpos => hS _ _ (hC.cell x y hx hy hpos)

lemma map_eraseLead_of_lc {q : A[X]} (f : A →+* M) (h : f q.leadingCoeff = 0) :
    q.eraseLead.map f = q.map f := by
  conv_rhs => rw [← eraseLead_add_C_mul_X_pow q]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h, C_0, zero_mul, add_zero]

/-- Dropping a leading coefficient that both specializations kill. -/
lemma corr_eraseLead {P : Finset A[X]} {q : A[X]} {e : M → N} (hq : q ∈ P)
    (hf : f q.leadingCoeff = 0) (hg : g q.leadingCoeff = 0)
    (hC : Corr f g (P.erase q ∪ {q.eraseLead}) e) : Corr f g P e := by
  refine hC.congr (fun r hr => ?_) (fun r' hr' => ?_)
  · by_cases hrq : r = q
    · subst hrq
      exact ⟨r.eraseLead, Finset.mem_union_right _ (Finset.mem_singleton_self _),
        (map_eraseLead_of_lc f hf).symm, (map_eraseLead_of_lc g hg).symm⟩
    · exact ⟨r, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hrq, hr⟩), rfl, rfl⟩
  · rcases Finset.mem_union.1 hr' with h | h
    · exact ⟨r', (Finset.mem_erase.1 h).2, rfl, rfl⟩
    · rw [Finset.mem_singleton.1 h]
      exact ⟨q, hq, (map_eraseLead_of_lc f hf).symm, (map_eraseLead_of_lc g hg).symm⟩

lemma map_eq_C_of_natDegree_eq_zero {q : A[X]} (h : q.natDegree = 0) (f : A →+* M) :
    q.map f = C (f (q.coeff 0)) := by
  conv_lhs => rw [eq_C_of_natDegree_eq_zero h]
  rw [Polynomial.map_C]

lemma one_le_natDegree_of_root {q : A[X]} {z : M} (h0 : q.map f ≠ 0)
    (hz : (q.map f).eval z = 0) : 1 ≤ q.natDegree := by
  by_contra h
  have hq : q.natDegree = 0 := by omega
  rw [map_eq_C_of_natDegree_eq_zero hq] at h0 hz
  rw [eval_C] at hz
  exact h0 (by rw [hz, C_0])

/-- **Base case**: a family of constants. -/
lemma corr_const {P : Finset A[X]} (hP : ∀ q ∈ P, q.natDegree = 0)
    (hs : ∀ q ∈ P, SignType.sign (f (q.coeff 0)) = SignType.sign (g (q.coeff 0)))
    (e : M → N) : Corr f g P e := by
  have hZf : ∀ x, x ∉ Z f P := by
    intro x hx
    obtain ⟨q, hq, h0, hx⟩ := mem_Z.1 hx
    exact absurd (one_le_natDegree_of_root h0 hx) (by rw [hP q hq]; omega)
  have hZg : ∀ x, x ∉ Z g P := by
    intro x hx
    obtain ⟨q, hq, h0, hx⟩ := mem_Z.1 hx
    exact absurd (one_le_natDegree_of_root h0 hx) (by rw [hP q hq]; omega)
  have hsg : ∀ q ∈ P, ∀ x y, sg f q x = sg g q y := by
    intro q hq x y
    simp only [sg, map_eq_C_of_natDegree_eq_zero (hP q hq), eval_C]
    exact hs q hq
  refine ⟨fun q hq => ?_, fun z hz => absurd hz (hZf z), fun w hw => absurd hw (hZg w),
    fun z hz => absurd hz (hZf z), fun z hz => absurd hz (hZf z),
    fun x y _ _ _ q hq => hsg q hq x y⟩
  rw [map_eq_C_of_natDegree_eq_zero (hP q hq), map_eq_C_of_natDegree_eq_zero (hP q hq),
    C_eq_zero, C_eq_zero, ← sign_eq_zero_iff, ← sign_eq_zero_iff (a := g (q.coeff 0)),
    hs q hq]

/-! ### The Hörmander step -/

/-- The members kept next to the derivative. -/
noncomputable def stepS (p : A[X]) (P : Finset A[X]) : Finset A[X] :=
  insert (derivative p) (P.erase p)

/-- The new members: the derivative and the pseudo-remainders of `p`. -/
noncomputable def stepT (p : A[X]) (P : Finset A[X]) : Finset A[X] :=
  insert (derivative p) (((stepS p P).filter fun q => 1 ≤ q.natDegree).image (prem p))

/-- The family that replaces `P` in the Hörmander step. -/
noncomputable def stepQ (p : A[X]) (P : Finset A[X]) : Finset A[X] := P.erase p ∪ stepT p P

lemma stepS_sub (p : A[X]) (P : Finset A[X]) : stepS p P ⊆ stepQ p P := by
  intro q hq
  rcases Finset.mem_insert.1 hq with h | h
  · exact Finset.mem_union_right _ (h ▸ Finset.mem_insert_self _ _)
  · exact Finset.mem_union_left _ h

lemma prem_mem_stepQ {p q : A[X]} {P : Finset A[X]} (hq : q ∈ stepS p P)
    (h1 : 1 ≤ q.natDegree) : prem p q ∈ stepQ p P :=
  Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, h1⟩)))

lemma deg_stepT {p : A[X]} {P : Finset A[X]} (hmax : ∀ q ∈ P, q.natDegree ≤ p.natDegree)
    (hn : 1 ≤ p.natDegree) : ∀ t ∈ stepT p P, t.natDegree < p.natDegree := by
  have hd : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt (by omega)
  intro t ht
  rcases Finset.mem_insert.1 ht with h | h
  · exact h ▸ hd
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hqS, hq1⟩ := Finset.mem_filter.1 hq
    refine (natDegree_prem_lt p hq1).trans_le ?_
    rcases Finset.mem_insert.1 hqS with h' | h'
    · exact h' ▸ hd.le
    · exact hmax q (Finset.mem_of_mem_erase h')

lemma map_ne_zero_of_lc {q : A[X]} (f : A →+* M) (h : f q.leadingCoeff ≠ 0) : q.map f ≠ 0 := by
  intro h0
  rw [← leadingCoeff_eq_zero, leadingCoeff_map_of_leadingCoeff_ne_zero f h] at h0
  exact h h0

/-- The derivative keeps a leading coefficient that does not vanish under `f`. -/
lemma deriv_lc {p : A[X]} (f : A →+* M) (hfp : f p.leadingCoeff ≠ 0) (hn : 1 ≤ p.natDegree) :
    (derivative p).natDegree = p.natDegree - 1 ∧ f (derivative p).leadingCoeff ≠ 0 := by
  have hc : f ((derivative p).coeff (p.natDegree - 1)) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel hn, map_mul]
    refine mul_ne_zero hfp ?_
    rw [map_add, map_natCast, map_one]
    exact Nat.cast_add_one_ne_zero (p.natDegree - 1)
  have hge : p.natDegree - 1 ≤ (derivative p).natDegree :=
    le_natDegree_of_ne_zero (fun h => hc (by rw [h, map_zero]))
  have hd : (derivative p).natDegree = p.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le p) hge
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd]
  exact hc

section Step

variable [IsRCF M] [IsRCF N]

/-- **The Hörmander step.** If every nonconstant member of `P` keeps its leading coefficient
under `f` and `g`, a correspondence for `stepQ p P` yields one for `P`. -/
theorem corr_step {P : Finset A[X]} {p : A[X]} {e : M → N} (hp : p ∈ P) (hn : 1 ≤ p.natDegree)
    (hlcf : ∀ q ∈ P, 1 ≤ q.natDegree → f q.leadingCoeff ≠ 0)
    (hlcg : ∀ q ∈ P, 1 ≤ q.natDegree → g q.leadingCoeff ≠ 0)
    (hsP : SignType.sign (f p.leadingCoeff) = SignType.sign (g p.leadingCoeff))
    (hsS : ∀ q ∈ stepS p P,
      SignType.sign (f q.leadingCoeff) = SignType.sign (g q.leadingCoeff))
    (hC : Corr f g (stepQ p P) e) : ∃ e' : M → N, Corr f g P e' := by
  have hfp := hlcf p hp hn
  have hgp := hlcg p hp hn
  obtain ⟨-, hfd⟩ := deriv_lc f hfp hn
  obtain ⟨-, hgd⟩ := deriv_lc g hgp hn
  have hCS : Corr f g (stepS p P) e := hC.restrict (stepS_sub p P)
  have hpf := map_ne_zero_of_lc f hfp
  have hpg := map_ne_zero_of_lc g hgp
  have hdeg : (p.map f).natDegree = (p.map g).natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero f hfp, natDegree_map_of_leadingCoeff_ne_zero g hgp]
  have hlc : SignType.sign (p.map f).leadingCoeff = SignType.sign (p.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero f hfp,
      leadingCoeff_map_of_leadingCoeff_ne_zero g hgp]
    exact hsP
  have hZf : ∀ c, (derivative (p.map f)).eval c = 0 → c ∈ Z f (stepS p P) := by
    intro c hc
    rw [derivative_map] at hc
    exact mem_Z.2 ⟨_, Finset.mem_insert_self _ _, map_ne_zero_of_lc f hfd, hc⟩
  have hZg : ∀ c, (derivative (p.map g)).eval c = 0 → c ∈ Z g (stepS p P) := by
    intro c hc
    rw [derivative_map] at hc
    exact mem_Z.2 ⟨_, Finset.mem_insert_self _ _, map_ne_zero_of_lc g hgd, hc⟩
  have hH : ∀ z ∈ Z f (stepS p P), sg f p z = sg g p (e z) := by
    intro z hz
    obtain ⟨q, hqS, hq0, hqz⟩ := mem_Z.1 hz
    have hq1 := one_le_natDegree_of_root hq0 hqz
    have hfq : f q.leadingCoeff ≠ 0 := by
      rcases Finset.mem_insert.1 hqS with h | h
      · exact h ▸ hfd
      · exact hlcf q (Finset.mem_of_mem_erase h) hq1
    have hsq := hsS q hqS
    have hgq : SignType.sign (g q.leadingCoeff) ≠ 0 := by
      rw [← hsq]
      exact sign_eq_zero_iff.not.2 hfq
    have hlab := hC.label z (Z_mono (stepS_sub p P) hz)
    have hqg : (q.map g).eval (e z) = 0 := by
      have := hlab q (stepS_sub p P hqS)
      simp only [sg, hqz, sign_zero] at this
      exact sign_eq_zero_iff.1 this.symm
    have hrr := hlab (prem p q) (prem_mem_stepQ hqS hq1)
    obtain ⟨s, hs⟩ := prem_spec p q
    simp only [sg, hs, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, eval_sub, eval_mul, eval_pow, eval_C, hqz, hqg, mul_zero, sub_zero,
      sign_mul, sign_pow, hsq] at hrr
    exact mul_left_cancel₀ (pow_ne_zero _ hgq) hrr
  have hder : ∃ q ∈ stepS p P, q.map f = derivative (p.map f) ∧
      q.map g = derivative (p.map g) :=
    ⟨_, Finset.mem_insert_self _ _, (derivative_map p f).symm, (derivative_map p g).symm⟩
  have hCe := Corr.extend hCS hpf hpg hdeg hlc hZf hZg hH hder
  refine ⟨_, hCe.restrict fun q hq => ?_⟩
  by_cases hqp : q = p
  · exact hqp ▸ Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hqp, hq⟩))

end Step

/-! ### The recursion -/

universe u v

/-- `P` admits a finite set of sign conditions on `A` that forces a cell correspondence. -/
def Param (P : Finset A[X]) : Prop :=
  ∃ D : Finset A, ∀ (M : Type u) (N : Type v) [LinearOrderedField M] [IsRCF M]
    [LinearOrderedField N] [IsRCF N] (f : A →+* M) (g : A →+* N),
    (∀ d ∈ D, SignType.sign (f d) = SignType.sign (g d)) → ∃ e : M → N, Corr f g P e

/-- **The parametric cell correspondence**: every finite family has one. -/
theorem param (P : Finset A[X]) : Param.{u, v, _} P := by
  suffices H : ∀ m : Multiset ℕ, ∀ P : Finset A[X], P.val.map natDegree = m →
      Param.{u, v, _} P from H _ P rfl
  intro m
  refine (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ)).induction
    (C := fun m => ∀ P : Finset A[X], P.val.map natDegree = m → Param.{u, v, _} P) m ?_
  intro m ih P hPm
  subst hPm
  have ih' : ∀ P' : Finset A[X], Multiset.IsDershowitzMannaLT (P'.val.map natDegree)
      (P.val.map natDegree) → Param.{u, v, _} P' := fun P' h => ih _ h P' rfl
  by_cases hall : ∀ q ∈ P, q.natDegree = 0
  · refine ⟨P.image fun q => q.coeff 0, fun M N _ _ _ _ f g hD => ⟨fun _ => 0, ?_⟩⟩
    exact corr_const hall (fun q hq => hD _ (Finset.mem_image_of_mem _ hq)) _
  push_neg at hall
  obtain ⟨q₀, hq₀, hq₀d⟩ := hall
  obtain ⟨p, hp, hmax⟩ := P.exists_max_image natDegree ⟨q₀, hq₀⟩
  have hn : 1 ≤ p.natDegree := by have := hmax q₀ hq₀; omega
  obtain ⟨DQ, hDQ⟩ := ih' (stepQ p P) (dm_replace hp (deg_stepT hmax hn))
  have hEL : ∀ q, q ∈ P ∧ 1 ≤ q.natDegree → Param.{u, v, _} (P.erase q ∪ {q.eraseLead}) :=
    fun q h => ih' _ (dm_replace h.1 (by
      intro t ht
      rw [Finset.mem_singleton.1 ht]
      exact natDegree_eraseLead_lt h.2))
  let Dq : A[X] → Finset A := fun q =>
    if h : q ∈ P ∧ 1 ≤ q.natDegree then Classical.choose (hEL q h) else ∅
  refine ⟨P.image (fun q => q.leadingCoeff) ∪ (stepS p P).image (fun q => q.leadingCoeff) ∪ P.biUnion Dq ∪ DQ,
    fun M N _ _ _ _ f g hD => ?_⟩
  have hDP : ∀ q ∈ P, SignType.sign (f q.leadingCoeff) = SignType.sign (g q.leadingCoeff) :=
    fun q hq => hD _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))))
  have hDS : ∀ q ∈ stepS p P,
      SignType.sign (f q.leadingCoeff) = SignType.sign (g q.leadingCoeff) :=
    fun q hq => hD _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))))
  by_cases hz : ∃ q ∈ P, 1 ≤ q.natDegree ∧ f q.leadingCoeff = 0
  · obtain ⟨q, hq, hq1, hfq⟩ := hz
    have hgq : g q.leadingCoeff = 0 := by
      rw [← sign_eq_zero_iff, ← hDP q hq, hfq, sign_zero]
    have hspec := Classical.choose_spec (hEL q ⟨hq, hq1⟩)
    obtain ⟨e, he⟩ := hspec M N f g (fun d hd => hD d (by
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hq, ?_⟩))
      simp only [Dq, dif_pos (And.intro hq hq1)]
      exact hd))
    exact ⟨e, corr_eraseLead hq hfq hgq he⟩
  · push_neg at hz
    have hlcg : ∀ q ∈ P, 1 ≤ q.natDegree → g q.leadingCoeff ≠ 0 := by
      intro q hq hq1 h0
      apply hz q hq hq1
      rw [← sign_eq_zero_iff, hDP q hq, h0, sign_zero]
    obtain ⟨e, he⟩ := hDQ M N f g (fun d hd => hD d (Finset.mem_union_right _ hd))
    exact corr_step hp hn hz hlcg (hDP p hp) hDS he

end Tarski
end DefinableSelector
