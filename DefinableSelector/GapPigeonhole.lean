import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Choosing the cut threshold: a gap-free octave

The level conditions of the flag chain make the gap required at a cut depend on the fatness of
the blocks on **both** sides of it (own fatness through `Θ`, `Λ`, the next block's through the
tilt). A threshold scheme that decides cuts position by position is circular. The pigeonhole
principle breaks the circle: with `N` consecutive scale ratios and `N + 1` threshold octaves
`[T i, T (i+1))`, some octave contains no ratio. Cutting exactly at the ratios `≥ T (i+1)` makes
every non-cut ratio `< T i`, so every block has fatness `< T i ^ N`, while every cut has gap
`≥ T (i+1)`, which can be chosen as large as any function of `T i ^ N`.

* `exists_free_interval`: some octave `i ≤ N` is free of the ratios.
* `prod_lt_pow`: products of non-cut ratios over a block of length `l` are `< T i ^ l`.
-/

namespace DefinableSelector
namespace GapPigeonhole

/-- **A gap-free octave.** For `N` numbers and an increasing threshold sequence, one of the
`N + 1` octaves `[T i, T (i+1))`, `i ≤ N`, contains none of them. -/
theorem exists_free_interval {N : ℕ} (q : Fin N → ℝ) (T : ℕ → ℝ) (hT : Monotone T) :
    ∃ i ≤ N, ∀ j, q j < T i ∨ T (i + 1) ≤ q j := by
  classical
  by_contra h
  push_neg at h
  choose f hf using h
  have hinj : Function.Injective fun i : Fin (N + 1) => f i (Nat.lt_succ_iff.mp i.2) := by
    intro a b hab
    by_contra hne
    have key : ∀ a b : Fin (N + 1), (a : ℕ) < b →
        f a (Nat.lt_succ_iff.mp a.2) ≠ f b (Nat.lt_succ_iff.mp b.2) := by
      intro a b hlt he
      have h1 := (hf a (Nat.lt_succ_iff.mp a.2)).2
      have h2 := (hf b (Nat.lt_succ_iff.mp b.2)).1
      rw [he] at h1
      have h3 : T (a + 1) ≤ T b := hT (by omega)
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact key a b hlt hab
    · exact key b a hlt hab.symm
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- Products of ratios below `T` over `l` factors are below `T ^ l` (for `l ≥ 1`). -/
theorem prod_lt_pow {l : ℕ} (hl : 1 ≤ l) (q : Fin l → ℝ) {T : ℝ} (hq0 : ∀ j, 0 < q j)
    (hq : ∀ j, q j < T) : ∏ j, q j < T ^ l := by
  have := Finset.prod_lt_prod_of_nonempty (s := Finset.univ) (f := q) (g := fun _ => T)
    (fun j _ => hq0 j) (fun j _ => hq j) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  simpa using this

end GapPigeonhole
end DefinableSelector
