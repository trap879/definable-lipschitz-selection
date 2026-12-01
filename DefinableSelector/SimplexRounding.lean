import DefinableSelector.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Rounding a convex body by a maximal simplex

A substitute for John's theorem that needs only compactness and Cramer's rule.

* `edgeMat v`: the matrix with columns `v (i+1) - v 0`.
* `exists_max_simplex`: a compact convex body containing `m + 1` affinely independent points
  contains a simplex of maximal `|det|`.
* `simplex_rounding`: for that simplex every point of `K` is `v 0 + E λ` with all `|λ i| ≤ 1`.
  So `conv(v) ⊆ K ⊆ v 0 + E [-1, 1]^m`: the body is sandwiched between an affine image of the
  standard simplex and of the cube, with no loss depending on the body.
-/

open Set Matrix

namespace DefinableSelector
namespace SimplexRounding

variable {m : ℕ}

/-- The edge matrix of `m + 1` points: column `j` is `v (j+1) - v 0`. -/
def edgeMat (v : Fin (m + 1) → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

lemma edgeMat_update (v : Fin (m + 1) → Fin m → ℝ) (j : Fin m) (x : Fin m → ℝ) :
    edgeMat (Function.update v j.succ x) = (edgeMat v).updateCol j (x - v 0) := by
  ext i l
  rw [updateCol_apply]
  by_cases h : l = j
  · subst h
    have h0 : (0 : Fin (m + 1)) ≠ l.succ := (Fin.succ_ne_zero l).symm
    simp [edgeMat, Function.update, h0]
  · have h' : l.succ ≠ j.succ := fun e => h (Fin.succ_injective _ e)
    have h0 : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [edgeMat, Function.update, h, h', h0]

lemma continuous_absDet : Continuous fun v : Fin (m + 1) → Fin m → ℝ => |(edgeMat v).det| := by
  apply Continuous.abs
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  show Continuous fun v : Fin (m + 1) → Fin m → ℝ => v j.succ i - v 0 i
  fun_prop

/-- **A maximal simplex exists.** -/
theorem exists_max_simplex (K : CompactConvex m) :
    ∃ v : Fin (m + 1) → Fin m → ℝ, (∀ i, v i ∈ K.carrier) ∧
      ∀ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) →
        |(edgeMat w).det| ≤ |(edgeMat v).det| := by
  have hc : IsCompact (Set.pi univ fun _ : Fin (m + 1) => K.carrier) :=
    isCompact_univ_pi fun _ => K.isCompact
  obtain ⟨x, hx⟩ := K.nonempty
  have hne : (Set.pi univ fun _ : Fin (m + 1) => K.carrier).Nonempty :=
    ⟨fun _ => x, fun _ _ => hx⟩
  obtain ⟨v, hv, hmax⟩ := hc.exists_isMaxOn hne continuous_absDet.continuousOn
  refine ⟨v, fun i => hv i (mem_univ _), fun w hw => hmax (fun i _ => hw i)⟩

/-- **Simplex rounding.** If `K` contains `m + 1` affinely independent points, a maximal simplex
`v` of `K` has nonzero edge determinant and every point of `K` is `v 0 + E λ` with
`|λ i| ≤ 1`. -/
theorem simplex_rounding (K : CompactConvex m)
    (hfull : ∃ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) :
    ∃ v : Fin (m + 1) → Fin m → ℝ, (∀ i, v i ∈ K.carrier) ∧ (edgeMat v).det ≠ 0 ∧
      ∀ x ∈ K.carrier, ∃ l : Fin m → ℝ, x = v 0 + edgeMat v *ᵥ l ∧ ∀ i, |l i| ≤ 1 := by
  obtain ⟨v, hvK, hmax⟩ := exists_max_simplex K
  obtain ⟨w, hwK, hw0⟩ := hfull
  have hpos : 0 < |(edgeMat v).det| :=
    lt_of_lt_of_le (abs_pos.mpr hw0) (hmax w hwK)
  have hD : (edgeMat v).det ≠ 0 := abs_pos.mp hpos
  refine ⟨v, hvK, hD, fun x hx => ?_⟩
  set E := edgeMat v with hE
  refine ⟨(E.det)⁻¹ • cramer E (x - v 0), ?_, fun i => ?_⟩
  · rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hD, one_smul]
    abel
  · rw [Pi.smul_apply, smul_eq_mul, cramer_apply, abs_mul, abs_inv]
    have hupd : ∀ l, Function.update v i.succ x l ∈ K.carrier := by
      intro l
      by_cases h : l = i.succ
      · subst h; simp [hx]
      · simp [Function.update, h, hvK l]
    have h1 := hmax _ hupd
    rw [edgeMat_update] at h1
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact h1

end SimplexRounding
end DefinableSelector
