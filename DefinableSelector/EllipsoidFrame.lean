import DefinableSelector.SimplexRounding
import DefinableSelector.SubspaceSteiner

/-!
# The ellipsoid frame of a convex body

From the maximal-simplex rounding `conv(v) ⊆ K ⊆ v 0 + E [-1, 1]^m` and the spectral theorem for
`E Eᵀ` we get an orthonormal frame `A` and scales `σ i > 0` (the singular values of `E`) in which
the body is boxed from both sides:

* `simplex_mem`: `v 0 + E t ∈ K` for `t ≥ 0` with `∑ t ≤ 1`.
* `ellipsoid_frame`: with the centre `z = v 0 + E (1/(2m), …, 1/(2m))`, every point of `K` has
  `|(A (x - z)) i| ≤ 2 m σ i`, and `z + Aᵀ y ∈ K` whenever every `|y i| ≤ σ i / (2 m²)`.

So `K` contains a box and lies in a box of the same shape, and the ratio of their half-widths
is `4 m³` in every eigen-direction. This replaces John's ellipsoid in the adaptive tree: the
eigen-scales `σ i` determine the flag blocks and their ratios.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace EllipsoidFrame

open EuclideanGeometry SpectralGraph RotatedFrame SimplexRounding

variable {m : ℕ}

/-- The simplex spanned by `v` lies in `K`. -/
lemma simplex_mem (K : CompactConvex m) {v : Fin (m + 1) → Fin m → ℝ} (hv : ∀ i, v i ∈ K.carrier)
    {t : Fin m → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i, t i ≤ 1) :
    v 0 + edgeMat v *ᵥ t ∈ K.carrier := by
  set w : Fin (m + 1) → ℝ := Fin.cons (1 - ∑ i, t i) t with hw
  have hw0 : ∀ i ∈ (univ : Finset (Fin (m + 1))), 0 ≤ w i := by
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hw, Fin.cons_zero]; linarith
    · simp only [hw, Fin.cons_succ]; exact ht0 j
  have hw1 : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_succ]; simp only [hw, Fin.cons_zero, Fin.cons_succ]; ring
  have hmem := K.convex.sum_mem hw0 hw1 (fun i _ => hv i)
  convert hmem using 1
  rw [Fin.sum_univ_succ]
  funext a
  simp only [hw, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, edgeMat, of_apply]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring_nf
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ => mul_comm (v j.succ a) (t j)]
  ring

/-- **The ellipsoid frame.** -/
theorem ellipsoid_frame (K : CompactConvex m) (hm : 1 ≤ m)
    (hfull : ∃ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, IsOrthMat A ∧ ∃ z : Fin m → ℝ, ∃ σ : Fin m → ℝ,
      (∀ i, 0 < σ i) ∧
      (∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤ 2 * m * σ i) ∧
      (∀ y : Fin m → ℝ, (∀ i, |y i| ≤ σ i / (2 * m ^ 2)) → z + Aᵀ *ᵥ y ∈ K.carrier) := by
  obtain ⟨v, hvK, hD, hround⟩ := simplex_rounding K hfull
  set E := edgeMat v with hE
  have hH : (E * Eᵀ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : U * Uᵀ = 1 := by
    rw [← hstar]; exact (mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have h2 : Uᵀ * U = 1 := by
    rw [← hstar]; exact (mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hdiag : Uᵀ * (E * Eᵀ) * U = diagonal hH.eigenvalues := by
    have := hH.star_mul_self_mul_eq_diagonal
    rw [← hU, hstar] at this
    rw [this]
    congr 1
  set G := Uᵀ * E with hG
  have hGG : G * Gᵀ = diagonal hH.eigenvalues := by
    rw [hG, transpose_mul, transpose_transpose, ← hdiag]
    simp only [Matrix.mul_assoc]
  -- rows of `G`
  set g : Fin m → Fin m → ℝ := fun i j => G i j with hg
  have hrow : ∀ i j, dot (g i) (g j) = (G * Gᵀ) i j := by
    intro i j; simp only [hg, dot, mul_apply, transpose_apply]
  have hGv : ∀ x i, (G *ᵥ x) i = dot (g i) x := fun x i => rfl
  have hdetG : G.det ≠ 0 := by
    have hU1 : Uᵀ.det * U.det = 1 := by rw [← det_mul, h2, det_one]
    rw [hG, det_mul]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hU1) hD
  set σ : Fin m → ℝ := fun i => eucNorm (g i) with hσ
  have hσpos : ∀ i, 0 < σ i := by
    intro i
    refine eucNorm_pos_iff.mpr fun h0 => hdetG ?_
    exact det_eq_zero_of_row_eq_zero i fun j => congrFun h0 j
  have hortho : ∀ i j, dot (g i) (g j) = if i = j then σ i ^ 2 else 0 := by
    intro i j
    split_ifs with h
    · subst h; rw [hσ]; simp only [eucNorm_sq, eucNormSq_eq_dot]
    · rw [hrow, hGG, diagonal_apply_ne _ h]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set c : Fin m → ℝ := fun _ => 1 / (2 * m) with hc
  have hc0 : 0 < 1 / (2 * (m : ℝ)) := by positivity
  have hc1 : 1 / (2 * (m : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  refine ⟨Uᵀ, ⟨by rw [transpose_transpose]; exact h1, by rw [transpose_transpose]; exact h2⟩,
    v 0 + E *ᵥ c, σ, hσpos, ?_, ?_⟩
  · -- outer box
    intro x hx i
    obtain ⟨l, rfl, hl⟩ := hround x hx
    have hxz : v 0 + E *ᵥ l - (v 0 + E *ᵥ c) = E *ᵥ (l - c) := by
      rw [mulVec_sub]; abel
    rw [hxz, mulVec_mulVec, ← hG, hGv]
    have hlc : eucNorm (l - c) ≤ 2 * m := by
      have hsq : eucNormSq (l - c) ≤ (2 * m) ^ 2 := by
        unfold eucNormSq
        have hterm : ∀ j ∈ (univ : Finset (Fin m)), ((l - c) j) ^ 2 ≤ 4 := by
          intro j _
          have h3 := abs_le.mp (hl j)
          simp only [Pi.sub_apply, hc]
          nlinarith
        calc ∑ j, ((l - c) j) ^ 2 ≤ ∑ _j : Fin m, (4 : ℝ) := Finset.sum_le_sum hterm
          _ = 4 * m := by simp [Finset.card_univ, mul_comm]
          _ ≤ (2 * m) ^ 2 := by nlinarith
      unfold eucNorm
      calc Real.sqrt (eucNormSq (l - c)) ≤ Real.sqrt ((2 * m) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * m := Real.sqrt_sq (by linarith)
    calc |dot (g i) (l - c)| ≤ eucNorm (g i) * eucNorm (l - c) := abs_dot_le_eucNorm_mul _ _
      _ ≤ σ i * (2 * m) := mul_le_mul_of_nonneg_left hlc (eucNorm_nonneg _)
      _ = 2 * m * σ i := by ring
  · -- inner box
    intro y hy
    rw [transpose_transpose]
    set d : Fin m → ℝ := fun i => y i / σ i ^ 2 with hd
    set l' := Gᵀ *ᵥ d with hl'
    have hGl : G *ᵥ l' = y := by
      funext i
      rw [hl', mulVec_mulVec]
      show ∑ j, (G * Gᵀ) i j * d j = y i
      simp_rw [← hrow, hortho, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hd]
      field_simp [(hσpos i).ne']
    have hm4 : (0 : ℝ) < 2 * m ^ 2 := by positivity
    have hl'sq : eucNormSq l' ≤ (1 / (2 * m)) ^ 2 := by
      have hdot : eucNormSq l' = dot d y := by
        rw [eucNormSq_eq_dot, hl', dot_mulVec_left, transpose_transpose, ← hl', hGl]
      rw [hdot]
      have hterm : ∀ i ∈ (univ : Finset (Fin m)), d i * y i ≤ 1 / (2 * m ^ 2) ^ 2 := by
        intro i _
        have hs := hσpos i
        have hyi : y i ^ 2 ≤ (σ i / (2 * m ^ 2)) ^ 2 := by
          rw [sq_le_sq, abs_of_pos (div_pos hs hm4)]; exact hy i
        have : d i * y i = y i ^ 2 / σ i ^ 2 := by rw [hd]; ring
        rw [this, div_le_iff₀ (by positivity)]
        calc y i ^ 2 ≤ (σ i / (2 * m ^ 2)) ^ 2 := hyi
          _ = 1 / (2 * m ^ 2) ^ 2 * σ i ^ 2 := by field_simp
      calc dot d y = ∑ i, d i * y i := rfl
        _ ≤ ∑ _i : Fin m, 1 / (2 * (m : ℝ) ^ 2) ^ 2 := Finset.sum_le_sum hterm
        _ = m * (1 / (2 * (m : ℝ) ^ 2) ^ 2) := by simp [Finset.card_univ]
        _ ≤ (1 / (2 * m)) ^ 2 := by
          have e1 : (m : ℝ) * (1 / (2 * m ^ 2) ^ 2) = (1 / (2 * m)) ^ 2 * (1 / m) := by
            field_simp; ring
          rw [e1]
          exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hm0]; exact hmR)
    have hl'i : ∀ j, |l' j| ≤ 1 / (2 * m) := by
      intro j
      have hj : l' j ^ 2 ≤ (1 / (2 * m)) ^ 2 := by
        refine le_trans ?_ hl'sq
        unfold eucNormSq
        exact Finset.single_le_sum (f := fun i => l' i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ j)
      rw [sq_le_sq, abs_of_pos hc0] at hj; exact hj
    have hmemK := simplex_mem K hvK (t := c + l') (fun j => by
        have := abs_le.mp (hl'i j); simp only [Pi.add_apply, hc]; linarith) (by
        calc ∑ j, (c + l') j ≤ ∑ _j : Fin m, 1 / (m : ℝ) :=
              Finset.sum_le_sum fun j _ => by
                have := abs_le.mp (hl'i j); simp only [Pi.add_apply, hc]
                have : 1 / (2 * (m : ℝ)) + 1 / (2 * m) = 1 / m := by
                  rw [div_add_div_same, div_eq_div_iff (by positivity) (by positivity)]; ring
                linarith
          _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    have hUo : IsOrthMat U := ⟨h2, h1⟩
    have hEl : E *ᵥ l' = U *ᵥ y :=
      calc E *ᵥ l' = U *ᵥ (Uᵀ *ᵥ (E *ᵥ l')) := (hUo.mulVec_transpose_mulVec _).symm
        _ = U *ᵥ (G *ᵥ l') := by rw [hG, ← mulVec_mulVec]
        _ = U *ᵥ y := by rw [hGl]
    convert hmemK using 1
    rw [mulVec_add, hEl, add_assoc]

end EllipsoidFrame
end DefinableSelector
