import DefinableSelector.SliceReframe
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# A Gram–Schmidt frame adapted to a slice plane

For a tilt `T : (Fin n → ℝ) → (Fin k → ℝ)` with `|T f| ≤ s|f|`, the plane `P = {(T g, g)}` gets an
orthonormal frame `R` (an orthogonal matrix on `Fin (k + n)`) whose first `k` rows span `P^⊥` and
whose last `n` rows are the Gram–Schmidt orthonormalisation of `(T e_0, e_0), (T e_1, e_1), …`.
In this frame the coordinate map `g ↦ R (T g, g)` is upper triangular with tiny off-diagonal
entries:

* `slice_frame_normal`: the first `k` coordinates of `R (T g, g)` vanish (`P` is flat in `R`);
* `slice_frame_flag`: coordinate `i` vanishes when `g` is supported on `{l < i}`;
* `slice_frame_off`: coordinate `i` is at most `s² |g|` when `g` is supported on `{l > i}`.

This is the frame in which the next level of the flag is measured, so the tilt of the plane does
not reappear as thin spread.
-/

open Matrix Set Submodule
open scoped InnerProductSpace RealInnerProductSpace

namespace DefinableSelector
namespace GSFrame

open EuclideanGeometry RotatedFrame SpectralGraph

variable {k n : ℕ}

/-- The plane vector `(T g, g)`. -/
def gv (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) : Fin (k + n) → ℝ :=
  Fin.append (T *ᵥ g) g

/-- The plane map as a linear map. -/
def gvLin (T : Matrix (Fin k) (Fin n) ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) where
  toFun := gv T
  map_add' g g' := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [gv, mulVec_add]
  map_smul' c g := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [gv, mulVec_smul]

/-- The `l`-th coordinate vector. -/
def ev (l : Fin n) : Fin n → ℝ := fun j => if l = j then 1 else 0

lemma gv_eq_sum (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) :
    gv T g = ∑ l, g l • gv T (ev l) := by
  have h := congrArg (gvLin T) (pi_eq_sum_univ g)
  rw [map_sum] at h
  simpa [gvLin, _root_.map_smul, ev] using h

/-- The family: the plane vectors `(T e_i, e_i)`, then the base coordinate vectors `(e_j, 0)`. -/
noncomputable def fam0 (T : Matrix (Fin k) (Fin n) ℝ) : Fin (n + k) → Fin (k + n) → ℝ :=
  Fin.append (fun i => gv T (ev i)) (fun j => Fin.append (fun a => if j = a then 1 else 0) 0)

lemma fam0_li (T : Matrix (Fin k) (Fin n) ℝ) : LinearIndependent ℝ (fam0 T) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpl : ∀ i, c (Fin.castAdd k i) = 0 := by
    intro i
    have h := congrFun hc (Fin.natAdd k i)
    rw [Finset.sum_apply, Fin.sum_univ_add] at h
    simpa [fam0, gv, ev, Fin.append_left, Fin.append_right] using h
  have hnm : ∀ j, c (Fin.natAdd n j) = 0 := by
    intro j
    have h := congrFun hc (Fin.castAdd n j)
    rw [Finset.sum_apply, Fin.sum_univ_add] at h
    simpa [fam0, gv, ev, Fin.append_left, Fin.append_right, hpl] using h
  intro a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact hpl i
  · exact hnm j

/-- The family in `EuclideanSpace`. -/
noncomputable def fam (T : Matrix (Fin k) (Fin n) ℝ) : Fin (n + k) → EuclideanSpace ℝ (Fin (k + n)) :=
  fun a => (eqv (k + n)).symm (fam0 T a)

lemma fam_li (T : Matrix (Fin k) (Fin n) ℝ) : LinearIndependent ℝ (fam T) :=
  (fam0_li T).map' (eqv (k + n)).symm.toLinearMap (LinearEquiv.ker _)

/-- The orthonormal Gram–Schmidt family. -/
noncomputable def gsu (T : Matrix (Fin k) (Fin n) ℝ) : Fin (n + k) → EuclideanSpace ℝ (Fin (k + n)) :=
  gramSchmidtNormed ℝ (fam T)

lemma gsu_orthonormal (T : Matrix (Fin k) (Fin n) ℝ) : Orthonormal ℝ (gsu T) :=
  gramSchmidt_orthonormal (fam_li T)

lemma span_gsu_Iio (T : Matrix (Fin k) (Fin n) ℝ) (c : Fin (n + k)) :
    span ℝ (gsu T '' Iio c) = span ℝ (fam T '' Iio c) := by
  rw [gsu, span_gramSchmidtNormed, span_gramSchmidt_Iio]

lemma span_gsu_Iic (T : Matrix (Fin k) (Fin n) ℝ) (c : Fin (n + k)) :
    span ℝ (gsu T '' Iic c) = span ℝ (fam T '' Iic c) := by
  rw [gsu, span_gramSchmidtNormed, span_gramSchmidt_Iic]

lemma inner_gsu_of_mem (T : Matrix (Fin k) (Fin n) ℝ) (c : Fin (n + k))
    {v : EuclideanSpace ℝ (Fin (k + n))} (hv : v ∈ span ℝ (fam T '' Iio c)) :
    ⟪gsu T c, v⟫ = 0 := by
  rw [← span_gsu_Iio] at hv
  have hle : span ℝ (gsu T '' Iio c) ≤ (ℝ ∙ gsu T c)ᗮ := by
    refine span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right]
    exact (gsu_orthonormal T).2 (ne_of_gt hl)
  exact mem_orthogonal_singleton_iff_inner_right.mp (hle hv)

lemma castAdd_lt_natAdd (i : Fin n) (j : Fin k) : Fin.castAdd k i < Fin.natAdd n j := by
  rw [Fin.lt_iff_val_lt_val]; simp; omega

/-- A plane vector supported below `c` lies in the span of the family below `c`. -/
lemma gv_mem_span (T : Matrix (Fin k) (Fin n) ℝ) (c : Fin (n + k)) (g : Fin n → ℝ)
    (hg : ∀ l, g l ≠ 0 → Fin.castAdd k l < c) :
    (eqv (k + n)).symm (gv T g) ∈ span ℝ (fam T '' Iio c) := by
  rw [gv_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [LinearEquiv.map_smul]
  by_cases h0 : g l = 0
  · rw [h0, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (subset_span ⟨Fin.castAdd k l, hg l h0, ?_⟩)
    simp [fam, fam0, Fin.append_left]

/-- Vectors supported on `{l ≤ i}`. -/
def suppLe (i : Fin n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {h : Fin n → ℝ | ∀ l : Fin n, i < l → h l = 0}
  add_mem' := fun {a b} ha hb l hl => by
    show a l + b l = 0; rw [ha l hl, hb l hl, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c x hx l hl => by
    show c * x l = 0; rw [hx l hl, mul_zero]

/-- The submodule of plane vectors `(T h, h)` with `h` supported on `{l ≤ i}`. -/
noncomputable def planeLe (T : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (k + n))) :=
  Submodule.map ((eqv (k + n)).symm.toLinearMap ∘ₗ gvLin T) (suppLe i)

lemma gsu_mem_planeLe (T : Matrix (Fin k) (Fin n) ℝ) (i : Fin n) :
    gsu T (Fin.castAdd k i) ∈ planeLe T i := by
  have h1 : gsu T (Fin.castAdd k i) ∈ span ℝ (gsu T '' Iic (Fin.castAdd k i)) :=
    subset_span ⟨_, Set.mem_Iic.mpr le_rfl, rfl⟩
  rw [span_gsu_Iic] at h1
  refine (span_le.mpr ?_) h1
  rintro _ ⟨a, ha, rfl⟩
  revert ha
  refine Fin.addCases (fun l => ?_) (fun j => ?_) a
  · intro ha
    have hl : l ≤ i := by
      have := Set.mem_Iic.mp ha
      rw [Fin.le_iff_val_le_val] at this ⊢; simpa using this
    refine Submodule.mem_map.mpr ⟨ev l, fun l' hl' => ?_, ?_⟩
    · show (if l = l' then (1 : ℝ) else 0) = 0
      rw [if_neg]; intro h; subst h; exact absurd hl (not_le.mpr hl')
    · simp [fam, fam0, Fin.append_left, gvLin]
  · intro ha
    exact absurd (Set.mem_Iic.mp ha) (not_le.mpr (castAdd_lt_natAdd i j))

/-- **The slice frame.** Rows `0, …, k-1` are the normal Gram–Schmidt vectors, rows `k + i` the
plane ones. -/
noncomputable def sliceFrame (T : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  Matrix.of fun r col => eqv (k + n) (gsu T (finAddFlip r)) col

lemma sliceFrame_mulVec (T : Matrix (Fin k) (Fin n) ℝ) (x : Fin (k + n) → ℝ) (r : Fin (k + n)) :
    (sliceFrame T *ᵥ x) r = ⟪gsu T (finAddFlip r), (eqv (k + n)).symm x⟫ := by
  rw [inner_eq_dot, LinearEquiv.apply_symm_apply]
  rfl

lemma isOrthMat_sliceFrame (T : Matrix (Fin k) (Fin n) ℝ) : IsOrthMat (sliceFrame T) := by
  have h1 : sliceFrame T * (sliceFrame T)ᵀ = 1 := by
    ext a b
    have e : (sliceFrame T * (sliceFrame T)ᵀ) a b = ⟪gsu T (finAddFlip a), gsu T (finAddFlip b)⟫ := by
      rw [inner_eq_dot]; simp [sliceFrame, mul_apply, dot]
    rw [e, orthonormal_iff_ite.mp (gsu_orthonormal T), one_apply]
    simp [finAddFlip.injective.eq_iff]
  exact ⟨Matrix.mul_eq_one_comm.mp h1, h1⟩

/-- **The plane is flat in the slice frame.** -/
theorem slice_frame_normal (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) (j : Fin k) :
    (sliceFrame T *ᵥ gv T g) (Fin.castAdd n j) = 0 := by
  rw [sliceFrame_mulVec, finAddFlip_apply_castAdd]
  exact inner_gsu_of_mem T _ (gv_mem_span T _ g fun l _ => castAdd_lt_natAdd l j)

/-- **The slice frame follows the coordinate flag of the plane.** -/
theorem slice_frame_flag (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n)
    (hg : ∀ l, i ≤ l → g l = 0) : (sliceFrame T *ᵥ gv T g) (Fin.natAdd k i) = 0 := by
  rw [sliceFrame_mulVec, finAddFlip_apply_natAdd]
  refine inner_gsu_of_mem T _ (gv_mem_span T _ g fun l hl => ?_)
  have : l < i := by
    by_contra h; exact hl (hg l (not_lt.mp h))
  rw [Fin.lt_iff_val_lt_val] at this ⊢; simpa using this

/-- **Off-diagonal entries are `O(s²)`.** -/
theorem slice_frame_off (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin n → ℝ) (i : Fin n)
    (hg : ∀ l, l ≤ i → g l = 0) :
    |(sliceFrame T *ᵥ gv T g) (Fin.natAdd k i)| ≤ s ^ 2 * eucNorm g := by
  rw [sliceFrame_mulVec, finAddFlip_apply_natAdd]
  obtain ⟨h, hh, he⟩ := Submodule.mem_map.mp (gsu_mem_planeLe T i)
  have hu : gsu T (Fin.castAdd k i) = (eqv (k + n)).symm (gv T h) := he.symm
  have hh : ∀ l, i < l → h l = 0 := hh
  rw [hu, inner_eq_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hnorm : eucNormSq (gv T h) = 1 := by
    have h1 := (gsu_orthonormal T).1 (Fin.castAdd k i)
    rw [hu] at h1
    have h2 : ⟪(eqv (k + n)).symm (gv T h), (eqv (k + n)).symm (gv T h)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [inner_eq_dot, LinearEquiv.apply_symm_apply] at h2
    rw [eucNormSq_eq_dot]; exact h2
  have hh1 : eucNorm h ≤ 1 := by
    have : eucNormSq h ≤ 1 := by
      rw [← hnorm, gv, SpectralGraph.eucNormSq_append]
      linarith [eucNormSq_nonneg (T *ᵥ h)]
    unfold eucNorm
    calc Real.sqrt (eucNormSq h) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  have hdis : dot h g = 0 := by
    unfold dot
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l ≤ i
    · rw [hg l hl, mul_zero]
    · rw [hh l (not_le.mp hl), zero_mul]
  rw [gv, gv, SpectralGraph.dot_append, hdis, add_zero]
  calc |dot (T *ᵥ h) (T *ᵥ g)| ≤ eucNorm (T *ᵥ h) * eucNorm (T *ᵥ g) := abs_dot_le_eucNorm_mul _ _
    _ ≤ (s * eucNorm h) * (s * eucNorm g) :=
        mul_le_mul (hT h) (hT g) (eucNorm_nonneg _) (mul_nonneg hs (eucNorm_nonneg _))
    _ ≤ (s * 1) * (s * eucNorm g) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 hs)
          (mul_nonneg hs (eucNorm_nonneg _))
    _ = s ^ 2 * eucNorm g := by ring

end GSFrame
end DefinableSelector
