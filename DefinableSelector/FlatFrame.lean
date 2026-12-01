import DefinableSelector.LevelSelector

/-!
# Frames for flat bodies, and the selector on all bodies

`all_sand`: **every** compact convex body `K ⊂ ℝ^N` lies in `Sand N N (4N³)`, flat bodies
included. A body either contains a nondegenerate simplex (`full_or_flat`), where the sorted
ellipsoid frame applies (`LevelClass.sand_full`), or it lies in a hyperplane `⟨x, w⟩ = α`. In the
second case a Householder rotation `H` turns `w` into the last coordinate (`exists_rot_last`).
The rotated body, without its last coordinate, is a body in `ℝ^{N-1}`, framed by induction, and
the frame lifts with a zero last width (`sand_lift`).

`lipschitz_selector`: so the level-recursive selector `Tsel m m (4m³)` is, on **all** compact
convex bodies of `ℝ^m`, translation-equivariant, selects a point of the body, and is Lipschitz
for the Hausdorff distance. This is the Lipschitz half of Theorem 1 with one selector for every
body. The step selectors still fall back to the exact Steiner point, so definability is not part
of this statement.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlatFrame

open EuclideanGeometry RotatedFrame SliceSandwich LevelClass LevelSelector GapRecursion
  GaussianSteiner SimplexRounding

/-! ### Full or flat -/

/-- **A body contains a nondegenerate simplex or lies in a hyperplane.** -/
theorem full_or_flat {N : ℕ} (K : CompactConvex N) :
    (∃ w : Fin (N + 1) → Fin N → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) ∨
      ∃ u : Fin N → ℝ, u ≠ 0 ∧ ∃ α : ℝ, ∀ x ∈ K.carrier, dot x u = α := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  set t : Set (Fin N → ℝ) := (fun x => x - x₀) '' K.carrier with ht
  by_cases hW : Submodule.span ℝ t = ⊤
  · left
    obtain ⟨b, hbt, hbspan, hbli⟩ := exists_linearIndependent ℝ t
    haveI : Fintype b := (hbli.set_finite_of_isNoetherian).fintype
    have hcard : Fintype.card b = N := by
      have h1 := finrank_span_set_eq_card hbli
      rw [hbspan, hW, finrank_top, Module.finrank_fin_fun] at h1
      rw [← Set.toFinset_card]; exact h1.symm
    set e : Fin N ≃ b := (Fintype.equivFinOfCardEq hcard).symm with he
    set v : Fin N → Fin N → ℝ := fun j => (e j : Fin N → ℝ) with hv
    have hvt : ∀ j, x₀ + v j ∈ K.carrier := fun j => by
      obtain ⟨x, hx, hxe⟩ := hbt (e j).2
      simp only at hxe
      have : x₀ + v j = x := by simp only [hv]; rw [← hxe]; simp
      rw [this]; exact hx
    set w : Fin (N + 1) → Fin N → ℝ := Fin.cons x₀ fun j => x₀ + v j with hw
    refine ⟨w, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [hw, Fin.cons_zero]; exact hx₀
      · rw [hw, Fin.cons_succ]; exact hvt j
    have hE : edgeMat w = Matrix.of fun i j => v j i := by
      ext i j; simp [edgeMat, hw]
    have hli : LinearIndependent ℝ v := hbli.comp e e.injective
    have hu : IsUnit (edgeMat w) := by
      rw [← linearIndependent_cols_iff_isUnit, hE]; exact hli
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  · right
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hW)
    set u : Fin N → ℝ := fun i => f (Pi.single i 1) with hu
    have hfu : ∀ x, f x = dot x u := by
      intro x
      have hx : x = ∑ i, x i • (Pi.single i 1 : Fin N → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      simp only [map_sum, _root_.map_smul, smul_eq_mul, dot, hu]
    refine ⟨u, fun h0 => hf0 (LinearMap.ext fun x => ?_), dot x₀ u, fun x hx => ?_⟩
    · rw [hfu, h0]; simp [dot]
    · have hmem : x - x₀ ∈ LinearMap.ker f := hle (Submodule.subset_span ⟨x, hx, rfl⟩)
      rw [LinearMap.mem_ker, hfu, dot_sub_left] at hmem; linarith

/-! ### The Householder rotation -/

lemma mat_eq_one_of_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (h : ∀ y, M *ᵥ y = y) :
    M = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  rw [Matrix.one_apply]
  simpa [Pi.single_apply, eq_comm] using this

lemma vecMulVec_mulVec' {n : ℕ} (v y : Fin n → ℝ) : vecMulVec v v *ᵥ y = dot y v • v := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dot]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **A rotation whose last coordinate is `⟨·, w⟩`** for a unit vector `w`. -/
theorem exists_rot_last {N : ℕ} (w : Fin (N + 1) → ℝ) (hw : eucNorm w = 1) :
    ∃ H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, IsOrthMat H ∧
      ∀ x, (H *ᵥ x) (Fin.last N) = dot x w := by
  set e : Fin (N + 1) → ℝ := Pi.single (Fin.last N) 1 with he
  have hdote : ∀ x, dot x e = x (Fin.last N) := fun x => by
    simp [dot, he, Pi.single_apply]
  by_cases hwe : w = e
  · refine ⟨1, ⟨by simp, by simp⟩, fun x => ?_⟩
    rw [one_mulVec, hwe, hdote]
  set v := w - e with hv
  have hv0 : v ≠ 0 := fun h => hwe (sub_eq_zero.mp h)
  have hvv : 0 < dot v v := by
    rw [← eucNormSq_eq_dot, ← eucNorm_sq]; exact pow_pos (eucNorm_pos_iff.mpr hv0) 2
  have hww : dot w w = 1 := by rw [← eucNormSq_eq_dot, ← eucNorm_sq, hw]; norm_num
  set c := 2 / dot v v with hc
  set H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 1 - c • vecMulVec v v with hH
  have hHy : ∀ y, H *ᵥ y = y - (c * dot y v) • v := fun y => by
    rw [hH, sub_mulVec, one_mulVec, smul_mulVec_assoc, vecMulVec_mulVec', smul_smul]
  have hHt : Hᵀ = H := by
    rw [hH, transpose_sub, transpose_one, transpose_smul]
    congr 2
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hcv : c * dot v v = 2 := by rw [hc]; field_simp
  have hHH : H * H = 1 := by
    refine mat_eq_one_of_mulVec fun y => ?_
    rw [← mulVec_mulVec, hHy (H *ᵥ y), hHy y]
    have : dot (y - (c * dot y v) • v) v = - dot y v := by
      rw [dot_sub_left, dot_smul_left]
      have : c * dot y v * dot v v = 2 * dot y v := by
        rw [show c * dot y v * dot v v = (c * dot v v) * dot y v by ring, hcv]
      linarith
    rw [this]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨H, ⟨by rw [hHt, hHH], by rw [hHt, hHH]⟩, fun x => ?_⟩
  rw [hHy x]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvl : v (Fin.last N) = w (Fin.last N) - 1 := by
    rw [hv, Pi.sub_apply, he, Pi.single_eq_same]
  have hxv : dot x v = dot x w - x (Fin.last N) := by rw [hv, dot_sub_right, hdote]
  have hvv' : dot v v = 2 - 2 * w (Fin.last N) := by
    rw [hv, dot_sub_left, dot_sub_right, dot_sub_right, hww, hdote, dot_comm e w, hdote, hdote,
      he, Pi.single_eq_same]; ring
  have hne2 : (2 : ℝ) - 2 * w (Fin.last N) ≠ 0 := by rw [← hvv']; exact hvv.ne'
  have key : 2 / (2 - 2 * w (Fin.last N)) * (dot x w - x (Fin.last N)) *
      (w (Fin.last N) - 1) = -(dot x w - x (Fin.last N)) := by
    field_simp; ring
  rw [hc, hvl, hxv, hvv', key]; ring

/-! ### Dropping the last coordinate -/

/-- The image of a body under a linear map. -/
noncomputable def imgCC {a b : ℕ} (f : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) (K : CompactConvex a) :
    CompactConvex b where
  carrier := f '' K.carrier
  nonempty := K.nonempty.image _
  isCompact := K.isCompact.image f.continuous_of_finiteDimensional
  convex := K.convex.linear_image f

/-- Rotate by `H` and drop the last coordinate. -/
noncomputable def dropLin {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  (LinearMap.funLeft ℝ ℝ Fin.castSucc).comp (Matrix.mulVecLin H)

lemma dropLin_apply {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (x : Fin (N + 1) → ℝ) :
    dropLin H x = Fin.init (H *ᵥ x) := rfl

/-- The block matrix `diag(A', 1)`. -/
def blk {N : ℕ} (A' : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => A' i' j') j) i

lemma blk_mulVec_castSucc {N : ℕ} (A' : Matrix (Fin N) (Fin N) ℝ) (y : Fin (N + 1) → ℝ)
    (i : Fin N) : (blk A' *ᵥ y) (Fin.castSucc i) = (A' *ᵥ Fin.init y) i := by
  simp [blk, mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init]

lemma blk_mulVec_last {N : ℕ} (A' : Matrix (Fin N) (Fin N) ℝ) (y : Fin (N + 1) → ℝ) :
    (blk A' *ᵥ y) (Fin.last N) = y (Fin.last N) := by
  simp [blk, mulVec, dotProduct, Fin.sum_univ_castSucc]

lemma blk_transpose {N : ℕ} (A' : Matrix (Fin N) (Fin N) ℝ) : (blk A')ᵀ = blk A'ᵀ := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [blk]

lemma init_blk {N : ℕ} (A' : Matrix (Fin N) (Fin N) ℝ) (y : Fin (N + 1) → ℝ) :
    Fin.init (blk A' *ᵥ y) = A' *ᵥ Fin.init y := by
  funext i; exact blk_mulVec_castSucc A' y i

lemma blk_mul_self {N : ℕ} {A' B' : Matrix (Fin N) (Fin N) ℝ} (h : B' * A' = 1) :
    blk B' * blk A' = 1 := by
  refine mat_eq_one_of_mulVec fun y => ?_
  rw [← mulVec_mulVec]
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · rw [blk_mulVec_last, blk_mulVec_last]
  · rw [blk_mulVec_castSucc, init_blk, mulVec_mulVec, h, one_mulVec]; rfl

lemma isOrthMat_blk {N : ℕ} {A' : Matrix (Fin N) (Fin N) ℝ} (hA' : IsOrthMat A') :
    IsOrthMat (blk A') :=
  ⟨by rw [blk_transpose]; exact blk_mul_self hA'.1, by rw [blk_transpose]; exact blk_mul_self hA'.2⟩

/-- **Lifting a frame of the dropped body.** -/
theorem sand_lift {N : ℕ} {Λ : ℝ} (K : CompactConvex (N + 1))
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hH : IsOrthMat H) {w : Fin (N + 1) → ℝ} {α : ℝ}
    (hlast : ∀ x, (H *ᵥ x) (Fin.last N) = dot x w) (hα : ∀ x ∈ K.carrier, dot x w = α)
    (h : Sand N N Λ (imgCC (dropLin H) K)) : Sand (N + 1) (N + 1) Λ K := by
  obtain ⟨A', hA', c', lo, hi, h1, h2, h3, h4, h5, h6, hSW⟩ := h
  have hhiN : hi N = 0 := h6 N le_rfl
  have hloN : lo N = 0 := le_antisymm ((h4 N).trans hhiN.le) (h3 N)
  have hAo := isOrthMat_mul (isOrthMat_blk hA') hH
  refine ⟨blk A' * H, hAo, Fin.snoc c' α, lo, hi, h1, h2, h3, h4, h5,
    fun i hi' => h6 i (by omega), fun y hy => ?_, fun z hz i => ?_⟩
  · have hyl : y (Fin.last N) = 0 := by
      have := hy (Fin.last N)
      simp only [Fin.val_last, hloN] at this
      exact abs_nonpos_iff.mp this
    obtain ⟨x', hx', hx'e⟩ := (mem_rotCC hA' _).mp
      (hSW.1 (Fin.init y) fun i => by simpa [Fin.init] using hy (Fin.castSucc i))
    obtain ⟨x, hx, rfl⟩ := hx'
    refine (mem_rotCC hAo K).mpr ⟨x, hx, ?_⟩
    rw [← mulVec_mulVec]
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [blk_mulVec_last, hlast, hα x hx, Pi.add_apply, Fin.snoc_last, hyl, add_zero]
    · rw [blk_mulVec_castSucc, Pi.add_apply, Fin.snoc_castSucc]
      have := congrFun hx'e i'
      rw [dropLin_apply] at this
      rw [this]; rfl
  · obtain ⟨x, hx, rfl⟩ := (mem_rotCC hAo K).mp hz
    rw [← mulVec_mulVec]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rw [Pi.sub_apply, blk_mulVec_last, hlast, hα x hx, Fin.snoc_last, sub_self, abs_zero]
      show 0 ≤ hi (Fin.last N : ℕ)
      rw [Fin.val_last, hhiN]
    · rw [Pi.sub_apply, blk_mulVec_castSucc, Fin.snoc_castSucc]
      have := hSW.2 (A' *ᵥ dropLin H x) ((mem_rotCC hA' _).mpr ⟨dropLin H x, ⟨x, hx, rfl⟩, rfl⟩) i'
      rw [dropLin_apply, Pi.sub_apply] at this
      simpa [Fin.coe_castSucc] using this

/-! ### Every body is framed -/

lemma sand_mono {N d : ℕ} {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') {S : CompactConvex N} (h : Sand N d Λ S) :
    Sand N d Λ' S := by
  obtain ⟨A, hA, c, lo, hi, h1, h2, h3, h4, h5, h6, hSW⟩ := h
  exact ⟨A, hA, c, lo, hi, h1, h2, h3, h4,
    fun i => (h5 i).trans (mul_le_mul_of_nonneg_right hΛ (h3 i)), h6, hSW⟩

lemma sand_zero {Λ : ℝ} (K : CompactConvex 0) : Sand 0 0 Λ K := by
  refine ⟨1, ⟨by simp, by simp⟩, 0, fun _ => 0, fun _ => 0, antitone_const, antitone_const,
    fun _ => le_rfl, fun _ => le_rfl, fun _ => by simp, fun _ _ => rfl, fun y _ => ?_,
    fun z _ i => i.elim0⟩
  obtain ⟨p, hp⟩ := (rotCC 1 ⟨by simp, by simp⟩ K).nonempty
  convert hp using 1

/-- **Every compact convex body of `ℝ^N` lies in `Sand N N (4N³)`.** -/
theorem all_sand : ∀ (N : ℕ) (K : CompactConvex N), Sand N N (4 * (N : ℝ) ^ 3) K
  | 0, K => sand_zero K
  | N + 1, K => by
    rcases full_or_flat K with hfull | ⟨u, hu0, α, hα⟩
    · exact sand_full (by omega) K hfull
    · have hun := eucNorm_pos_iff.mpr hu0
      set w := (eucNorm u)⁻¹ • u with hwdef
      have hw : eucNorm w = 1 := by
        rw [hwdef, eucNorm_smul, abs_inv, abs_of_pos hun, inv_mul_cancel₀ hun.ne']
      obtain ⟨H, hH, hlast⟩ := exists_rot_last w hw
      have hαw : ∀ x ∈ K.carrier, dot x w = (eucNorm u)⁻¹ * α := fun x hx => by
        rw [hwdef, dot_smul_right, hα x hx]
      have hN : 4 * (N : ℝ) ^ 3 ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ 3 := by
        push_cast
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        nlinarith [pow_le_pow_left₀ this (by linarith : (N : ℝ) ≤ N + 1) 3]
      exact sand_mono hN (sand_lift K hH hlast hαw (all_sand N (imgCC (dropLin H) K)))

/-! ### The selector on all bodies -/

/-- **Theorem 1, Lipschitz half, for all bodies.** The level-recursive selector `Tsel m m (4m³)`
is translation-equivariant, selects a point of every compact convex body of `ℝ^m`, and is
Lipschitz for the Hausdorff distance on all of them. -/
theorem lipschitz_selector (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (K : CompactConvex m) (a : Fin m → ℝ),
        Tsel m m (4 * (m : ℝ) ^ 3) (translateCC K a) = Tsel m m (4 * (m : ℝ) ^ 3) K + a) ∧
      (∀ K : CompactConvex m, Tsel m m (4 * (m : ℝ) ^ 3) K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex m) (δ : ℝ), 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (Tsel m m (4 * (m : ℝ) ^ 3) K - Tsel m m (4 * (m : ℝ) ^ 3) L) ≤ C * δ) := by
  have hΛ : (1 : ℝ) ≤ 4 * (m : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [pow_le_pow_left₀ zero_le_one this 3]
  obtain ⟨C, hC⟩ := tsel_lip m hm m le_rfl _ hΛ
  exact ⟨C, hC.hC, hC.trans, fun K => hC.mem K (all_sand m K),
    fun K L δ hδ hH => hC.lip K L δ (all_sand m K) (all_sand m L) hδ hH⟩

end FlatFrame
end DefinableSelector
