import DefinableSelector.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Function

/-!
# DefinableSelector.EuclideanGeometry

General-dimension Euclidean geometry on `Fin m → ℝ` for `CompactConvex m`:
* inner product `dot`, squared norm `eucNormSq`, Euclidean norm `eucNorm`,
  Cauchy–Schwarz, triangle inequality, and orthogonal coordinate splitting;
* support function `supp`, Euclidean Hausdorff relation `EucHausdorffLe`, and
  1-Lipschitzness of `supp`, coordinate half-widths `halfWidth`, and sorted
  half-widths `sortedHalfWidth`;
* coordinate subspace projections `projVec`/`projCC`, slices `sliceCC`, and
  translations `translateCC`;
* nearest-point separation and Euclidean depth-ball characterization;
* the frame-aligned box class `InBoxClass m Λ K` (`𝒦_box(Λ)`).
-/

open Set Finset

namespace DefinableSelector
namespace EuclideanGeometry

section BasicEuclidean

variable {m : ℕ}

/-- Standard Euclidean dot product on `Fin m → ℝ`. -/
def dot (x u : Fin m → ℝ) : ℝ := ∑ i : Fin m, x i * u i

/-- Squared Euclidean norm on `Fin m → ℝ`. -/
def eucNormSq (x : Fin m → ℝ) : ℝ := ∑ i : Fin m, (x i) ^ 2

/-- Euclidean norm on `Fin m → ℝ`. -/
noncomputable def eucNorm (x : Fin m → ℝ) : ℝ := Real.sqrt (eucNormSq x)

lemma eucNormSq_nonneg (x : Fin m → ℝ) : 0 ≤ eucNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma eucNorm_nonneg (x : Fin m → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

@[simp] lemma eucNorm_sq (x : Fin m → ℝ) : (eucNorm x) ^ 2 = eucNormSq x :=
  Real.sq_sqrt (eucNormSq_nonneg x)

lemma eucNormSq_eq_dot (x : Fin m → ℝ) : eucNormSq x = dot x x := by
  unfold eucNormSq dot
  refine Finset.sum_congr rfl fun i _ => sq (x i)

@[simp] lemma dot_zero_left (u : Fin m → ℝ) : dot 0 u = 0 := by
  simp [dot]

@[simp] lemma dot_zero_right (x : Fin m → ℝ) : dot x 0 = 0 := by
  simp [dot]

@[simp] lemma eucNormSq_zero : eucNormSq (0 : Fin m → ℝ) = 0 := by
  simp [eucNormSq]

@[simp] lemma eucNorm_zero : eucNorm (0 : Fin m → ℝ) = 0 := by
  simp [eucNorm]

lemma dot_comm (x y : Fin m → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dot_add_left (x y u : Fin m → ℝ) : dot (x + y) u = dot x u + dot y u := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [add_mul]

lemma dot_add_right (x u v : Fin m → ℝ) : dot x (u + v) = dot x u + dot x v := by
  rw [dot_comm, dot_add_left, dot_comm u, dot_comm v]

lemma dot_sub_left (x y u : Fin m → ℝ) : dot (x - y) u = dot x u - dot y u := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]

lemma dot_sub_right (x u v : Fin m → ℝ) : dot x (u - v) = dot x u - dot x v := by
  rw [dot_comm, dot_sub_left, dot_comm u, dot_comm v]

lemma dot_smul_left (a : ℝ) (x u : Fin m → ℝ) : dot (a • x) u = a * dot x u := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

lemma dot_smul_right (a : ℝ) (x u : Fin m → ℝ) : dot x (a • u) = a * dot x u := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left (x u : Fin m → ℝ) : dot (-x) u = -dot x u := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp

lemma dot_neg_right (x u : Fin m → ℝ) : dot x (-u) = -dot x u := by
  rw [dot_comm, dot_neg_left, dot_comm]

lemma eucNormSq_neg (x : Fin m → ℝ) : eucNormSq (-x) = eucNormSq x := by
  unfold eucNormSq
  refine Finset.sum_congr rfl fun i _ => by simp

lemma eucNorm_neg (x : Fin m → ℝ) : eucNorm (-x) = eucNorm x := by
  unfold eucNorm; rw [eucNormSq_neg]

lemma eucNorm_sub_rev (x y : Fin m → ℝ) : eucNorm (x - y) = eucNorm (y - x) := by
  rw [← neg_sub y x, eucNorm_neg]

lemma eucNormSq_smul (a : ℝ) (x : Fin m → ℝ) : eucNormSq (a • x) = a ^ 2 * eucNormSq x := by
  unfold eucNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_pow]

lemma eucNorm_smul (a : ℝ) (x : Fin m → ℝ) : eucNorm (a • x) = |a| * eucNorm x := by
  unfold eucNorm
  rw [eucNormSq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma eucNormSq_add (x y : Fin m → ℝ) :
    eucNormSq (x + y) = eucNormSq x + 2 * dot x y + eucNormSq y := by
  unfold eucNormSq dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

lemma eucNormSq_sub (x y : Fin m → ℝ) :
    eucNormSq (x - y) = eucNormSq x - 2 * dot x y + eucNormSq y := by
  rw [sub_eq_add_neg, eucNormSq_add, dot_neg_right, eucNormSq_neg]; ring

lemma eucNormSq_eq_zero {x : Fin m → ℝ} : eucNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold eucNormSq at h
    funext i
    have hi : (x i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin m => (x j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      dsimp only at hle
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl; exact eucNormSq_zero

lemma eucNorm_eq_zero {x : Fin m → ℝ} : eucNorm x = 0 ↔ x = 0 := by
  rw [eucNorm, Real.sqrt_eq_zero (eucNormSq_nonneg x), eucNormSq_eq_zero]

lemma eucNorm_pos_iff {x : Fin m → ℝ} : 0 < eucNorm x ↔ x ≠ 0 := by
  constructor
  · intro h hx; rw [hx, eucNorm_zero] at h; exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (eucNorm_nonneg x) (Ne.symm (mt eucNorm_eq_zero.mp h))

/-- Cauchy–Schwarz inequality for `dot` and `eucNorm`. -/
lemma abs_dot_le_eucNorm_mul (x u : Fin m → ℝ) :
    |dot x u| ≤ eucNorm x * eucNorm u := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) x u
  change (dot x u) ^ 2 ≤ eucNormSq x * eucNormSq u at hcs
  have hsq : (dot x u) ^ 2 ≤ (eucNorm x * eucNorm u) ^ 2 := by
    rw [mul_pow, eucNorm_sq, eucNorm_sq]
    exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg u)))

lemma dot_le_eucNorm_mul (x u : Fin m → ℝ) :
    dot x u ≤ eucNorm x * eucNorm u :=
  le_trans (le_abs_self _) (abs_dot_le_eucNorm_mul x u)

/-- Triangle inequality for `eucNorm`. -/
lemma eucNorm_add_le (x y : Fin m → ℝ) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsq : eucNormSq (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucNormSq_add, add_sq, eucNorm_sq, eucNorm_sq]
    linarith [dot_le_eucNorm_mul x y]
  have hnn : 0 ≤ eucNorm x + eucNorm y := add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

lemma eucNorm_sub_le (x y : Fin m → ℝ) : eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  rw [sub_eq_add_neg, ← eucNorm_neg y]
  exact eucNorm_add_le x (-y)

lemma eucNorm_sub_le_trans (x y z : Fin m → ℝ) :
    eucNorm (x - z) ≤ eucNorm (x - y) + eucNorm (y - z) := by
  have : x - z = (x - y) + (y - z) := by abel
  rw [this]
  exact eucNorm_add_le _ _

lemma eucNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℝ) :
    eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucNorm (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact le_trans (eucNorm_add_le _ _) (add_le_add_left ih _)

lemma abs_apply_le_eucNorm (x : Fin m → ℝ) (i : Fin m) : |x i| ≤ eucNorm x := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma eucNorm_le_sqrt_card_mul {x : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin m, |x i| ≤ C) :
    eucNorm x ≤ Real.sqrt m * C := by
  rw [← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  apply Real.sqrt_le_sqrt
  calc eucNormSq x = ∑ i : Fin m, (x i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin m, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (m : ℝ) * C ^ 2 := by simp [Finset.sum_const]

lemma eucNorm_eq_sup_dot (x : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : Fin m → ℝ, eucNormSq u = 1 → dot x u ≤ C) :
    eucNorm x ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  · have hpos : 0 < eucNorm x := eucNorm_pos_iff.mpr hx
    set u : Fin m → ℝ := (eucNorm x)⁻¹ • x
    have hu : eucNormSq u = 1 := by
      rw [eucNormSq_smul, ← eucNorm_sq x, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    have hdot : dot x u = eucNorm x := by
      rw [dot_smul_right, ← eucNormSq_eq_dot, ← eucNorm_sq x, sq]
      field_simp [hpos.ne']
    rw [← hdot]
    exact h u hu

lemma continuous_dot_left (u : Fin m → ℝ) : Continuous (fun x : Fin m → ℝ => dot x u) := by
  unfold dot
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

lemma continuous_eucNormSq : Continuous (eucNormSq (m := m)) := by
  unfold eucNormSq
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

lemma continuous_eucNorm : Continuous (eucNorm (m := m)) :=
  Real.continuous_sqrt.comp continuous_eucNormSq

/-- Basis vector `e_i` in `Fin m → ℝ`. -/
def stdBasis (i : Fin m) : Fin m → ℝ := Pi.single i 1

lemma dot_stdBasis_right (x : Fin m → ℝ) (i : Fin m) : dot x (stdBasis i) = x i := by
  unfold dot stdBasis
  simp [Pi.single_apply]

lemma eucNormSq_stdBasis (i : Fin m) : eucNormSq (stdBasis i) = 1 := by
  unfold eucNormSq stdBasis
  simp [Pi.single_apply]

lemma eucNorm_stdBasis (i : Fin m) : eucNorm (stdBasis i) = 1 := by
  rw [eucNorm, eucNormSq_stdBasis, Real.sqrt_one]

/-- Squared Euclidean norm splits orthogonally across `s` and `sᶜ`. -/
lemma eucNormSq_split (s : Finset (Fin m)) (x : Fin m → ℝ) :
    eucNormSq x = (∑ i ∈ s, (x i) ^ 2) + ∑ i ∈ sᶜ, (x i) ^ 2 := by
  unfold eucNormSq
  rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]

end BasicEuclidean

section SupportAndHausdorff

variable {m : ℕ}

/-- Support function `h_K(u) = sup_{x ∈ K} ⟨x, u⟩` on `CompactConvex m`. -/
noncomputable def supp (K : CompactConvex m) (u : Fin m → ℝ) : ℝ :=
  sSup ((fun x : Fin m → ℝ => dot x u) '' K.carrier)

lemma suppImage_isCompact (K : CompactConvex m) (u : Fin m → ℝ) :
    IsCompact ((fun x : Fin m → ℝ => dot x u) '' K.carrier) :=
  K.isCompact.image (continuous_dot_left u)

lemma exists_mem_supp (K : CompactConvex m) (u : Fin m → ℝ) :
    ∃ x ∈ K.carrier, dot x u = supp K u := by
  obtain ⟨x, hxK, hmax⟩ :=
    K.isCompact.exists_isMaxOn K.nonempty (continuous_dot_left u).continuousOn
  refine ⟨x, hxK, ?_⟩
  have hgreat : IsGreatest ((fun y : Fin m → ℝ => dot y u) '' K.carrier) (dot x u) :=
    ⟨⟨x, hxK, rfl⟩, by rintro _ ⟨y, hyK, rfl⟩; exact hmax hyK⟩
  exact hgreat.csSup_eq.symm

lemma dot_le_supp (K : CompactConvex m) (u : Fin m → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ K.carrier) : dot x u ≤ supp K u :=
  le_csSup (suppImage_isCompact K u).bddAbove ⟨x, hx, rfl⟩

@[simp] lemma supp_zero (K : CompactConvex m) : supp K 0 = 0 := by
  obtain ⟨x, hxK, hx⟩ := exists_mem_supp K 0
  rw [← hx, dot_zero_right]

lemma supp_add_le (K : CompactConvex m) (u v : Fin m → ℝ) :
    supp K (u + v) ≤ supp K u + supp K v := by
  obtain ⟨x, hxK, hx⟩ := exists_mem_supp K (u + v)
  rw [← hx, dot_add_right]
  exact add_le_add (dot_le_supp K u hxK) (dot_le_supp K v hxK)

lemma supp_smul_nonneg (K : CompactConvex m) {a : ℝ} (ha : 0 ≤ a) (u : Fin m → ℝ) :
    supp K (a • u) = a * supp K u := by
  apply le_antisymm
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K (a • u)
    rw [← hx, dot_smul_right]
    exact mul_le_mul_of_nonneg_left (dot_le_supp K u hxK) ha
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K u
    rw [← hx, ← dot_smul_right]
    exact dot_le_supp K (a • u) hxK

lemma supp_sub_le_of_bound (K : CompactConvex m) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R) (u v : Fin m → ℝ) :
    |supp K u - supp K v| ≤ R * eucNorm (u - v) := by
  rw [abs_le]
  constructor
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K v
    have hxu := dot_le_supp K u hxK
    have hdiff : dot x (v - u) ≤ R * eucNorm (u - v) := by
      calc dot x (v - u) ≤ eucNorm x * eucNorm (v - u) := dot_le_eucNorm_mul _ _
        _ = eucNorm x * eucNorm (u - v) := by rw [eucNorm_sub_rev]
        _ ≤ R * eucNorm (u - v) := mul_le_mul_of_nonneg_right (hR x hxK) (eucNorm_nonneg _)
    rw [dot_sub_right] at hdiff
    linarith
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K u
    have hxv := dot_le_supp K v hxK
    have hdiff : dot x (u - v) ≤ R * eucNorm (u - v) := by
      calc dot x (u - v) ≤ eucNorm x * eucNorm (u - v) := dot_le_eucNorm_mul _ _
        _ ≤ R * eucNorm (u - v) := mul_le_mul_of_nonneg_right (hR x hxK) (eucNorm_nonneg _)
    rw [dot_sub_right] at hdiff
    linarith

lemma continuous_supp (K : CompactConvex m) : Continuous (supp K) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K.carrier, eucNorm x ≤ R := by
    obtain ⟨x₀, hx₀, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
    exact ⟨eucNorm x₀, eucNorm_nonneg x₀, fun x hx => hmax hx⟩
  have hden_pos : 0 < (R + 1) * (Real.sqrt m + 1) :=
    mul_pos (by linarith [hR.1]) (by linarith [Real.sqrt_nonneg m])
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / ((R + 1) * (Real.sqrt m + 1)), div_pos hε hden_pos, fun v hv => ?_⟩
  rw [Real.dist_eq]
  have hnorm : eucNorm (v - u) ≤ Real.sqrt m * dist v u := by
    apply eucNorm_le_sqrt_card_mul dist_nonneg
    intro i
    simpa [Real.dist_eq] using dist_le_pi_dist v u i
  calc |supp K v - supp K u| ≤ R * eucNorm (v - u) := supp_sub_le_of_bound K hR.2 v u
    _ ≤ R * (Real.sqrt m * dist v u) := mul_le_mul_of_nonneg_left hnorm hR.1
    _ ≤ (R + 1) * (Real.sqrt m + 1) * dist v u := by
        have h1 : R * Real.sqrt m ≤ (R + 1) * (Real.sqrt m + 1) := by
          nlinarith [hR.1, Real.sqrt_nonneg m]
        nlinarith [dist_nonneg (x := v) (y := u)]
    _ < (R + 1) * (Real.sqrt m + 1) * (ε / ((R + 1) * (Real.sqrt m + 1))) :=
        mul_lt_mul_of_pos_left hv hden_pos
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

lemma supp_convexOn (K : CompactConvex m) : ConvexOn ℝ Set.univ (supp K) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ => ?_⟩
  calc supp K (a • u + b • v) ≤ supp K (a • u) + supp K (b • v) := supp_add_le K _ _
    _ = a * supp K u + b * supp K v := by rw [supp_smul_nonneg K ha, supp_smul_nonneg K hb]

/-- Euclidean Hausdorff distance bound `d_{H,2}(K, L) ≤ δ` on `CompactConvex m`. -/
def EucHausdorffLe (K L : CompactConvex m) (δ : ℝ) : Prop :=
  (∀ x ∈ K.carrier, ∃ y ∈ L.carrier, eucNorm (x - y) ≤ δ) ∧
  (∀ y ∈ L.carrier, ∃ x ∈ K.carrier, eucNorm (x - y) ≤ δ)

lemma EucHausdorffLe.refl (K : CompactConvex m) {δ : ℝ} (hδ : 0 ≤ δ) :
    EucHausdorffLe K K δ :=
  ⟨fun x hx => ⟨x, hx, by simp [hδ]⟩, fun y hy => ⟨y, hy, by simp [hδ]⟩⟩

lemma EucHausdorffLe.symm {K L : CompactConvex m} {δ : ℝ} (h : EucHausdorffLe K L δ) :
    EucHausdorffLe L K δ :=
  ⟨fun y hy => by obtain ⟨x, hx, hxy⟩ := h.2 y hy; exact ⟨x, hx, by rwa [eucNorm_sub_rev]⟩,
   fun x hx => by obtain ⟨y, hy, hxy⟩ := h.1 x hx; exact ⟨y, hy, by rwa [eucNorm_sub_rev]⟩⟩

lemma EucHausdorffLe.trans {K M L : CompactConvex m} {δ₁ δ₂ : ℝ}
    (h1 : EucHausdorffLe K M δ₁) (h2 : EucHausdorffLe M L δ₂) :
    EucHausdorffLe K L (δ₁ + δ₂) := by
  constructor
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := h1.1 x hx
    obtain ⟨y, hy, hzy⟩ := h2.1 z hz
    exact ⟨y, hy, le_trans (eucNorm_sub_le_trans x z y) (add_le_add hxz hzy)⟩
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := h2.2 y hy
    obtain ⟨x, hx, hxz⟩ := h1.2 z hz
    exact ⟨x, hx, le_trans (eucNorm_sub_le_trans x z y) (add_le_add hxz hzy)⟩

lemma EucHausdorffLe.mono {K L : CompactConvex m} {δ₁ δ₂ : ℝ}
    (h : EucHausdorffLe K L δ₁) (hle : δ₁ ≤ δ₂) : EucHausdorffLe K L δ₂ :=
  ⟨fun x hx => by obtain ⟨y, hy, hxy⟩ := h.1 x hx; exact ⟨y, hy, le_trans hxy hle⟩,
   fun y hy => by obtain ⟨x, hx, hxy⟩ := h.2 y hy; exact ⟨x, hx, le_trans hxy hle⟩⟩

lemma EucHausdorffLe.eq_of_zero {K L : CompactConvex m} (h : EucHausdorffLe K L 0) :
    K = L := by
  cases K; cases L
  simp only [CompactConvex.mk.injEq]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := h.1 x hx
    have h0 : eucNorm (x - y) = 0 := le_antisymm hxy (eucNorm_nonneg _)
    have heq : x = y := sub_eq_zero.mp (eucNorm_eq_zero.mp h0)
    rwa [heq]
  · intro hy
    obtain ⟨x', hx', hxy⟩ := h.2 x hy
    have h0 : eucNorm (x' - x) = 0 := le_antisymm hxy (eucNorm_nonneg _)
    have heq : x' = x := sub_eq_zero.mp (eucNorm_eq_zero.mp h0)
    rwa [← heq]

lemma supp_diff_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ) (u : Fin m → ℝ) :
    |supp K u - supp L u| ≤ δ * eucNorm u := by
  rw [abs_le]
  constructor
  · obtain ⟨y, hyL, hy⟩ := exists_mem_supp L u
    obtain ⟨x, hxK, hxy⟩ := hH.2 y hyL
    have hx := dot_le_supp K u hxK
    have hdot : dot (y - x) u ≤ δ * eucNorm u := by
      calc dot (y - x) u ≤ eucNorm (y - x) * eucNorm u := dot_le_eucNorm_mul _ _
        _ = eucNorm (x - y) * eucNorm u := by rw [eucNorm_sub_rev]
        _ ≤ δ * eucNorm u := mul_le_mul_of_nonneg_right hxy (eucNorm_nonneg _)
    rw [dot_sub_left] at hdot
    linarith
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K u
    obtain ⟨y, hyL, hxy⟩ := hH.1 x hxK
    have hy := dot_le_supp L u hyL
    have hdot : dot (x - y) u ≤ δ * eucNorm u := by
      calc dot (x - y) u ≤ eucNorm (x - y) * eucNorm u := dot_le_eucNorm_mul _ _
        _ ≤ δ * eucNorm u := mul_le_mul_of_nonneg_right hxy (eucNorm_nonneg _)
    rw [dot_sub_left] at hdot
    linarith

lemma supp_stdBasis (K : CompactConvex m) (i : Fin m) :
    supp K (stdBasis i) = coordMax K i := by
  unfold supp coordMax
  congr 1; ext r
  simp [dot_stdBasis_right]

lemma supp_neg_stdBasis (K : CompactConvex m) (i : Fin m) :
    supp K (-stdBasis i) = -coordMin K i := by
  apply le_antisymm
  · obtain ⟨x, hxK, hx⟩ := exists_mem_supp K (-stdBasis i)
    rw [← hx, dot_neg_right, dot_stdBasis_right]
    linarith [coordMin_le K i hxK]
  · obtain ⟨x, hxK, hx⟩ := exists_mem_coordMin K i
    have hle := dot_le_supp K (-stdBasis i) hxK
    rw [dot_neg_right, dot_stdBasis_right, hx] at hle
    exact hle

/-- Coordinate half-width `h_i(K) = w_i(K) / 2`. -/
noncomputable def halfWidth (K : CompactConvex m) (i : Fin m) : ℝ :=
  coordWidth K i / 2

lemma halfWidth_nonneg (K : CompactConvex m) (i : Fin m) : 0 ≤ halfWidth K i :=
  div_nonneg (coordWidth_nonneg K i) (by norm_num)

lemma halfWidth_eq_supp (K : CompactConvex m) (i : Fin m) :
    halfWidth K i = (supp K (stdBasis i) + supp K (-stdBasis i)) / 2 := by
  rw [supp_stdBasis, supp_neg_stdBasis, halfWidth, coordWidth]
  ring

lemma abs_halfWidth_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (i : Fin m) : |halfWidth K i - halfWidth L i| ≤ δ := by
  rw [halfWidth_eq_supp, halfWidth_eq_supp]
  have h1 := supp_diff_le hH (stdBasis i)
  have h2 := supp_diff_le hH (-stdBasis i)
  rw [eucNorm_stdBasis, mul_one] at h1
  rw [eucNorm_neg, eucNorm_stdBasis, mul_one] at h2
  have hsub :
      (supp K (stdBasis i) + supp K (-stdBasis i)) / 2 -
      (supp L (stdBasis i) + supp L (-stdBasis i)) / 2 =
      ((supp K (stdBasis i) - supp L (stdBasis i)) +
       (supp K (-stdBasis i) - supp L (-stdBasis i))) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |(supp K (stdBasis i) - supp L (stdBasis i)) +
        (supp K (-stdBasis i) - supp L (-stdBasis i))| / 2
      ≤ (|supp K (stdBasis i) - supp L (stdBasis i)| +
         |supp K (-stdBasis i) - supp L (-stdBasis i)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (δ + δ) / 2 := div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = δ := by ring

lemma abs_sub_coordMid_le_halfWidth (K : CompactConvex m) (i : Fin m)
    {x : Fin m → ℝ} (hx : x ∈ K.carrier) :
    |x i - coordMid K i| ≤ halfWidth K i := by
  have hlo := coordMin_le K i hx
  have hhi := le_coordMax K i hx
  rw [abs_le, coordMid, halfWidth, coordWidth]
  constructor <;> linarith

lemma abs_sub_le_two_halfWidth (K : CompactConvex m) (i : Fin m)
    {x y : Fin m → ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    |x i - y i| ≤ 2 * halfWidth K i := by
  have h1 := abs_sub_coordMid_le_halfWidth K i hx
  have h2 := abs_sub_coordMid_le_halfWidth K i hy
  calc |x i - y i| = |(x i - coordMid K i) - (y i - coordMid K i)| := by ring_nf
    _ ≤ |x i - coordMid K i| + |y i - coordMid K i| := abs_sub _ _
    _ ≤ halfWidth K i + halfWidth K i := add_le_add h1 h2
    _ = 2 * halfWidth K i := by ring

/-- Deterministic permutation ordering coordinates by decreasing half-width
(breaking ties by increasing coordinate index). -/
noncomputable def sortedOrder (K : CompactConvex m) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i => -halfWidth K i)

/-- Sorted coordinate half-widths `h_{(0)}(K) ≥ h_{(1)}(K) ≥ ⋯ ≥ h_{(m-1)}(K) ≥ 0`
(0-indexed). -/
noncomputable def sortedHalfWidth (K : CompactConvex m) (r : Fin m) : ℝ :=
  halfWidth K (sortedOrder K r)

lemma sortedHalfWidth_nonneg (K : CompactConvex m) (r : Fin m) :
    0 ≤ sortedHalfWidth K r :=
  halfWidth_nonneg K (sortedOrder K r)

lemma sortedHalfWidth_antitone (K : CompactConvex m) :
    Antitone (sortedHalfWidth K) := by
  intro r₁ r₂ hr
  have hmono := Tuple.monotone_sort (fun i => -halfWidth K i) hr
  simp only [Function.comp_apply, neg_le_neg_iff] at hmono
  exact hmono

/-- 1-Lipschitzness of sorted half-widths under Euclidean Hausdorff distance. -/
lemma abs_sortedHalfWidth_sub_le {K L : CompactConvex m} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) (r : Fin m) :
    |sortedHalfWidth K r - sortedHalfWidth L r| ≤ δ := by
  have hstep : ∀ A B : CompactConvex m, EucHausdorffLe A B δ →
      sortedHalfWidth A r - sortedHalfWidth B r ≤ δ := by
    intro A B hAB
    let fA : Fin m → ℝ := fun i => -halfWidth A i
    let fB : Fin m → ℝ := fun i => -halfWidth B i
    let sfA : Fin m → ℝ := fA ∘ Tuple.sort fA
    let sfB : Fin m → ℝ := fB ∘ Tuple.sort fB
    have hsfA_mono : Monotone sfA := Tuple.monotone_sort fA
    have hsfB_mono : Monotone sfB := Tuple.monotone_sort fB
    have hcard_lt : (r : ℕ) < Fintype.card {i : Fin m // fA i ≤ sfA r} := by
      have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone sfA (sfA r) hsfA_mono r).mpr le_rfl
      have hcard_eq : Fintype.card {i : Fin m // sfA i ≤ sfA r} =
          Fintype.card {i : Fin m // fA i ≤ sfA r} :=
        Fintype.card_congr
          { toFun := fun x => ⟨Tuple.sort fA x.1, x.2⟩
            invFun := fun y => ⟨(Tuple.sort fA).symm y.1, by simpa [sfA] using y.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp }
      rwa [← hcard_eq]
    have hcard_le : Fintype.card {i : Fin m // fA i ≤ sfA r} ≤
        Fintype.card {i : Fin m // fB i ≤ sfA r + δ} := by
      classical
      refine Fintype.card_le_of_injective
        (fun x => ⟨x.1, ?_⟩) (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have hd := (abs_le.mp (abs_halfWidth_sub_le hAB x.1)).2
      have hx : -halfWidth A x.1 ≤ sfA r := x.2
      dsimp [fB]; linarith
    have hcardB_eq : Fintype.card {i : Fin m // sfB i ≤ sfA r + δ} =
        Fintype.card {i : Fin m // fB i ≤ sfA r + δ} :=
      Fintype.card_congr
        { toFun := fun x => ⟨Tuple.sort fB x.1, x.2⟩
          invFun := fun y => ⟨(Tuple.sort fB).symm y.1, by simpa [sfB] using y.2⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp }
    have hltB : (r : ℕ) < Fintype.card {i : Fin m // sfB i ≤ sfA r + δ} := by
      rw [hcardB_eq]; exact lt_of_lt_of_le hcard_lt hcard_le
    have hleB : sfB r ≤ sfA r + δ :=
      (Tuple.lt_card_le_iff_apply_le_of_monotone sfB (sfA r + δ) hsfB_mono r).mp hltB
    have hA : sfA r = -sortedHalfWidth A r := rfl
    have hB : sfB r = -sortedHalfWidth B r := rfl
    linarith
  rw [abs_le]
  exact ⟨by linarith [hstep L K hH.symm], hstep K L hH⟩

end SupportAndHausdorff

section ProjectionsSlicesAndDepth

variable {m : ℕ}

/-- Projection of a vector `x : Fin m → ℝ` onto coordinate subset `B : Finset (Fin m)`
in increasing index order. -/
def projVec (B : Finset (Fin m)) (x : Fin m → ℝ) : Fin B.card → ℝ :=
  fun j => x (B.orderEmbOfFin rfl j)

lemma continuous_projVec (B : Finset (Fin m)) : Continuous (projVec B) :=
  continuous_pi fun j => continuous_apply (B.orderEmbOfFin rfl j)

/-- `projVec B` as a linear map. -/
def projLin (B : Finset (Fin m)) : (Fin m → ℝ) →ₗ[ℝ] (Fin B.card → ℝ) where
  toFun := projVec B
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eucNormSq_projVec (B : Finset (Fin m)) (x : Fin m → ℝ) :
    eucNormSq (projVec B x) = ∑ i ∈ B, (x i) ^ 2 := by
  unfold eucNormSq projVec
  refine Finset.sum_nbij (fun j => B.orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.orderEmbOfFin_mem B rfl j
  · intro j₁ _ j₂ _ h; exact (B.orderEmbOfFin rfl).injective h
  · intro i hi
    have hrange := Finset.range_orderEmbOfFin B rfl
    have : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [hrange]; exact hi
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro _ _; rfl

lemma eucNormSq_split_proj (B : Finset (Fin m)) (x : Fin m → ℝ) :
    eucNormSq x = eucNormSq (projVec B x) + eucNormSq (projVec Bᶜ x) := by
  rw [eucNormSq_projVec, eucNormSq_projVec, eucNormSq_split B x]

lemma eucNorm_projVec_le (B : Finset (Fin m)) (x : Fin m → ℝ) :
    eucNorm (projVec B x) ≤ eucNorm x := by
  unfold eucNorm
  apply Real.sqrt_le_sqrt
  rw [eucNormSq_split_proj B x]
  linarith [eucNormSq_nonneg (projVec Bᶜ x)]

lemma eucNorm_le_add_proj (B : Finset (Fin m)) (x : Fin m → ℝ) :
    eucNorm x ≤ eucNorm (projVec B x) + eucNorm (projVec Bᶜ x) := by
  have hsq : eucNormSq x ≤ (eucNorm (projVec B x) + eucNorm (projVec Bᶜ x)) ^ 2 := by
    rw [eucNormSq_split_proj B x, add_sq, eucNorm_sq, eucNorm_sq]
    nlinarith [eucNorm_nonneg (projVec B x), eucNorm_nonneg (projVec Bᶜ x)]
  rw [← Real.sqrt_sq (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Coordinate-subset projection of a compact convex body `K`. -/
noncomputable def projCC (B : Finset (Fin m)) (K : CompactConvex m) : CompactConvex B.card where
  carrier := projVec B '' K.carrier
  nonempty := K.nonempty.image (projVec B)
  isCompact := K.isCompact.image (continuous_projVec B)
  convex := K.convex.linear_image (projLin B)

lemma projCC_eucHausdorffLe (B : Finset (Fin m)) {K L : CompactConvex m} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) :
    EucHausdorffLe (projCC B K) (projCC B L) δ := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hH.1 x hx
    exact ⟨projVec B y, ⟨y, hy, rfl⟩, le_trans (eucNorm_projVec_le B (x - y)) hxy⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hH.2 y hy
    exact ⟨projVec B x, ⟨x, hx, rfl⟩, le_trans (eucNorm_projVec_le B (x - y)) hxy⟩

/-- Lift a vector `y : Fin B.card → ℝ` onto coordinates `B` and `z : Fin m → ℝ` onto `Bᶜ`. -/
noncomputable def liftVec (B : Finset (Fin m)) (y : Fin B.card → ℝ) (z : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i =>
    if hi : i ∈ B then
      y ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    else
      z i

lemma projVec_liftVec (B : Finset (Fin m)) (y : Fin B.card → ℝ) (z : Fin m → ℝ) :
    projVec B (liftVec B y z) = y := by
  funext j
  unfold projVec liftVec
  have hmem : B.orderEmbOfFin rfl j ∈ B := Finset.orderEmbOfFin_mem B rfl j
  rw [dif_pos hmem]
  have heq : (B.orderIsoOfFin rfl).symm ⟨B.orderEmbOfFin rfl j, hmem⟩ = j := by
    apply (B.orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    rfl
  rw [heq]

lemma liftVec_apply_not_mem (B : Finset (Fin m)) (y : Fin B.card → ℝ) (z : Fin m → ℝ)
    {i : Fin m} (hi : i ∉ B) : liftVec B y z i = z i := by
  unfold liftVec
  rw [dif_neg hi]

lemma liftVec_projVec_self (B : Finset (Fin m)) (x : Fin m → ℝ) :
    liftVec B (projVec B x) x = x := by
  funext i
  unfold liftVec projVec
  split_ifs with hi
  · have : B.orderEmbOfFin rfl ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
      change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val = i
      simp
    rw [this]
  · rfl

lemma continuous_liftVec_left (B : Finset (Fin m)) (z : Fin m → ℝ) :
    Continuous (fun y : Fin B.card → ℝ => liftVec B y z) := by
  apply continuous_pi
  intro i
  unfold liftVec
  split_ifs with hi
  · exact continuous_apply _
  · exact continuous_const

/-- Lift `K_E : CompactConvex B.card` into `ℝ^m` at fixed complementary coordinates `z`. -/
noncomputable def liftCC (B : Finset (Fin m)) (K_E : CompactConvex B.card) (z : Fin m → ℝ) :
    CompactConvex m where
  carrier := (fun y => liftVec B y z) '' K_E.carrier
  nonempty := K_E.nonempty.image _
  isCompact := K_E.isCompact.image (continuous_liftVec_left B z)
  convex := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, K_E.convex hy₁ hy₂ ha hb hab, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec]
    split_ifs with hi
    · rfl
    · symm
      calc a * z i + b * z i = (a + b) * z i := by ring
        _ = z i := by rw [hab, one_mul]

/-- Embed `u : Fin B.card → ℝ` into `Fin m → ℝ` padded by zeros outside `B`. -/
noncomputable def zeroPadVec (B : Finset (Fin m)) (u : Fin B.card → ℝ) : Fin m → ℝ :=
  liftVec B u 0

lemma dot_liftVec_zeroPad (B : Finset (Fin m)) (x : Fin m → ℝ) (u : Fin B.card → ℝ) :
    dot x (zeroPadVec B u) = dot (projVec B x) u := by
  unfold dot zeroPadVec projVec
  rw [← Finset.union_compl B, Finset.sum_union disjoint_compl_right]
  have hcompl : ∑ i ∈ Bᶜ, x i * liftVec B u 0 i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [liftVec_apply_not_mem B u 0 (Finset.mem_compl.mp hi)]; simp
  rw [hcompl, add_zero]
  symm
  refine Finset.sum_nbij (fun j => B.orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.orderEmbOfFin_mem B rfl j
  · intro j₁ _ j₂ _ h; exact (B.orderEmbOfFin rfl).injective h
  · intro i hi
    have hrange := Finset.range_orderEmbOfFin B rfl
    have : i ∈ Set.range (B.orderEmbOfFin rfl) := by rw [hrange]; exact hi
    obtain ⟨j, rfl⟩ := this
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro j _
    congr 1
    exact (congrFun (projVec_liftVec B u 0) j).symm

lemma supp_projCC (B : Finset (Fin m)) (K : CompactConvex m) (u : Fin B.card → ℝ) :
    supp (projCC B K) u = supp K (zeroPadVec B u) := by
  unfold supp projCC
  congr 1; ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, dot_liftVec_zeroPad B x u⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨projVec B x, ⟨x, hx, rfl⟩, (dot_liftVec_zeroPad B x u).symm⟩

/-- Translation `K + a` of a compact convex body. -/
noncomputable def translateCC (K : CompactConvex m) (a : Fin m → ℝ) : CompactConvex m where
  carrier := (fun x => x + a) '' K.carrier
  nonempty := K.nonempty.image _
  isCompact := K.isCompact.image (continuous_id.add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, K.convex hx hy hs ht hst, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc s * x i + t * y i + a i = s * x i + t * y i + (s + t) * a i := by rw [hst, one_mul]
      _ = s * (x i + a i) + t * (y i + a i) := by ring

lemma supp_translateCC (K : CompactConvex m) (a u : Fin m → ℝ) :
    supp (translateCC K a) u = supp K u + dot a u := by
  apply le_antisymm
  · obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := exists_mem_supp (translateCC K a) u
    rw [← hmax, dot_add_left]
    exact add_le_add_right (dot_le_supp K u hx) _
  · obtain ⟨x, hx, hmax⟩ := exists_mem_supp K u
    have hle := dot_le_supp (translateCC K a) u ⟨x, hx, rfl⟩
    rw [dot_add_left, hmax] at hle
    exact hle

/-- Slice `K ∩ {x | projVec B x = b}` as a `CompactConvex m`, given nonemptiness. -/
noncomputable def sliceCC (B : Finset (Fin m)) (b : Fin B.card → ℝ) (K : CompactConvex m)
    (hne : (K.carrier ∩ {x : Fin m → ℝ | projVec B x = b}).Nonempty) :
    CompactConvex m where
  carrier := K.carrier ∩ {x : Fin m → ℝ | projVec B x = b}
  nonempty := hne
  isCompact := K.isCompact.inter_right (isClosed_eq (continuous_projVec B) continuous_const)
  convex := by
    refine K.convex.inter ?_
    intro x hx y hy s t _ _ hst
    simp only [mem_setOf_eq] at hx hy ⊢
    funext j
    simp only [projVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxj : x (B.orderEmbOfFin rfl j) = b j := congrFun hx j
    have hyj : y (B.orderEmbOfFin rfl j) = b j := congrFun hy j
    rw [hxj, hyj]
    calc s * b j + t * b j = (s + t) * b j := by ring
      _ = b j := by rw [hst, one_mul]

/-- Closed Euclidean ball `{x | eucNorm (x - c) ≤ r}`. -/
def closedEucBall (c : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  {x | eucNorm (x - c) ≤ r}

/-- Nearest-point separation: if `⟨c, u⟩ ≤ h_K(u)` for all unit `u`, then `c ∈ K`. -/
theorem mem_of_forall_dot_le_supp (K : CompactConvex m) (c : Fin m → ℝ)
    (h : ∀ u : Fin m → ℝ, eucNormSq u = 1 → dot c u ≤ supp K u) :
    c ∈ K.carrier := by
  by_contra hcK
  have hcont : Continuous (fun x : Fin m → ℝ => eucNormSq (x - c)) :=
    continuous_eucNormSq.comp (continuous_id.sub continuous_const)
  obtain ⟨p, hpK, hpmin⟩ := K.isCompact.exists_isMinOn K.nonempty hcont.continuousOn
  set v : Fin m → ℝ := c - p
  have hv_ne : v ≠ 0 := by
    intro h0
    have : c = p := sub_eq_zero.mp h0
    exact hcK (this ▸ hpK)
  have hv_pos : 0 < eucNorm v := eucNorm_pos_iff.mpr hv_ne
  set u : Fin m → ℝ := (eucNorm v)⁻¹ • v
  have hu : eucNormSq u = 1 := by
    rw [eucNormSq_smul, ← eucNorm_sq v, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hv_pos.ne')]
  have hsep : ∀ x ∈ K.carrier, dot (x - p) v ≤ 0 := by
    intro x hxK
    by_contra hgt
    push_neg at hgt
    set d : Fin m → ℝ := x - p
    have hd_pos : 0 < eucNormSq d := by
      have : d ≠ 0 := by intro h0; rw [h0, dot_zero_left] at hgt; exact lt_irrefl 0 hgt
      exact lt_of_le_of_ne (eucNormSq_nonneg d) (Ne.symm (mt eucNormSq_eq_zero.mp this))
    set t : ℝ := min (1 / 2 : ℝ) (dot d v / eucNormSq d)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hgt hd_pos)
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have ht_le : t ≤ dot d v / eucNormSq d := min_le_right _ _
    have hcomb : (1 - t) • p + t • x ∈ K.carrier :=
      K.convex hpK hxK (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hmin_le : eucNormSq (p - c) ≤ eucNormSq (((1 - t) • p + t • x) - c) := hpmin hcomb
    have hdiff : ((1 - t) • p + t • x) - c = t • d - v := by
      dsimp [d, v]; module
    rw [hdiff, eucNormSq_sub (t • d) v, eucNormSq_smul, dot_smul_left] at hmin_le
    have hpc : eucNormSq (p - c) = eucNormSq v := by
      dsimp [v]; rw [← neg_sub c p, eucNormSq_neg]
    rw [hpc] at hmin_le
    have htd : t * eucNormSq d ≤ dot d v := (le_div_iff₀ hd_pos).mp ht_le
    have hsq : t ^ 2 * eucNormSq d ≤ t * dot d v := by nlinarith
    nlinarith
  have hsupp_le : supp K u ≤ dot p u := by
    obtain ⟨x, hxK, hx⟩ := exists_mem_supp K u
    rw [← hx]
    have h1 := hsep x hxK
    have h2 : dot (x - p) u ≤ 0 := by
      dsimp [u]; rw [dot_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv_pos.le) h1
    rw [dot_sub_left] at h2
    linarith
  have hcu : dot c u = dot p u + eucNorm v := by
    have : dot (c - p) u = eucNorm v := by
      dsimp [u, v]
      rw [dot_smul_right, ← eucNormSq_eq_dot, ← eucNorm_sq, sq]
      field_simp [hv_pos.ne']
    rw [dot_sub_left] at this
    linarith
  have hle := h u hu
  linarith

/-- Depth-ball characterization: if `h_K(u) - ⟨c, u⟩ ≥ r` for all unit `u`, then
`closedEucBall c r ⊆ K`. -/
theorem closedEucBall_subset_of_depth (K : CompactConvex m) (c : Fin m → ℝ) {r : ℝ}
    (h : ∀ u : Fin m → ℝ, eucNormSq u = 1 → r ≤ supp K u - dot c u) :
    closedEucBall c r ⊆ K.carrier := by
  intro z hz
  apply mem_of_forall_dot_le_supp K z
  intro u hu
  have hu_norm : eucNorm u = 1 := by rw [eucNorm, hu, Real.sqrt_one]
  have hzc : dot (z - c) u ≤ r := by
    calc dot (z - c) u ≤ eucNorm (z - c) * eucNorm u := dot_le_eucNorm_mul _ _
      _ = eucNorm (z - c) := by rw [hu_norm, mul_one]
      _ ≤ r := hz
  rw [dot_sub_left] at hzc
  linarith [h u hu]

/-- Converse: if `closedEucBall c r ⊆ K` (`0 ≤ r`), then `h_K(u) - ⟨c, u⟩ ≥ r` for all unit `u`. -/
lemma depth_of_closedEucBall_subset (K : CompactConvex m) (c : Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hball : closedEucBall c r ⊆ K.carrier) {u : Fin m → ℝ} (hu : eucNormSq u = 1) :
    r ≤ supp K u - dot c u := by
  have hu_norm : eucNorm u = 1 := by rw [eucNorm, hu, Real.sqrt_one]
  have hmem : c + r • u ∈ K.carrier := by
    apply hball
    change eucNorm ((c + r • u) - c) ≤ r
    rw [add_sub_cancel_left, eucNorm_smul, abs_of_nonneg hr, hu_norm, mul_one]
  have hle := dot_le_supp K u hmem
  rw [dot_add_left, dot_smul_left, ← eucNormSq_eq_dot, hu, mul_one] at hle
  linarith

/-- Depth stability under Hausdorff perturbation:
`closedEucBall c r ⊆ K` and `d_H(K, L) ≤ δ` implies `closedEucBall c (r - δ) ⊆ L`. -/
lemma closedEucBall_subset_of_hausdorff {K L : CompactConvex m} {c : Fin m → ℝ} {r δ : ℝ}
    (hr : 0 ≤ r) (hball : closedEucBall c r ⊆ K.carrier) (hH : EucHausdorffLe K L δ) :
    closedEucBall c (r - δ) ⊆ L.carrier := by
  apply closedEucBall_subset_of_depth L c
  intro u hu
  have hK := depth_of_closedEucBall_subset K c hr hball hu
  have hdiff := (abs_le.mp (supp_diff_le hH u)).2
  rw [eucNorm, hu, Real.sqrt_one, mul_one] at hdiff
  linarith

/-- Euclidean diameter upper bound predicate on `CompactConvex m`. -/
def EucDiamLe (K : CompactConvex m) (D : ℝ) : Prop :=
  ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (x - y) ≤ D

lemma eucDiamLe_of_box (K : CompactConvex m) (a : Fin m → ℝ) (R : Fin m → ℝ)
    (_hR : ∀ i, 0 ≤ R i) (hsub : K.carrier ⊆ {x | ∀ i, |x i - a i| ≤ R i}) :
    EucDiamLe K (2 * Real.sqrt (∑ i : Fin m, (R i) ^ 2)) := by
  intro x hx y hy
  have hsq : eucNormSq (x - y) ≤ 4 * ∑ i : Fin m, (R i) ^ 2 := by
    unfold eucNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hxi := hsub hx i
    have hyi := hsub hy i
    have hdiff : |x i - y i| ≤ 2 * R i := by
      calc |x i - y i| = |(x i - a i) - (y i - a i)| := by ring_nf
        _ ≤ |x i - a i| + |y i - a i| := abs_sub _ _
        _ ≤ R i + R i := add_le_add hxi hyi
        _ = 2 * R i := by ring
    change (x i - y i) ^ 2 ≤ 4 * (R i) ^ 2
    rw [← sq_abs (x i - y i)]
    calc |x i - y i| ^ 2 ≤ (2 * R i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = 4 * (R i) ^ 2 := by ring
  unfold eucNorm
  calc Real.sqrt (eucNormSq (x - y))
      ≤ Real.sqrt (4 * ∑ i : Fin m, (R i) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (∑ i : Fin m, (R i) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

end ProjectionsSlicesAndDepth

section BoxClass

/-- The frame-aligned box-sandwiched class `𝒦_box(Λ)` (Theorem 11.1 / Theorem 4):
`a + ∏ [-r_i, r_i] ⊆ K ⊆ a + ∏ [-R_i, R_i]` with `0 ≤ r_i ≤ R_i ≤ Λ r_i`
(allowing degenerate coordinates `r_i = R_i = 0`). -/
def InBoxClass (m : ℕ) (Λ : ℝ) (K : CompactConvex m) : Prop :=
  ∃ (a r R : Fin m → ℝ),
    (∀ i, 0 ≤ r i ∧ r i ≤ R i ∧ R i ≤ Λ * r i) ∧
    ({x : Fin m → ℝ | ∀ i, |x i - a i| ≤ r i} ⊆ K.carrier) ∧
    (K.carrier ⊆ {x : Fin m → ℝ | ∀ i, |x i - a i| ≤ R i})

lemma inBoxClass_halfWidth_bounds {m : ℕ} {Λ : ℝ} {K : CompactConvex m}
    {a r R : Fin m → ℝ}
    (hrR : ∀ i, 0 ≤ r i ∧ r i ≤ R i ∧ R i ≤ Λ * r i)
    (hin : {x : Fin m → ℝ | ∀ i, |x i - a i| ≤ r i} ⊆ K.carrier)
    (hout : K.carrier ⊆ {x : Fin m → ℝ | ∀ i, |x i - a i| ≤ R i})
    (i : Fin m) :
    r i ≤ halfWidth K i ∧ halfWidth K i ≤ R i := by
  constructor
  · have hplus : a + r i • stdBasis i ∈ K.carrier := by
      apply hin; intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, stdBasis,
        Pi.single_apply]
      split_ifs with hji
      · subst hji; rw [mul_one, abs_of_nonneg (hrR j).1]
      · simp [(hrR j).1]
    have hminus : a - r i • stdBasis i ∈ K.carrier := by
      apply hin; intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left, abs_neg, stdBasis,
        Pi.single_apply]
      split_ifs with hji
      · subst hji; rw [mul_one, abs_of_nonneg (hrR j).1]
      · simp [(hrR j).1]
    have hmax := le_coordMax K i hplus
    have hmin := coordMin_le K i hminus
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis,
      Pi.single_eq_same, mul_one] at hmax hmin
    unfold halfWidth coordWidth; linarith
  · obtain ⟨x, hxK, hx⟩ := exists_mem_coordMax K i
    obtain ⟨y, hyK, hy⟩ := exists_mem_coordMin K i
    have hxi := abs_le.mp (hout hxK i)
    have hyi := abs_le.mp (hout hyK i)
    unfold halfWidth coordWidth; linarith

lemma inBoxClass_zero_halfWidth_eq {m : ℕ} {Λ : ℝ} {K : CompactConvex m}
    {a r R : Fin m → ℝ}
    (hrR : ∀ i, 0 ≤ r i ∧ r i ≤ R i ∧ R i ≤ Λ * r i)
    (hin : {x : Fin m → ℝ | ∀ i, |x i - a i| ≤ r i} ⊆ K.carrier)
    (hout : K.carrier ⊆ {x : Fin m → ℝ | ∀ i, |x i - a i| ≤ R i})
    {i : Fin m} (h0 : halfWidth K i = 0) :
    r i = 0 ∧ R i = 0 ∧ ∀ x ∈ K.carrier, x i = a i := by
  have hb := inBoxClass_halfWidth_bounds hrR hin hout i
  have hri : r i = 0 := le_antisymm (h0 ▸ hb.1) (hrR i).1
  have hRi_le : R i ≤ 0 := by
    have h := (hrR i).2.2
    rw [hri, mul_zero] at h
    exact h
  have hRi : R i = 0 := le_antisymm hRi_le (by linarith [(hrR i).1, (hrR i).2.1])
  refine ⟨hri, hRi, fun x hx => ?_⟩
  have hxi := hout hx i
  rw [hRi] at hxi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hxi)

end BoxClass

end EuclideanGeometry
end DefinableSelector
