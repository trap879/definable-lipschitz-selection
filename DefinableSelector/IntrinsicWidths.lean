import DefinableSelector.EuclideanGeometry
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# DefinableSelector.IntrinsicWidths

Intrinsic min–max half-widths `ρ_1(K) ≥ … ≥ ρ_m(K)` of a compact convex body
`K ⊂ ℝ^m` (`CompactConvex m`, Euclidean structure `dot`/`eucNorm`):

* `width K u = h_K(u) + h_K(-u)`;
* `unitSphereIn V` — the Euclidean unit sphere of a linear subspace `V`;
* `minHalfWidth K V = inf_{u ∈ S(V)} width K u / 2` (junk value `0` for `V = ⊥`, where the
  sphere is empty and `sInf ∅ = 0` in `ℝ`);
* `rho K j = sup_{dim V = j} minHalfWidth K V` (junk value `0` when `j > m`, where there
  is no `j`-dimensional subspace).

For `V ≠ ⊥` the infimum is attained; for `1 ≤ j ≤ m` the supremum over the Grassmannian is
attained (via compactness of orthonormal `j`-frames and continuity of the frame
parametrisation).  We prove monotonicity, `1`-Lipschitz dependence on `K` in the Euclidean
Hausdorff distance, translation invariance, dimension-counting upper bounds and subspace
lower bounds, and `finrank (coordSub B) = B.card`.
-/

open Set Finset Module

namespace DefinableSelector
namespace IntrinsicWidths

open EuclideanGeometry

variable {m : ℕ}

/-! ### Width -/

section Width

/-- Width of `K` in direction `u`: `w_K(u) = h_K(u) + h_K(-u)`. -/
noncomputable def width (K : CompactConvex m) (u : Fin m → ℝ) : ℝ :=
  supp K u + supp K (-u)

lemma width_nonneg (K : CompactConvex m) (u : Fin m → ℝ) : 0 ≤ width K u := by
  obtain ⟨x, hx⟩ := K.nonempty
  have h1 := dot_le_supp K u hx
  have h2 := dot_le_supp K (-u) hx
  rw [dot_neg_right] at h2
  unfold width
  linarith

lemma width_neg (K : CompactConvex m) (u : Fin m → ℝ) : width K (-u) = width K u := by
  unfold width
  rw [neg_neg, add_comm]

lemma width_smul_nonneg (K : CompactConvex m) {a : ℝ} (ha : 0 ≤ a) (u : Fin m → ℝ) :
    width K (a • u) = a * width K u := by
  unfold width
  rw [← smul_neg, supp_smul_nonneg K ha, supp_smul_nonneg K ha, mul_add]

lemma width_translate (K : CompactConvex m) (a u : Fin m → ℝ) :
    width (translateCC K a) u = width K u := by
  unfold width
  rw [supp_translateCC, supp_translateCC, dot_neg_right]
  ring

lemma abs_width_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (u : Fin m → ℝ) : |width K u - width L u| ≤ 2 * δ * eucNorm u := by
  have h1 := supp_diff_le hH u
  have h2 := supp_diff_le hH (-u)
  rw [eucNorm_neg] at h2
  unfold width
  calc |supp K u + supp K (-u) - (supp L u + supp L (-u))|
      = |(supp K u - supp L u) + (supp K (-u) - supp L (-u))| := by ring_nf
    _ ≤ |supp K u - supp L u| + |supp K (-u) - supp L (-u)| := abs_add _ _
    _ ≤ δ * eucNorm u + δ * eucNorm u := add_le_add h1 h2
    _ = 2 * δ * eucNorm u := by ring

lemma continuous_width (K : CompactConvex m) : Continuous (width K) :=
  (continuous_supp K).add ((continuous_supp K).comp continuous_neg)

/-- Every compact convex body lies in some Euclidean ball about the origin. -/
lemma exists_eucNorm_bound (K : CompactConvex m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K.carrier, eucNorm x ≤ R := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
  exact ⟨eucNorm x₀, eucNorm_nonneg x₀, fun x hx => hmax hx⟩

lemma supp_le_of_eucNorm_bound (K : CompactConvex m) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R) (u : Fin m → ℝ) : supp K u ≤ R * eucNorm u := by
  obtain ⟨x, hx, hxu⟩ := exists_mem_supp K u
  rw [← hxu]
  exact (dot_le_eucNorm_mul x u).trans
    (mul_le_mul_of_nonneg_right (hR x hx) (eucNorm_nonneg u))

/-- Width bound from a ball `K ⊆ B(0, R)`. -/
lemma width_le_of_eucNorm_bound (K : CompactConvex m) {R : ℝ}
    (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R) (u : Fin m → ℝ) :
    width K u ≤ 2 * R * eucNorm u := by
  have h1 := supp_le_of_eucNorm_bound K hR u
  have h2 := supp_le_of_eucNorm_bound K hR (-u)
  rw [eucNorm_neg] at h2
  unfold width
  linarith

/-- Width bound from a diameter bound `‖x - y‖ ≤ D` on `K`. -/
lemma width_le_of_eucDiamLe (K : CompactConvex m) {D : ℝ} (hD : EucDiamLe K D)
    (u : Fin m → ℝ) : width K u ≤ D * eucNorm u := by
  obtain ⟨x, hx, hxu⟩ := exists_mem_supp K u
  obtain ⟨y, hy, hyu⟩ := exists_mem_supp K (-u)
  have hsum : width K u = dot (x - y) u := by
    unfold width
    rw [← hxu, ← hyu, dot_neg_right, dot_sub_left]
    ring
  rw [hsum]
  exact (dot_le_eucNorm_mul _ u).trans
    (mul_le_mul_of_nonneg_right (hD x hx y hy) (eucNorm_nonneg u))

end Width

/-! ### Unit spheres of subspaces -/

section Sphere

/-- Euclidean unit sphere of a linear subspace `V ⊆ ℝ^m`. -/
def unitSphereIn (V : Submodule ℝ (Fin m → ℝ)) : Set (Fin m → ℝ) :=
  {u | u ∈ V ∧ eucNormSq u = 1}

lemma eucNorm_eq_one_of_eucNormSq {u : Fin m → ℝ} (hu : eucNormSq u = 1) : eucNorm u = 1 := by
  rw [eucNorm, hu, Real.sqrt_one]

lemma eucNorm_of_mem_unitSphereIn {V : Submodule ℝ (Fin m → ℝ)} {u : Fin m → ℝ}
    (hu : u ∈ unitSphereIn V) : eucNorm u = 1 :=
  eucNorm_eq_one_of_eucNormSq hu.2

lemma unitSphereIn_mono {V' V : Submodule ℝ (Fin m → ℝ)} (h : V' ≤ V) :
    unitSphereIn V' ⊆ unitSphereIn V :=
  fun _ hu => ⟨h hu.1, hu.2⟩

/-- The Euclidean unit sphere of `ℝ^m` is compact. -/
lemma isCompact_eucSphere : IsCompact {u : Fin m → ℝ | eucNormSq u = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq continuous_eucNormSq continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_eucNorm u i).trans (eucNorm_eq_one_of_eucNormSq hu).le

lemma isCompact_unitSphereIn (V : Submodule ℝ (Fin m → ℝ)) : IsCompact (unitSphereIn V) := by
  have hV : IsClosed (V : Set (Fin m → ℝ)) := Submodule.closed_of_finiteDimensional V
  have : unitSphereIn V = {u : Fin m → ℝ | eucNormSq u = 1} ∩ (V : Set (Fin m → ℝ)) := by
    ext u; simp [unitSphereIn, and_comm]
  rw [this]
  exact isCompact_eucSphere.inter_right hV

/-- Normalisation of a nonzero vector. -/
lemma normalize_mem_unitSphereIn {V : Submodule ℝ (Fin m → ℝ)} {v : Fin m → ℝ}
    (hv : v ∈ V) (hv0 : v ≠ 0) : (eucNorm v)⁻¹ • v ∈ unitSphereIn V := by
  have hpos : 0 < eucNorm v := eucNorm_pos_iff.mpr hv0
  refine ⟨V.smul_mem _ hv, ?_⟩
  rw [eucNormSq_smul, ← eucNorm_sq v, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]

lemma unitSphereIn_nonempty {V : Submodule ℝ (Fin m → ℝ)} (hV : V ≠ ⊥) :
    (unitSphereIn V).Nonempty := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  exact ⟨_, normalize_mem_unitSphereIn hv hv0⟩

@[simp] lemma unitSphereIn_bot : unitSphereIn (⊥ : Submodule ℝ (Fin m → ℝ)) = ∅ := by
  ext u
  simp only [unitSphereIn, Submodule.mem_bot, Set.mem_setOf_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl
  simp

end Sphere

/-! ### Minimal half-width over a subspace -/

section MinHalfWidth

/-- `minHalfWidth K V = inf_{u ∈ S(V)} w_K(u) / 2`.  For `V = ⊥` the sphere is empty and the
value is the junk value `sInf ∅ = 0`. -/
noncomputable def minHalfWidth (K : CompactConvex m) (V : Submodule ℝ (Fin m → ℝ)) : ℝ :=
  sInf ((fun u => width K u / 2) '' unitSphereIn V)

lemma bddBelow_halfWidth_image (K : CompactConvex m) (S : Set (Fin m → ℝ)) :
    BddBelow ((fun u => width K u / 2) '' S) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact div_nonneg (width_nonneg K u) zero_le_two⟩

@[simp] lemma minHalfWidth_bot (K : CompactConvex m) : minHalfWidth K ⊥ = 0 := by
  simp [minHalfWidth]

lemma minHalfWidth_nonneg (K : CompactConvex m) (V : Submodule ℝ (Fin m → ℝ)) :
    0 ≤ minHalfWidth K V :=
  Real.sInf_nonneg (by rintro _ ⟨u, _, rfl⟩; exact div_nonneg (width_nonneg K u) zero_le_two)

lemma minHalfWidth_le (K : CompactConvex m) {V : Submodule ℝ (Fin m → ℝ)} {u : Fin m → ℝ}
    (hu : u ∈ unitSphereIn V) : minHalfWidth K V ≤ width K u / 2 :=
  csInf_le (bddBelow_halfWidth_image K _) ⟨u, hu, rfl⟩

/-- For `V ≠ ⊥` the infimum defining `minHalfWidth` is attained. -/
lemma exists_minHalfWidth_eq (K : CompactConvex m) {V : Submodule ℝ (Fin m → ℝ)} (hV : V ≠ ⊥) :
    ∃ u ∈ unitSphereIn V, minHalfWidth K V = width K u / 2 := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_unitSphereIn V).exists_isMinOn (unitSphereIn_nonempty hV)
    ((continuous_width K).div_const 2).continuousOn
  refine ⟨u, hu, ?_⟩
  have hleast : IsLeast ((fun u => width K u / 2) '' unitSphereIn V) (width K u / 2) :=
    ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmin hv⟩
  exact hleast.csInf_eq

lemma le_minHalfWidth (K : CompactConvex m) {V : Submodule ℝ (Fin m → ℝ)} (hV : V ≠ ⊥) {c : ℝ}
    (h : ∀ u ∈ unitSphereIn V, c ≤ width K u / 2) : c ≤ minHalfWidth K V :=
  le_csInf ((unitSphereIn_nonempty hV).image _) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

lemma minHalfWidth_le_of_le (K : CompactConvex m) {V' V : Submodule ℝ (Fin m → ℝ)}
    (h : V' ≤ V) (hV' : V' ≠ ⊥) : minHalfWidth K V ≤ minHalfWidth K V' := by
  obtain ⟨u, hu, hEq⟩ := exists_minHalfWidth_eq K hV'
  rw [hEq]
  exact minHalfWidth_le K (unitSphereIn_mono h hu)

lemma minHalfWidth_le_add_of_hausdorff {K L : CompactConvex m} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) {V : Submodule ℝ (Fin m → ℝ)} (hV : V ≠ ⊥) :
    minHalfWidth K V ≤ minHalfWidth L V + δ := by
  obtain ⟨u, hu, hEq⟩ := exists_minHalfWidth_eq L hV
  have hw := (abs_le.mp (abs_width_sub_le hH u)).2
  rw [eucNorm_of_mem_unitSphereIn hu] at hw
  have := minHalfWidth_le K hu
  rw [hEq]
  linarith

/-- `minHalfWidth` is `1`-Lipschitz in the Euclidean Hausdorff distance (for `V ≠ ⊥`). -/
lemma abs_minHalfWidth_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    {V : Submodule ℝ (Fin m → ℝ)} (hV : V ≠ ⊥) :
    |minHalfWidth K V - minHalfWidth L V| ≤ δ := by
  have h1 := minHalfWidth_le_add_of_hausdorff hH hV
  have h2 := minHalfWidth_le_add_of_hausdorff hH.symm hV
  rw [abs_le]
  constructor <;> linarith

lemma minHalfWidth_translate (K : CompactConvex m) (a : Fin m → ℝ)
    (V : Submodule ℝ (Fin m → ℝ)) : minHalfWidth (translateCC K a) V = minHalfWidth K V := by
  simp only [minHalfWidth, width_translate]

lemma minHalfWidth_le_of_eucNorm_bound (K : CompactConvex m) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R) (V : Submodule ℝ (Fin m → ℝ)) :
    minHalfWidth K V ≤ R := by
  by_cases hV : V = ⊥
  · rw [hV, minHalfWidth_bot]; exact hR0
  · obtain ⟨u, hu, hEq⟩ := exists_minHalfWidth_eq K hV
    have hw := width_le_of_eucNorm_bound K hR u
    rw [eucNorm_of_mem_unitSphereIn hu] at hw
    rw [hEq]
    linarith

end MinHalfWidth

/-! ### Subspaces of prescribed dimension and orthonormal frames -/

section Frames

/-- Any subspace `W` with `j ≤ finrank W` contains a `j`-dimensional subspace. -/
lemma exists_le_finrank_eq (W : Submodule ℝ (Fin m → ℝ)) {j : ℕ} (hj : j ≤ finrank ℝ W) :
    ∃ V : Submodule ℝ (Fin m → ℝ), V ≤ W ∧ finrank ℝ V = j := by
  let b := Module.finBasis ℝ W
  let g : Fin j → Fin m → ℝ := fun a => (b (Fin.castLE hj a) : Fin m → ℝ)
  have hli : LinearIndependent ℝ g := by
    have h1 := (b.linearIndependent.comp _ (Fin.castLE_injective hj)).map' W.subtype
      (Submodule.ker_subtype W)
    exact h1
  refine ⟨Submodule.span ℝ (Set.range g), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact (b (Fin.castLE hj a)).2
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma finrank_ambient : finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ

lemma exists_finrank_eq {j : ℕ} (hj : j ≤ m) :
    ∃ V : Submodule ℝ (Fin m → ℝ), finrank ℝ V = j := by
  obtain ⟨V, -, hV⟩ := exists_le_finrank_eq (j := j) (⊤ : Submodule ℝ (Fin m → ℝ))
    (by rw [finrank_top, finrank_ambient]; exact hj)
  exact ⟨V, hV⟩

lemma ne_bot_of_finrank_pos {V : Submodule ℝ (Fin m → ℝ)} (h : 0 < finrank ℝ V) : V ≠ ⊥ := by
  rintro rfl
  rw [finrank_bot] at h
  exact lt_irrefl 0 h

/-- Orthonormal `j`-frames in `ℝ^m` (with respect to `dot`). -/
def frameSet (m j : ℕ) : Set (Fin j → Fin m → ℝ) :=
  {f | ∀ a b, dot (f a) (f b) = if a = b then 1 else 0}

lemma continuous_dot_frame {j : ℕ} (a b : Fin j) :
    Continuous fun f : Fin j → Fin m → ℝ => dot (f a) (f b) := by
  unfold dot
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (continuous_apply a)).mul
      ((continuous_apply i).comp (continuous_apply b))

lemma isCompact_frameSet (m j : ℕ) : IsCompact (frameSet m j) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : frameSet m j = ⋂ a, ⋂ b, {f : Fin j → Fin m → ℝ |
        dot (f a) (f b) = if a = b then 1 else 0} := by
      ext f; simp [frameSet]
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_dot_frame a b) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin j → Fin m → ℝ)) (r := 1)).subset ?_
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have hfa : eucNormSq (f a) = 1 := by
      rw [eucNormSq_eq_dot, hf a a, if_pos rfl]
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_eucNorm (f a) i).trans (eucNorm_eq_one_of_eucNormSq hfa).le

lemma dot_sum_smul_left {j : ℕ} (c : Fin j → ℝ) (f : Fin j → Fin m → ℝ) (v : Fin m → ℝ) :
    dot (∑ a, c a • f a) v = ∑ a, c a * dot (f a) v := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

lemma dot_frame_comb {j : ℕ} {f : Fin j → Fin m → ℝ} (hf : f ∈ frameSet m j)
    (c : Fin j → ℝ) (b : Fin j) : dot (∑ a, c a • f a) (f b) = c b := by
  rw [dot_sum_smul_left]
  simp only [hf _ b, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma eucNormSq_frame_comb {j : ℕ} {f : Fin j → Fin m → ℝ} (hf : f ∈ frameSet m j)
    (c : Fin j → ℝ) : eucNormSq (∑ a, c a • f a) = eucNormSq c := by
  rw [eucNormSq_eq_dot]
  conv_lhs => rw [dot_comm, dot_sum_smul_left]
  simp only [dot_comm _ (∑ a, c a • f a), dot_frame_comb hf, eucNormSq, sq]

lemma linearIndependent_of_mem_frameSet {j : ℕ} {f : Fin j → Fin m → ℝ}
    (hf : f ∈ frameSet m j) : LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have := dot_frame_comb hf c b
  rw [hc, dot_zero_left] at this
  exact this.symm

lemma finrank_span_frame {j : ℕ} {f : Fin j → Fin m → ℝ} (hf : f ∈ frameSet m j) :
    finrank ℝ (Submodule.span ℝ (Set.range f)) = j := by
  rw [finrank_span_eq_card (linearIndependent_of_mem_frameSet hf), Fintype.card_fin]

/-- Unit sphere of the span of an orthonormal frame, parametrised by the unit sphere of
coefficients. -/
lemma unitSphereIn_span_frame {j : ℕ} {f : Fin j → Fin m → ℝ} (hf : f ∈ frameSet m j) :
    unitSphereIn (Submodule.span ℝ (Set.range f)) =
      (fun c : Fin j → ℝ => ∑ a, c a • f a) '' {c | eucNormSq c = 1} := by
  ext u
  constructor
  · rintro ⟨hu, hu1⟩
    obtain ⟨c, rfl⟩ := (_root_.mem_span_range_iff_exists_fun ℝ).mp hu
    exact ⟨c, by rwa [Set.mem_setOf_eq, ← eucNormSq_frame_comb hf], rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a, rfl⟩), ?_⟩
    rw [eucNormSq_frame_comb hf]
    exact hc

/-- The coordinate identification `EuclideanSpace ℝ (Fin m) ≃ₗ (Fin m → ℝ)`. -/
noncomputable abbrev eucEquiv (m : ℕ) : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin m → ℝ)

lemma dot_eucEquiv (x y : EuclideanSpace ℝ (Fin m)) :
    dot (eucEquiv m x) (eucEquiv m y) = inner x y := by
  simp [dot, PiLp.inner_apply, mul_comm]

/-- Every subspace `V` with `j ≤ finrank V` contains an orthonormal `j`-frame. -/
lemma exists_frame_le {j : ℕ} (V : Submodule ℝ (Fin m → ℝ)) (hj : j ≤ finrank ℝ V) :
    ∃ f ∈ frameSet m j, ∀ a, f a ∈ V := by
  obtain ⟨V₀, hV₀, hdim⟩ := exists_le_finrank_eq V hj
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := V₀.map (eucEquiv m).symm.toLinearMap
  have hW : finrank ℝ W = j := by
    rw [← hdim]
    exact LinearEquiv.finrank_map_eq (eucEquiv m).symm V₀
  let b := stdOrthonormalBasis ℝ W
  let f : Fin j → Fin m → ℝ := fun a => eucEquiv m (b (Fin.cast hW.symm a) : _)
  refine ⟨f, ?_, ?_⟩
  · intro a a'
    have ho := orthonormal_iff_ite.mp b.orthonormal (Fin.cast hW.symm a) (Fin.cast hW.symm a')
    simp only [f, dot_eucEquiv]
    rw [← Submodule.coe_inner, ho]
    simp only [Fin.ext_iff, Fin.coe_cast]
  · intro a
    have hmem : ((b (Fin.cast hW.symm a) : W) : EuclideanSpace ℝ (Fin m)) ∈ W :=
      (b (Fin.cast hW.symm a)).2
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hmem
    apply hV₀
    simp only [f, ← hxy]
    simpa using hy

end Frames

/-! ### Intrinsic min–max half-widths `ρ_j` -/

section Rho

/-- `ρ_j(K) = sup_{dim V = j} inf_{u ∈ S(V)} w_K(u) / 2`.  Junk value `0` for `j > m`
(empty Grassmannian, `sSup ∅ = 0`); `rho K 0 = 0` since `minHalfWidth K ⊥ = 0`. -/
noncomputable def rho (K : CompactConvex m) (j : ℕ) : ℝ :=
  sSup ((fun V => minHalfWidth K V) '' {V : Submodule ℝ (Fin m → ℝ) | finrank ℝ V = j})

lemma bddAbove_rho_image (K : CompactConvex m) (j : ℕ) :
    BddAbove ((fun V => minHalfWidth K V) ''
      {V : Submodule ℝ (Fin m → ℝ) | finrank ℝ V = j}) := by
  obtain ⟨R, hR0, hR⟩ := exists_eucNorm_bound K
  exact ⟨R, by rintro _ ⟨V, _, rfl⟩; exact minHalfWidth_le_of_eucNorm_bound K hR0 hR V⟩

lemma rho_image_nonempty {j : ℕ} (hj : j ≤ m) (K : CompactConvex m) :
    ((fun V => minHalfWidth K V) ''
      {V : Submodule ℝ (Fin m → ℝ) | finrank ℝ V = j}).Nonempty := by
  obtain ⟨V, hV⟩ := exists_finrank_eq (m := m) hj
  exact ⟨_, V, hV, rfl⟩

lemma le_rho (K : CompactConvex m) {j : ℕ} {V : Submodule ℝ (Fin m → ℝ)}
    (hV : finrank ℝ V = j) : minHalfWidth K V ≤ rho K j :=
  le_csSup (bddAbove_rho_image K j) ⟨V, hV, rfl⟩

lemma rho_nonneg (K : CompactConvex m) {j : ℕ} (hj : j ≤ m) : 0 ≤ rho K j := by
  obtain ⟨V, hV⟩ := exists_finrank_eq (m := m) hj
  exact (minHalfWidth_nonneg K V).trans (le_rho K hV)

lemma rho_le {K : CompactConvex m} {j : ℕ} (hj : j ≤ m) {c : ℝ}
    (h : ∀ V : Submodule ℝ (Fin m → ℝ), finrank ℝ V = j → minHalfWidth K V ≤ c) :
    rho K j ≤ c :=
  csSup_le (rho_image_nonempty hj K) (by rintro _ ⟨V, hV, rfl⟩; exact h V hV)

/-- Frame parametrisation of `minHalfWidth`: infimum over unit coefficient vectors. -/
noncomputable def frameMinHalfWidth (K : CompactConvex m) {j : ℕ} (f : Fin j → Fin m → ℝ) : ℝ :=
  sInf ((fun c : Fin j → ℝ => width K (∑ a, c a • f a) / 2) '' {c | eucNormSq c = 1})

lemma continuous_frameMinHalfWidth (K : CompactConvex m) (j : ℕ) :
    Continuous fun f : Fin j → Fin m → ℝ => frameMinHalfWidth K f := by
  unfold frameMinHalfWidth
  refine IsCompact.continuous_sInf (f := fun (f : Fin j → Fin m → ℝ) (c : Fin j → ℝ) =>
    width K (∑ a, c a • f a) / 2) isCompact_eucSphere ?_
  show Continuous fun p : (Fin j → Fin m → ℝ) × (Fin j → ℝ) =>
    width K (∑ a, p.2 a • p.1 a) / 2
  exact ((continuous_width K).comp (continuous_finset_sum _ fun a _ =>
    ((continuous_apply a).comp continuous_snd).smul
      ((continuous_apply a).comp continuous_fst))).div_const 2

lemma frameMinHalfWidth_eq (K : CompactConvex m) {j : ℕ} {f : Fin j → Fin m → ℝ}
    (hf : f ∈ frameSet m j) :
    frameMinHalfWidth K f = minHalfWidth K (Submodule.span ℝ (Set.range f)) := by
  unfold frameMinHalfWidth minHalfWidth
  rw [unitSphereIn_span_frame hf, Set.image_image]

/-- For `1 ≤ j ≤ m` the supremum defining `ρ_j(K)` is attained. -/
theorem exists_rho_eq (K : CompactConvex m) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∃ V : Submodule ℝ (Fin m → ℝ), finrank ℝ V = j ∧ rho K j = minHalfWidth K V := by
  obtain ⟨f₀, hf₀, -⟩ := exists_frame_le (j := j) (⊤ : Submodule ℝ (Fin m → ℝ))
    (by rw [finrank_top, finrank_ambient]; exact hjm)
  obtain ⟨f, hf, hmax⟩ := (isCompact_frameSet m j).exists_isMaxOn ⟨f₀, hf₀⟩
    (continuous_frameMinHalfWidth K j).continuousOn
  refine ⟨Submodule.span ℝ (Set.range f), finrank_span_frame hf, le_antisymm ?_ ?_⟩
  · rw [← frameMinHalfWidth_eq K hf]
    refine rho_le hjm fun V hV => ?_
    obtain ⟨g, hg, hgV⟩ := exists_frame_le (j := j) V hV.ge
    have hle : Submodule.span ℝ (Set.range g) ≤ V := by
      rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact hgV a
    have hne : Submodule.span ℝ (Set.range g) ≠ ⊥ :=
      ne_bot_of_finrank_pos (by rw [finrank_span_frame hg]; omega)
    calc minHalfWidth K V ≤ minHalfWidth K (Submodule.span ℝ (Set.range g)) :=
          minHalfWidth_le_of_le K hle hne
      _ = frameMinHalfWidth K g := (frameMinHalfWidth_eq K hg).symm
      _ ≤ frameMinHalfWidth K f := hmax hg
  · exact le_rho K (finrank_span_frame hf)

/-- `ρ_j` is antitone in `j` on `1 ≤ j ≤ m`. -/
theorem rho_antitone (K : CompactConvex m) {j j' : ℕ} (hj : 1 ≤ j) (hjj' : j ≤ j')
    (hj'm : j' ≤ m) : rho K j' ≤ rho K j := by
  refine rho_le hj'm fun V' hV' => ?_
  obtain ⟨V, hVV', hV⟩ := exists_le_finrank_eq V' (j := j) (by rw [hV']; exact hjj')
  exact (minHalfWidth_le_of_le K hVV' (ne_bot_of_finrank_pos (by omega))).trans (le_rho K hV)

lemma rho_le_add_of_hausdorff {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : rho K j ≤ rho L j + δ :=
  rho_le hjm fun V hV =>
    (minHalfWidth_le_add_of_hausdorff hH (ne_bot_of_finrank_pos (by omega))).trans
      (add_le_add_right (le_rho L hV) δ)

/-- `ρ_j` is `1`-Lipschitz in the Euclidean Hausdorff distance. -/
theorem abs_rho_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) : |rho K j - rho L j| ≤ δ := by
  have h1 := rho_le_add_of_hausdorff hH hj hjm
  have h2 := rho_le_add_of_hausdorff hH.symm hj hjm
  rw [abs_le]
  constructor <;> linarith

/-- `ρ_j` is translation invariant. -/
theorem rho_translate (K : CompactConvex m) (a : Fin m → ℝ) (j : ℕ) :
    rho (translateCC K a) j = rho K j := by
  simp only [rho, minHalfWidth_translate]

/-- Dimension counting upper bound: if `U` is narrow (`w_K ≤ 2σ` on unit vectors of `U`) and
`finrank U + j ≥ m + 1`, every `j`-dimensional subspace meets `U` and so `ρ_j(K) ≤ σ`. -/
theorem rho_le_of_subspace (K : CompactConvex m) {j : ℕ} (hjm : j ≤ m)
    (U : Submodule ℝ (Fin m → ℝ)) (hU : m + 1 ≤ finrank ℝ U + j) {σ : ℝ}
    (hσ : ∀ u ∈ U, width K u ≤ 2 * σ * eucNorm u) : rho K j ≤ σ := by
  refine rho_le hjm fun V hV => ?_
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V U
  have hsup : finrank ℝ ↥(V ⊔ U) ≤ m := by
    have := Submodule.finrank_le (V ⊔ U)
    rwa [finrank_ambient] at this
  have hne : V ⊓ U ≠ ⊥ := ne_bot_of_finrank_pos (by omega)
  obtain ⟨u, hu⟩ := unitSphereIn_nonempty hne
  have hw := hσ u (Submodule.mem_inf.mp hu.1).2
  rw [eucNorm_of_mem_unitSphereIn hu] at hw
  have := minHalfWidth_le K (unitSphereIn_mono (inf_le_left : V ⊓ U ≤ V) hu)
  linarith

/-- Subspace lower bound: a `j`-dimensional `V` with `w_K ≥ 2ρ` on its unit vectors gives
`ρ ≤ ρ_j(K)`. -/
theorem rho_ge_of_subspace (K : CompactConvex m) {j : ℕ} (hj : 1 ≤ j)
    {V : Submodule ℝ (Fin m → ℝ)} (hV : finrank ℝ V = j) {ρ : ℝ}
    (h : ∀ u ∈ V, 2 * ρ * eucNorm u ≤ width K u) : ρ ≤ rho K j := by
  have hne : V ≠ ⊥ := ne_bot_of_finrank_pos (by omega)
  refine le_trans ?_ (le_rho K hV)
  refine le_minHalfWidth K hne fun u hu => ?_
  have := h u hu.1
  rw [eucNorm_of_mem_unitSphereIn hu] at this
  linarith

end Rho

/-! ### Coordinate subspaces -/

section Coord

/-- Coordinate subspace `{x | ∀ i ∉ B, x i = 0}`. -/
def coordSub (B : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | ∀ i ∉ B, x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma mem_coordSub {B : Finset (Fin m)} {x : Fin m → ℝ} :
    x ∈ coordSub B ↔ ∀ i ∉ B, x i = 0 := Iff.rfl

/-- `coordSub B ≃ₗ (B → ℝ)` by restriction of coordinates. -/
noncomputable def coordSubEquiv (B : Finset (Fin m)) : coordSub B ≃ₗ[ℝ] (B → ℝ) where
  toFun x := fun i => (x : Fin m → ℝ) i
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun y := ⟨fun i => if h : i ∈ B then y ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ B
    · simp [hi]
    · simp [hi, x.2 i hi]
  right_inv y := by
    ext i
    simp [i.2]

theorem finrank_coordSub (B : Finset (Fin m)) : finrank ℝ (coordSub B) = B.card := by
  rw [(coordSubEquiv B).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Coord

end IntrinsicWidths
end DefinableSelector
