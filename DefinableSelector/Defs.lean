import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

/-!
# DefinableSelector.Defs

Core definitions and basic compactness/convexity lemmas for the thresholded
finite-recursive Hausdorff-Lipschitz selector `s_m^(θ)` on nonempty compact
convex subsets of `Fin m → ℝ` (equipped with Mathlib's default `ℓ^∞` norm),
following `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`.
-/

open Set Finset

namespace DefinableSelector

/-- A nonempty compact convex subset of `Fin m → ℝ` (`ℓ^∞` norm). -/
structure CompactConvex (m : ℕ) where
  carrier : Set (Fin m → ℝ)
  nonempty : carrier.Nonempty
  isCompact : IsCompact carrier
  convex : Convex ℝ carrier

section Coordinates

variable {m : ℕ}

/-- Minimum value of coordinate `i` on `K`. -/
noncomputable def coordMin (K : CompactConvex m) (i : Fin m) : ℝ :=
  sInf ((fun x : Fin m → ℝ => x i) '' K.carrier)

/-- Maximum value of coordinate `i` on `K`. -/
noncomputable def coordMax (K : CompactConvex m) (i : Fin m) : ℝ :=
  sSup ((fun x : Fin m → ℝ => x i) '' K.carrier)

/-- Coordinate width `w_i(K) = b_i(K) - a_i(K)`. -/
noncomputable def coordWidth (K : CompactConvex m) (i : Fin m) : ℝ :=
  coordMax K i - coordMin K i

/-- Coordinate midpoint `c_i(K) = (a_i(K) + b_i(K)) / 2`. -/
noncomputable def coordMid (K : CompactConvex m) (i : Fin m) : ℝ :=
  (coordMin K i + coordMax K i) / 2

/-- `ℓ^∞` diameter `D(K) = max_i w_i(K)` (zero when `m = 0`). -/
noncomputable def infDiam (K : CompactConvex m) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (coordWidth K)
  else
    0

/-- Thresholded `0`-definable weight `v_i(K) = max(0, w_i(K) - θ D(K))`. -/
noncomputable def threshWeight (θ : ℝ) (K : CompactConvex m) (i : Fin m) : ℝ :=
  max 0 (coordWidth K i - θ * infDiam K)

/-- Total thresholded weight `Z(K) = ∑_i v_i(K)`. -/
noncomputable def totalWeight (θ : ℝ) (K : CompactConvex m) : ℝ :=
  ∑ i : Fin m, threshWeight θ K i

/-- Central hyperplane section `K_i = K ∩ {x : x i = c_i(K)}`. -/
def centralSection (K : CompactConvex m) (i : Fin m) : Set (Fin m → ℝ) :=
  K.carrier ∩ {x : Fin m → ℝ | x i = coordMid K i}

/-- Projected central section `P_i(K_i) ⊆ Fin n → ℝ` for `m = n + 1`. -/
def projSection {n : ℕ} (K : CompactConvex (n + 1)) (i : Fin (n + 1)) : Set (Fin n → ℝ) :=
  Fin.removeNth i '' centralSection K i

lemma coordImage_isCompact (K : CompactConvex m) (i : Fin m) :
    IsCompact ((fun x : Fin m → ℝ => x i) '' K.carrier) :=
  K.isCompact.image (continuous_apply i)

lemma exists_mem_coordMin (K : CompactConvex m) (i : Fin m) :
    ∃ x ∈ K.carrier, x i = coordMin K i := by
  obtain ⟨x, hxK, hmin⟩ :=
    K.isCompact.exists_isMinOn K.nonempty (continuous_apply i).continuousOn
  refine ⟨x, hxK, ?_⟩
  have hleast : IsLeast ((fun y : Fin m → ℝ => y i) '' K.carrier) (x i) :=
    ⟨⟨x, hxK, rfl⟩, by rintro _ ⟨y, hyK, rfl⟩; exact hmin hyK⟩
  exact hleast.csInf_eq.symm

lemma exists_mem_coordMax (K : CompactConvex m) (i : Fin m) :
    ∃ x ∈ K.carrier, x i = coordMax K i := by
  obtain ⟨x, hxK, hmax⟩ :=
    K.isCompact.exists_isMaxOn K.nonempty (continuous_apply i).continuousOn
  refine ⟨x, hxK, ?_⟩
  have hgreat : IsGreatest ((fun y : Fin m → ℝ => y i) '' K.carrier) (x i) :=
    ⟨⟨x, hxK, rfl⟩, by rintro _ ⟨y, hyK, rfl⟩; exact hmax hyK⟩
  exact hgreat.csSup_eq.symm

lemma coordMin_le (K : CompactConvex m) (i : Fin m) {x : Fin m → ℝ} (hx : x ∈ K.carrier) :
    coordMin K i ≤ x i :=
  csInf_le (coordImage_isCompact K i).bddBelow ⟨x, hx, rfl⟩

lemma le_coordMax (K : CompactConvex m) (i : Fin m) {x : Fin m → ℝ} (hx : x ∈ K.carrier) :
    x i ≤ coordMax K i :=
  le_csSup (coordImage_isCompact K i).bddAbove ⟨x, hx, rfl⟩

lemma coordMin_le_coordMax (K : CompactConvex m) (i : Fin m) :
    coordMin K i ≤ coordMax K i := by
  obtain ⟨x, hx⟩ := K.nonempty
  exact le_trans (coordMin_le K i hx) (le_coordMax K i hx)

lemma coordWidth_nonneg (K : CompactConvex m) (i : Fin m) :
    0 ≤ coordWidth K i := by
  unfold coordWidth
  linarith [coordMin_le_coordMax K i]

lemma infDiam_nonneg (K : CompactConvex m) : 0 ≤ infDiam K := by
  unfold infDiam
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (coordWidth_nonneg K i) (Finset.le_sup' (coordWidth K) hi)
  · exact le_rfl

lemma coordWidth_le_infDiam (K : CompactConvex m) (i : Fin m) :
    coordWidth K i ≤ infDiam K := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [infDiam, hne, dite_true]
  exact Finset.le_sup' (coordWidth K) (Finset.mem_univ i)

/-- Every pair of points in `K` has `ℓ^∞` distance at most `infDiam K`. -/
lemma dist_le_infDiam (K : CompactConvex m) {x y : Fin m → ℝ}
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    dist x y ≤ infDiam K := by
  rw [dist_pi_le_iff (infDiam_nonneg K)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hxa := coordMin_le K i hx
  have hxb := le_coordMax K i hx
  have hya := coordMin_le K i hy
  have hyb := le_coordMax K i hy
  have hw := coordWidth_le_infDiam K i
  unfold coordWidth at hw
  constructor <;> linarith

/-- If `infDiam K = 0`, every point of `K` equals `coordMid K`. -/
lemma eq_coordMid_of_infDiam_eq_zero (K : CompactConvex m) (hD : infDiam K = 0)
    {x : Fin m → ℝ} (hx : x ∈ K.carrier) :
    x = coordMid K := by
  funext i
  have hw0 : coordWidth K i ≤ 0 := hD ▸ coordWidth_le_infDiam K i
  have hxa := coordMin_le K i hx
  have hxb := le_coordMax K i hx
  unfold coordWidth at hw0
  unfold coordMid
  linarith

lemma threshWeight_nonneg (θ : ℝ) (K : CompactConvex m) (i : Fin m) :
    0 ≤ threshWeight θ K i :=
  le_max_left _ _

/-- Equation (3.5): `Z(K) ≥ (1 - θ) D(K)` for `m ≥ 1`. -/
lemma totalWeight_ge {n : ℕ} (θ : ℝ) (K : CompactConvex (n + 1)) :
    (1 - θ) * infDiam K ≤ totalWeight θ K := by
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hne (coordWidth K)
  have hD : infDiam K = coordWidth K i := by
    simp [infDiam, hne, hmax]
  calc
    (1 - θ) * infDiam K = coordWidth K i - θ * infDiam K := by rw [hD]; ring
    _ ≤ threshWeight θ K i := le_max_right _ _
    _ ≤ totalWeight θ K :=
      Finset.single_le_sum (fun j _ => threshWeight_nonneg θ K j) hi

/-- Equation (3.6): `Z(K) = 0 → D(K) = 0` when `θ < 1` and `m ≥ 1`. -/
lemma infDiam_eq_zero_of_totalWeight_eq_zero {n : ℕ} {θ : ℝ} (hθ1 : θ < 1)
    (K : CompactConvex (n + 1)) (hZ : totalWeight θ K = 0) :
    infDiam K = 0 := by
  have hge := totalWeight_ge θ K
  rw [hZ] at hge
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hD0 : infDiam K ≤ 0 := nonpos_of_mul_nonpos_right hge h1
  exact le_antisymm hD0 (infDiam_nonneg K)

/-- Equation (3.7): active coordinates have bounded aspect ratio `D(K) / w_i(K) < 1 / θ`. -/
lemma active_aspect_lt {θ : ℝ} (hθ : 0 < θ) (K : CompactConvex m) (i : Fin m)
    (hv : 0 < threshWeight θ K i) :
    infDiam K / coordWidth K i < 1 / θ := by
  have hsub : 0 < coordWidth K i - θ * infDiam K := by
    unfold threshWeight at hv
    exact (lt_max_iff.mp hv).resolve_left (lt_irrefl 0)
  have hlt : θ * infDiam K < coordWidth K i := by linarith
  have hw : 0 < coordWidth K i := by
    have h0 : 0 ≤ θ * infDiam K := mul_nonneg (le_of_lt hθ) (infDiam_nonneg K)
    linarith
  rw [div_lt_div_iff₀ hw hθ]
  linarith

lemma active_coordWidth_pos {θ : ℝ} (hθ : 0 < θ) (K : CompactConvex m) (i : Fin m)
    (hv : 0 < threshWeight θ K i) :
    0 < coordWidth K i := by
  have hsub : 0 < coordWidth K i - θ * infDiam K := by
    unfold threshWeight at hv
    exact (lt_max_iff.mp hv).resolve_left (lt_irrefl 0)
  have h0 : 0 ≤ θ * infDiam K := mul_nonneg (le_of_lt hθ) (infDiam_nonneg K)
  linarith

lemma centralSection_nonempty (K : CompactConvex m) (i : Fin m) :
    (centralSection K i).Nonempty := by
  obtain ⟨xa, hxa, ha⟩ := exists_mem_coordMin K i
  obtain ⟨xb, hxb, hb⟩ := exists_mem_coordMax K i
  refine ⟨(1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb, ?_, ?_⟩
  · exact K.convex hxa hxb (by norm_num) (by norm_num) (by norm_num)
  · simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, coordMid]
    ring

lemma centralSection_isCompact (K : CompactConvex m) (i : Fin m) :
    IsCompact (centralSection K i) :=
  K.isCompact.inter_right (isClosed_eq (continuous_apply i) continuous_const)

lemma centralSection_convex (K : CompactConvex m) (i : Fin m) :
    Convex ℝ (centralSection K i) := by
  refine K.convex.inter ?_
  intro x hx y hy a b _ _ hab
  simp only [mem_setOf_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
  calc
    a * coordMid K i + b * coordMid K i = (a + b) * coordMid K i := by ring
    _ = coordMid K i := by rw [hab, one_mul]

/-- Projected central sections remain nonempty, compact, and convex. -/
noncomputable def projSectionCC {n : ℕ} (K : CompactConvex (n + 1)) (i : Fin (n + 1)) :
    CompactConvex n where
  carrier := projSection K i
  nonempty := (centralSection_nonempty K i).image (Fin.removeNth i)
  isCompact :=
    (centralSection_isCompact K i).image
      (continuous_pi fun j => continuous_apply (i.succAbove j))
  convex := by
    let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := Fin.removeNth i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (centralSection_convex K i).linear_image f

/-- Coordinate deletion is `1`-Lipschitz in the `ℓ^∞` norm (Eq. 3.6). -/
lemma dist_removeNth_le {n : ℕ} (i : Fin (n + 1)) (x y : Fin (n + 1) → ℝ) :
    dist (Fin.removeNth i x) (Fin.removeNth i y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  exact dist_le_pi_dist x y (i.succAbove j)

/-- Non-dependent coordinate insertion `J_{i,c} : (Fin n → ℝ) → (Fin (n + 1) → ℝ)`. -/
def insertCoord {n : ℕ} (i : Fin (n + 1)) (c : ℝ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i c u

/-- Coordinate insertion norm identity (Eq. 3.7). -/
lemma dist_insertNth_le {n : ℕ} (i : Fin (n + 1)) (c c' : ℝ) (u v : Fin n → ℝ) :
    dist (insertCoord i c u) (insertCoord i c' v) ≤ max |c - c'| (dist u v) := by
  have hnonneg : 0 ≤ max |c - c'| (dist u v) := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [dist_pi_le_iff hnonneg]
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [insertCoord, Fin.insertNth_apply_same, Real.dist_eq]
  · intro j
    simp only [insertCoord, Fin.insertNth_apply_succAbove]
    exact le_trans (dist_le_pi_dist u v j) (le_max_right _ _)

end Coordinates

section Selector

/-- Single-exponential Lipschitz constant recurrence `C_m(θ)` (Eq. 2.3). -/
noncomputable def C_rec (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => (1 + 4 / θ) * C_rec θ (m + 1) + (2 * (1 + θ) / (1 - θ)) * (m + 2)

/-- Recursive thresholded central-section selector `s_m^(θ)` (Eq. 3.11). -/
noncomputable def selector (θ : ℝ) : ∀ {m : ℕ}, CompactConvex m → (Fin m → ℝ)
  | 0, _ => Fin.elim0
  | 1, K => fun _ => coordMid K 0
  | m + 2, K =>
    if _hZ : totalWeight θ K = 0 then
      coordMid K
    else
      ∑ i : Fin (m + 2),
        (threshWeight θ K i / totalWeight θ K) •
          insertCoord i (coordMid K i) (selector θ (projSectionCC K i))

end Selector

end DefinableSelector
