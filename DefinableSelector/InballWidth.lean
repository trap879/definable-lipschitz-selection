import DefinableSelector.EuclideanGeometry
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# DefinableSelector.InballWidth

**An inradius bound from the minimal width (Steinhagen type).** If every width of a compact convex
`K ⊆ ℝ^m` is at least `w`, then `K` contains a Euclidean ball of radius `w/(m+1)`:
`exists_ball_of_width`.

Proof (the contact-normal argument of program note Lemma 14.2):
1. A ball `B(a, r)` of largest radius in `K` exists (`exists_max_depth`, compactness of the
   set of pairs `(a, r)` with `r ≤ h_K(u) - ⟨a, u⟩` for all unit `u`).
2. The contact normals `U₀ = {u : h_K(u) - ⟨a, u⟩ = r}` have `0` in their convex hull
   (`zero_mem_hull_contact`): otherwise a unit `e` with `⟨u, e⟩ ≥ μ > 0` on `U₀` exists
   (`exists_sep_of_not_mem_hull`, via the compact hull `isCompact_convexHull_of_compact`), and the
   centre `a - εe` has a strictly larger ball.
3. Carathéodory gives `0 = ∑ λᵢ uᵢ` with at most `m+1` contact normals; the largest weight
   `λⱼ ≥ 1/(m+1)` gives `h_K(uⱼ) + h_K(-uⱼ) ≤ (m+1) r`.

The constant `m+1` is weaker than Steinhagen's `2√m`-type constant; it is what Theorem 10.4
needs (a dimension-only constant).
-/

open Set Finset

namespace DefinableSelector
namespace InballWidth

open EuclideanGeometry

variable {m : ℕ}

section Hull

/-- `⟨x, ∑ λᵢ zᵢ⟩ = ∑ λᵢ ⟨x, zᵢ⟩`. -/
lemma dot_sum_smul {ι : Type*} [Fintype ι] (x : Fin m → ℝ) (w : ι → ℝ) (z : ι → Fin m → ℝ) :
    dot x (∑ i, w i • z i) = ∑ i, w i * dot x (z i) := by
  unfold dot
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Convex combinations of `j` points of `s`. -/
def combImage (s : Set (Fin m → ℝ)) (j : ℕ) : Set (Fin m → ℝ) :=
  (fun p : (Fin j → ℝ) × (Fin j → Fin m → ℝ) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin j) ×ˢ Set.pi univ (fun _ => s))

lemma isCompact_combImage {s : Set (Fin m → ℝ)} (hs : IsCompact s) (j : ℕ) :
    IsCompact (combImage s j) := by
  refine ((isCompact_stdSimplex (Fin j)).prod (isCompact_univ_pi fun _ => hs)).image ?_
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

lemma comb_subset_convexHull (s : Set (Fin m → ℝ)) (j : ℕ) :
    combImage s j ⊆ convexHull ℝ s := by
  rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
  exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
    (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))

lemma convexHull_subset_comb (s : Set (Fin m → ℝ)) :
    convexHull ℝ s ⊆ ⋃ j ∈ Finset.range (m + 2), combImage s j := by
  intro x hx
  obtain ⟨ι, _, z, w, hzs, hai, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
    omega
  set e := Fintype.equivFin ι
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨Fintype.card ι, by omega, ⟨(w ∘ e.symm, z ∘ e.symm), ⟨⟨fun i => (hw0 _).le, ?_⟩, ?_⟩, ?_⟩⟩
  · simp only [Function.comp]
    rw [Equiv.sum_comp e.symm w]; exact hw1
  · intro i _; exact hzs ⟨_, rfl⟩
  · simp only [Function.comp]
    rw [Equiv.sum_comp e.symm (fun i => w i • z i)]; exact hsum

/-- **The convex hull of a compact set in `ℝ^m` is compact** (Carathéodory). -/
theorem isCompact_convexHull_of_compact {s : Set (Fin m → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  have : convexHull ℝ s = ⋃ j ∈ Finset.range (m + 2), combImage s j :=
    Subset.antisymm (convexHull_subset_comb s)
      (Set.iUnion₂_subset fun j _ => comb_subset_convexHull s j)
  rw [this]
  exact (Finset.range (m + 2)).isCompact_biUnion fun j _ => isCompact_combImage hs j

/-- The unit sphere `{u : |u| = 1}`. -/
def sphereE (m : ℕ) : Set (Fin m → ℝ) := {u | eucNormSq u = 1}

lemma eucNorm_of_sphere {u : Fin m → ℝ} (hu : eucNormSq u = 1) : eucNorm u = 1 := by
  rw [eucNorm, hu, Real.sqrt_one]

lemma isClosed_sphereE : IsClosed (sphereE m) :=
  isClosed_eq continuous_eucNormSq continuous_const

lemma isCompact_sphereE : IsCompact (sphereE m) := by
  refine (isCompact_univ_pi (fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
    isClosed_sphereE ?_
  intro u hu
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  have h1 := abs_apply_le_eucNorm u i
  rw [eucNorm_of_sphere hu] at h1
  exact abs_le.mp h1

/-- **Separation from a compact set.** If `0 ∉ conv U` (`U` compact), some unit `e` has
`⟨u, e⟩ ≥ μ > 0` on `U`. -/
lemma exists_sep_of_not_mem_hull (hm : 0 < m) {U : Set (Fin m → ℝ)} (hU : IsCompact U)
    (h0 : (0 : Fin m → ℝ) ∉ convexHull ℝ U) :
    ∃ e : Fin m → ℝ, eucNormSq e = 1 ∧ ∃ μ > 0, ∀ w ∈ U, μ ≤ dot w e := by
  rcases U.eq_empty_or_nonempty with hE | hne
  · refine ⟨stdBasis ⟨0, hm⟩, eucNormSq_stdBasis _, 1, one_pos, ?_⟩
    simp [hE]
  · let C : CompactConvex m :=
      ⟨convexHull ℝ U, convexHull_nonempty_iff.mpr hne, isCompact_convexHull_of_compact hU,
        convex_convexHull ℝ U⟩
    have hnot : ¬ ∀ u : Fin m → ℝ, eucNormSq u = 1 → dot 0 u ≤ supp C u :=
      fun h => h0 (mem_of_forall_dot_le_supp C 0 h)
    push_neg at hnot
    obtain ⟨u, hu, hlt⟩ := hnot
    rw [dot_zero_left] at hlt
    refine ⟨-u, by rw [eucNormSq_neg]; exact hu, -supp C u, by linarith, fun w hw => ?_⟩
    have := dot_le_supp C u (subset_convexHull ℝ U hw)
    rw [dot_neg_right]; linarith

end Hull

section Inball

/-- Pairs `(a, r)`, `a ∈ K`, `r ≥ 0`, with `B(a, r) ⊆ K` in support-function form. -/
def depthSet (K : CompactConvex m) : Set ((Fin m → ℝ) × ℝ) :=
  {p | p.1 ∈ K.carrier ∧ 0 ≤ p.2 ∧ ∀ u : Fin m → ℝ, eucNormSq u = 1 → p.2 ≤ supp K u - dot p.1 u}

lemma isCompact_depthSet (hm : 0 < m) (K : CompactConvex m) : IsCompact (depthSet K) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K.carrier, eucNorm x ≤ M := by
    obtain ⟨x₀, hx₀, hmax⟩ :=
      K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
    exact ⟨eucNorm x₀, eucNorm_nonneg x₀, fun x hx => hmax hx⟩
  have hsub : depthSet K ⊆ K.carrier ×ˢ Icc 0 (2 * M) := by
    rintro ⟨x, r⟩ ⟨hx, hr0, hr⟩
    refine ⟨hx, hr0, ?_⟩
    have h1 := hr (stdBasis ⟨0, hm⟩) (eucNormSq_stdBasis _)
    obtain ⟨y, hy, hyu⟩ := exists_mem_supp K (stdBasis ⟨0, hm⟩)
    have h2 : dot y (stdBasis ⟨0, hm⟩) ≤ M := by
      have := abs_dot_le_eucNorm_mul y (stdBasis ⟨0, hm⟩)
      rw [eucNorm_stdBasis, mul_one] at this
      linarith [le_abs_self (dot y (stdBasis ⟨0, hm⟩)), hM y hy]
    have h3 : -dot x (stdBasis ⟨0, hm⟩) ≤ M := by
      have := abs_dot_le_eucNorm_mul x (stdBasis ⟨0, hm⟩)
      rw [eucNorm_stdBasis, mul_one] at this
      linarith [neg_le_abs (dot x (stdBasis ⟨0, hm⟩)), hM x hx]
    simp only at h1 ⊢
    linarith
  refine (K.isCompact.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  have e : depthSet K = (Prod.fst ⁻¹' K.carrier) ∩ ({p : (Fin m → ℝ) × ℝ | 0 ≤ p.2} ∩
      ⋂ u ∈ sphereE m, {p : (Fin m → ℝ) × ℝ | p.2 ≤ supp K u - dot p.1 u}) := by
    ext p
    simp only [depthSet, sphereE, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter]
  rw [e]
  exact (K.isCompact.isClosed.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_biInter fun u _ => isClosed_le continuous_snd
        (continuous_const.sub ((continuous_dot_left u).comp continuous_fst))))

/-- **A largest inscribed ball exists.** -/
lemma exists_max_depth (hm : 0 < m) (K : CompactConvex m) :
    ∃ (a : Fin m → ℝ) (r : ℝ), (a, r) ∈ depthSet K ∧ ∀ p ∈ depthSet K, p.2 ≤ r := by
  have hne : (depthSet K).Nonempty := by
    obtain ⟨x, hx⟩ := K.nonempty
    exact ⟨(x, 0), hx, le_rfl, fun u _ => by simp only; linarith [dot_le_supp K u hx]⟩
  obtain ⟨p, hp, hmax⟩ :=
    (isCompact_depthSet hm K).exists_isMaxOn hne continuous_snd.continuousOn
  exact ⟨p.1, p.2, hp, fun q hq => hmax hq⟩

/-- The contact normals of `B(a, r)`. -/
def contact (K : CompactConvex m) (a : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  {u | eucNormSq u = 1 ∧ supp K u - dot a u = r}

lemma continuous_gap (K : CompactConvex m) (a : Fin m → ℝ) :
    Continuous (fun u => supp K u - dot a u) := by
  exact (continuous_supp K).sub ((continuous_dot_left a).congr fun u => dot_comm u a)

lemma isCompact_contact (K : CompactConvex m) (a : Fin m → ℝ) (r : ℝ) :
    IsCompact (contact K a r) := by
  refine isCompact_sphereE.of_isClosed_subset ?_ (fun u hu => hu.1)
  exact isClosed_sphereE.inter (isClosed_eq (continuous_gap K a) continuous_const)

/-- **The contact normals of a largest inscribed ball surround the origin.** -/
theorem zero_mem_hull_contact (hm : 0 < m) {K : CompactConvex m} {a : Fin m → ℝ} {r : ℝ}
    (hmem : (a, r) ∈ depthSet K) (hmax : ∀ p ∈ depthSet K, p.2 ≤ r) :
    (0 : Fin m → ℝ) ∈ convexHull ℝ (contact K a r) := by
  by_contra h0
  obtain ⟨e, he, μ, hμ, hsep⟩ := exists_sep_of_not_mem_hull hm (isCompact_contact K a r) h0
  have hg : ∀ u, eucNormSq u = 1 → r ≤ supp K u - dot a u := hmem.2.2
  have hdot1 : ∀ u, eucNormSq u = 1 → -1 ≤ dot e u := by
    intro u hu
    have := abs_dot_le_eucNorm_mul e u
    rw [eucNorm_of_sphere he, eucNorm_of_sphere hu, mul_one] at this
    linarith [neg_abs_le (dot e u)]
  -- a uniform gain from moving the centre to `a - ε e`
  obtain ⟨ε, hε, η, hη, hgain⟩ : ∃ ε > 0, ∃ η > 0, ∀ u, eucNormSq u = 1 →
      r + η ≤ supp K u - dot a u + ε * dot e u := by
    set S' : Set (Fin m → ℝ) := {u | eucNormSq u = 1 ∧ dot e u ≤ μ / 2} with hS'
    rcases S'.eq_empty_or_nonempty with hE | hne
    · refine ⟨1, one_pos, μ / 2, by linarith, fun u hu => ?_⟩
      have hnot : u ∉ S' := by rw [hE]; exact Set.not_mem_empty u
      have hlt : μ / 2 < dot e u := by
        by_contra hle; push_neg at hle; exact hnot ⟨hu, hle⟩
      linarith [hg u hu]
    · have hS'c : IsCompact S' := by
        refine isCompact_sphereE.of_isClosed_subset ?_ (fun u hu => hu.1)
        exact isClosed_sphereE.inter
          (isClosed_le ((continuous_dot_left e).congr fun u => dot_comm u e) continuous_const)
      obtain ⟨u₀, hu₀, hmin⟩ := hS'c.exists_isMinOn hne (continuous_gap K a).continuousOn
      have hgt : r < supp K u₀ - dot a u₀ := by
        rcases (hg u₀ hu₀.1).lt_or_eq with hlt | heq
        · exact hlt
        · exfalso
          have hc : u₀ ∈ contact K a r := ⟨hu₀.1, heq.symm⟩
          have h1 := hsep u₀ hc
          rw [dot_comm] at h1
          linarith [hu₀.2]
      set δ₀ := supp K u₀ - dot a u₀ - r with hδ₀
      have hδ0 : 0 < δ₀ := by linarith
      refine ⟨δ₀ / 2, by linarith, min (δ₀ / 2) (δ₀ / 2 * (μ / 2)), lt_min (by linarith)
        (by positivity), fun u hu => ?_⟩
      by_cases huS : u ∈ S'
      · have h1 : supp K u₀ - dot a u₀ ≤ supp K u - dot a u := hmin huS
        have h2 := hdot1 u hu
        have h3 : -(δ₀ / 2) ≤ δ₀ / 2 * dot e u := by nlinarith
        linarith [min_le_left (δ₀ / 2) (δ₀ / 2 * (μ / 2))]
      · have hlt : μ / 2 < dot e u := by
          by_contra hle; push_neg at hle; exact huS ⟨hu, hle⟩
        have h3 : δ₀ / 2 * (μ / 2) ≤ δ₀ / 2 * dot e u :=
          mul_le_mul_of_nonneg_left hlt.le (by linarith)
        linarith [min_le_right (δ₀ / 2) (δ₀ / 2 * (μ / 2)), hg u hu]
  have hr0 : 0 ≤ r := hmem.2.1
  have hdep : ∀ u : Fin m → ℝ, eucNormSq u = 1 → r + η ≤ supp K u - dot (a - ε • e) u := by
    intro u hu
    rw [dot_sub_left, dot_smul_left]
    linarith [hgain u hu]
  have hnew : (a - ε • e, r + η) ∈ depthSet K := by
    refine ⟨closedEucBall_subset_of_depth K _ hdep ?_, show 0 ≤ r + η by linarith, hdep⟩
    show eucNorm (a - ε • e - (a - ε • e)) ≤ r + η
    rw [sub_self, eucNorm_zero]; linarith
  have := hmax _ hnew
  simp only at this
  linarith

/-- **Inball from width (Steinhagen type).** If `h_K(u) + h_K(-u) ≥ w` for every unit `u`, then
`K` contains a closed Euclidean ball of radius `w/(m+1)`. -/
theorem exists_ball_of_width (hm : 0 < m) (K : CompactConvex m) {w : ℝ}
    (hw : ∀ u : Fin m → ℝ, eucNormSq u = 1 → w ≤ supp K u + supp K (-u)) :
    ∃ a : Fin m → ℝ, closedEucBall a (w / (m + 1)) ⊆ K.carrier := by
  obtain ⟨a, r, hmem, hmax⟩ := exists_max_depth hm K
  have hr0 : 0 ≤ r := hmem.2.1
  have h0 := zero_mem_hull_contact hm hmem hmax
  obtain ⟨ι, _, z, lam, hzs, hai, hl0, hl1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m :=
      (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
    omega
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hl1
    exact zero_ne_one hl1
  obtain ⟨j, hj⟩ := Finite.exists_max lam
  have hzc : ∀ i, z i ∈ contact K a r := fun i => hzs ⟨i, rfl⟩
  -- `1 ≤ card ι · λⱼ`
  have hlj : 1 ≤ (Fintype.card ι : ℝ) * lam j := by
    calc (1 : ℝ) = ∑ i, lam i := hl1.symm
      _ ≤ ∑ _i : ι, lam j := Finset.sum_le_sum fun i _ => hj i
      _ = (Fintype.card ι : ℝ) * lam j := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardR : (Fintype.card ι : ℝ) ≤ m + 1 := by exact_mod_cast hcard
  -- every `x ∈ K` has `r - ⟨x - a, zⱼ⟩ ≤ (m+1) r`
  have hlow : ∀ x ∈ K.carrier, r - dot (x - a) (z j) ≤ (m + 1) * r := by
    intro x hx
    have hterm : ∀ i, 0 ≤ lam i * (r - dot (x - a) (z i)) := by
      intro i
      have hc := (hzc i).2
      have := dot_le_supp K (z i) hx
      rw [dot_sub_left]
      exact mul_nonneg (hl0 i).le (by linarith)
    have hs2 : ∑ i, lam i * (r - dot (x - a) (z i)) = r := by
      have hd := dot_sum_smul (x - a) lam z
      rw [hsum, dot_zero_right] at hd
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, ← hd]; ring
    have hsingle : lam j * (r - dot (x - a) (z j)) ≤ r := by
      calc lam j * (r - dot (x - a) (z j)) ≤ ∑ i, lam i * (r - dot (x - a) (z i)) :=
            Finset.single_le_sum (f := fun i => lam i * (r - dot (x - a) (z i)))
              (fun i _ => hterm i) (Finset.mem_univ j)
        _ = r := hs2
    have hX : 0 ≤ r - dot (x - a) (z j) := by
      have hc := (hzc j).2
      have := dot_le_supp K (z j) hx
      rw [dot_sub_left]; linarith
    calc r - dot (x - a) (z j) ≤ (Fintype.card ι : ℝ) * lam j * (r - dot (x - a) (z j)) :=
          le_mul_of_one_le_left hX hlj
      _ = (Fintype.card ι : ℝ) * (lam j * (r - dot (x - a) (z j))) := by ring
      _ ≤ (Fintype.card ι : ℝ) * r :=
          mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg _)
      _ ≤ (m + 1) * r := mul_le_mul_of_nonneg_right hcardR hr0
  -- the width in direction `zⱼ`
  have hcj := (hzc j).2
  have hneg : supp K (-z j) ≤ (m + 1) * r - r - dot a (z j) := by
    obtain ⟨x, hx, hxs⟩ := exists_mem_supp K (-z j)
    rw [← hxs, dot_neg_right]
    have := hlow x hx
    rw [dot_sub_left] at this
    linarith
  have hwr : w ≤ (m + 1) * r := by
    have := hw (z j) (hzc j).1
    linarith
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  refine ⟨a, closedEucBall_subset_of_depth K a fun u hu => ?_⟩
  have h1 : w / (m + 1) ≤ r := by rw [div_le_iff₀ hm1]; linarith
  linarith [hmem.2.2 u hu]

end Inball

end InballWidth
end DefinableSelector
