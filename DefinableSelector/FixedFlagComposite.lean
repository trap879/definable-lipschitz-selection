import DefinableSelector.RationalDesigns
import DefinableSelector.PolynomialCore

/-!
# DefinableSelector.FixedFlagComposite

Concrete multi-level coordinate-block recursive composite selector (`sliceBlocks` and
`fixedFlagSelector`), formalizing:
* **Lemma 6.1** (`euc_fiber_stability_same_base`, `euc_fiber_stability_move_base`):
  Euclidean coordinate-block fiber stability on `CompactConvex m`;
* **Theorem 9.4** (`sliceBlocks_step_mem`, `sliceBlocks_step_small`):
  single-level shallow-base membership, inherited fiber parameters with the corrected factor
  `μ = fDepth k Λ / (3 * Λ)` (accounting for center drift `‖b - a_in‖ ≤ 2 R`), and small/large
  Hausdorff propagation;
* **Theorem 9.5** (`fixedFlagSelector_mem`, `fixedFlagSelector_prefix_prop`,
  `fixedFlagSelector_lipschitz`): multi-level membership (including degenerate zero-width
  trailing blocks), prefix propagation (`d_H(K'_u, L'_u) ≤ e δ`, `‖b_u(K) - b_u(L)‖ ≤ e √(m + 1) δ`),
  and full leaf Lipschitz constant `≤ e √(34 m) ≤ 16 √m`.
-/

open Set Finset

namespace DefinableSelector
namespace FixedFlagComposite

open EuclideanGeometry GaussianSteiner RationalDesigns

section Definitions

variable {m : ℕ}

/-- Euclidean Hausdorff distance bound restricted to coordinate subset `N : Finset (Fin m)`. -/
def EucHausdorffOn (N : Finset (Fin m)) (K L : CompactConvex m) (δ : ℝ) : Prop :=
  EucHausdorffLe (projCC N K) (projCC N L) δ

lemma eucHausdorffOn_univ_iff (K L : CompactConvex m) (δ : ℝ) :
    EucHausdorffOn Finset.univ K L δ ↔ EucHausdorffLe K L δ := by
  have hnorm_univ : ∀ x : Fin m → ℝ, eucNorm (projVec Finset.univ x) = eucNorm x := by
    intro x; unfold eucNorm; rw [eucNormSq_projVec]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := h1 (projVec Finset.univ x) ⟨x, hx, rfl⟩
      exact ⟨y, hy, by rwa [← hnorm_univ (x - y)]⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := h2 (projVec Finset.univ y) ⟨y, hy, rfl⟩
      exact ⟨x, hx, by rwa [← hnorm_univ (x - y)]⟩
  · exact projCC_eucHausdorffLe Finset.univ

lemma eucHausdorffOn_subset {N₁ N₂ : Finset (Fin m)} (hsub : N₁ ⊆ N₂)
    {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffOn N₂ K L δ) :
    EucHausdorffOn N₁ K L δ := by
  have hproj_le : ∀ x : Fin m → ℝ, eucNorm (projVec N₁ x) ≤ eucNorm (projVec N₂ x) := by
    intro x; unfold eucNorm
    apply Real.sqrt_le_sqrt
    rw [eucNormSq_projVec, eucNormSq_projVec]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hH.1 (projVec N₂ x) ⟨x, hx, rfl⟩
    exact ⟨projVec N₁ y, ⟨y, hy, rfl⟩, le_trans (hproj_le (x - y)) hxy⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hH.2 (projVec N₂ y) ⟨y, hy, rfl⟩
    exact ⟨projVec N₁ x, ⟨x, hx, rfl⟩, le_trans (hproj_le (x - y)) hxy⟩

open Classical in
/-- Recursive coordinate-block slicing: applies `D B.card` on `projCC B K` and slices `K`
along `projVec B x = b`, repeating through `blocks`. -/
noncomputable def sliceBlocks {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η) :
    List (Finset (Fin m)) → CompactConvex m → CompactConvex m
  | [], K => K
  | B :: rest, K =>
    if hB : 1 ≤ B.card then
      let b := (D B.card hB).eval (projCC B K)
      if hne : (K.carrier ∩ {x : Fin m → ℝ | projVec B x = b}).Nonempty then
        sliceBlocks D rest (sliceCC B b K hne)
      else
        K
    else
      sliceBlocks D rest K

/-- Fixed-flag composite selector: slice along every block, then take `coordMid`
(which equals the unique point when the blocks partition `Finset.univ`). -/
noncomputable def fixedFlagSelector {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    (blocks : List (Finset (Fin m))) (K : CompactConvex m) : Fin m → ℝ :=
  coordMid (sliceBlocks D blocks K)

lemma sliceBlocks_carrier_subset {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η) :
    ∀ (blocks : List (Finset (Fin m))) (K : CompactConvex m),
      (sliceBlocks D blocks K).carrier ⊆ K.carrier
  | [], _ => Set.Subset.rfl
  | B :: rest, K => by
    unfold sliceBlocks
    dsimp only
    split_ifs with hB hne
    · exact Set.Subset.trans (sliceBlocks_carrier_subset D rest _) Set.inter_subset_left
    · exact Set.Subset.rfl
    · exact sliceBlocks_carrier_subset D rest K

lemma sliceBlocks_append_of_valid {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η) :
    ∀ (pref suff : List (Finset (Fin m))) (K : CompactConvex m),
      (∀ B ∈ pref, 1 ≤ B.card) →
      (∀ x ∈ (sliceBlocks D pref K).carrier, True) →
      -- General append identity holds whenever no step in `pref` hits the empty-slice fallback:
      (∀ (p₁ : List (Finset (Fin m))) (B : Finset (Fin m)) (p₂ : List (Finset (Fin m))),
        pref = p₁ ++ B :: p₂ →
        ∀ hB : 1 ≤ B.card,
          ((sliceBlocks D p₁ K).carrier ∩
            {x | projVec B x = (D B.card hB).eval (projCC B (sliceBlocks D p₁ K))}).Nonempty) →
      sliceBlocks D (pref ++ suff) K = sliceBlocks D suff (sliceBlocks D pref K)
  | [], _, _, _, _, _ => rfl
  | B :: rest, suff, K, hcard, _, hval => by
    have hB : 1 ≤ B.card := hcard B (List.mem_cons_self B rest)
    have hne : (K.carrier ∩ {x | projVec B x = (D B.card hB).eval (projCC B K)}).Nonempty :=
      hval [] B rest rfl hB
    simp only [List.cons_append, sliceBlocks, dif_pos hB, dif_pos hne]
    refine sliceBlocks_append_of_valid D rest suff (sliceCC B _ K hne)
      (fun B' hB' => hcard B' (List.mem_cons_of_mem B hB')) (fun _ _ => trivial) ?_
    intro p₁ B' p₂ hp hB'
    have h1 := hval (B :: p₁) B' p₂ (by simp [hp]) hB'
    simp only [sliceBlocks, dif_pos hB, dif_pos hne] at h1
    exact h1

/-- Inductive partition of `N : Finset (Fin m)` into disjoint nonempty coordinate blocks. -/
def BlockPartition : Finset (Fin m) → List (Finset (Fin m)) → Prop
  | N, [] => N = ∅
  | N, B :: rest => 1 ≤ B.card ∧ B ⊆ N ∧ BlockPartition (N \ B) rest

lemma blockPartition_card_sum :
    ∀ {N : Finset (Fin m)} {blocks : List (Finset (Fin m))},
      BlockPartition N blocks → (blocks.map Finset.card).sum = N.card
  | N, [], h => by rw [h]; simp
  | N, B :: rest, ⟨_, hsub, hrest⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rw [blockPartition_card_sum hrest, Finset.card_sdiff hsub]
    have hle : B.card ≤ N.card := Finset.card_le_card hsub
    omega

lemma blockPartition_mem_subset :
    ∀ {N : Finset (Fin m)} {blocks : List (Finset (Fin m))},
      BlockPartition N blocks → ∀ B ∈ blocks, B ⊆ N
  | _, [], _, _, h => nomatch h
  | N, B :: rest, ⟨_, hsub, hrest⟩, B', hB' => by
    rcases List.mem_cons.mp hB' with rfl | hmem
    · exact hsub
    · exact Finset.Subset.trans (blockPartition_mem_subset hrest B' hmem) Finset.sdiff_subset

lemma blockPartition_disjoint_head :
    ∀ {N : Finset (Fin m)} {B : Finset (Fin m)} {rest : List (Finset (Fin m))},
      BlockPartition N (B :: rest) → ∀ B' ∈ rest, Disjoint B B'
  | _, _, _, ⟨_, _, hrest⟩, B', hB' =>
    Disjoint.mono_right (blockPartition_mem_subset hrest B' hB') Finset.disjoint_sdiff

lemma blockPartition_mem_exists :
    ∀ {N : Finset (Fin m)} {blocks : List (Finset (Fin m))},
      BlockPartition N blocks → ∀ i ∈ N, ∃ B ∈ blocks, i ∈ B
  | N, [], h, i, hi => by rw [h] at hi; exact absurd hi (Finset.not_mem_empty i)
  | N, B :: rest, ⟨_, _, hrest⟩, i, hi => by
    by_cases hiB : i ∈ B
    · exact ⟨B, List.mem_cons_self B rest, hiB⟩
    · obtain ⟨B', hB', hiB'⟩ := blockPartition_mem_exists hrest i (Finset.mem_sdiff.mpr ⟨hi, hiB⟩)
      exact ⟨B', List.mem_cons_of_mem B hB', hiB'⟩

/-- Per-block geometric specification for Theorem 9.5's multi-level class. -/
structure BlockSpec (m : ℕ) where
  B : Finset (Fin m)
  r : ℝ
  R : ℝ
  Λ : ℝ
  γ : ℝ

/-- Squared tail outer radius `∑_{s ∈ rest} s.R^2`. -/
def tailOuterRadSq (rest : List (BlockSpec m)) : ℝ :=
  (rest.map fun s => s.R ^ 2).sum

/-- Tail outer radius `ρ = √(∑_{s ∈ rest} s.R^2)`. -/
noncomputable def tailOuterRad (rest : List (BlockSpec m)) : ℝ :=
  Real.sqrt (tailOuterRadSq rest)

lemma tailOuterRadSq_nonneg : ∀ (rest : List (BlockSpec m)), 0 ≤ tailOuterRadSq rest
  | [] => by simp [tailOuterRadSq]
  | s :: rest => by
    simp only [tailOuterRadSq, List.map_cons, List.sum_cons]
    exact add_nonneg (sq_nonneg s.R) (tailOuterRadSq_nonneg rest)

lemma tailOuterRad_nonneg (rest : List (BlockSpec m)) : 0 ≤ tailOuterRad rest :=
  Real.sqrt_nonneg _

/-- Inherited block specifications after slicing by a block with contraction factor `μ`. -/
noncomputable def inheritSpecs (μ : ℝ) (rest : List (BlockSpec m)) : List (BlockSpec m) :=
  rest.map fun s => ⟨s.B, μ * s.r, s.R, s.Λ / μ, μ * s.γ⟩

lemma inheritSpecs_blocks (μ : ℝ) (rest : List (BlockSpec m)) :
    (inheritSpecs μ rest).map BlockSpec.B = rest.map BlockSpec.B := by
  unfold inheritSpecs; simp [List.map_map, Function.comp_def]

lemma tailOuterRadSq_inheritSpecs (μ : ℝ) (rest : List (BlockSpec m)) :
    tailOuterRadSq (inheritSpecs μ rest) = tailOuterRadSq rest := by
  unfold tailOuterRadSq inheritSpecs; simp [List.map_map, Function.comp_def]

lemma tailOuterRad_inheritSpecs (μ : ℝ) (rest : List (BlockSpec m)) :
    tailOuterRad (inheritSpecs μ rest) = tailOuterRad rest := by
  unfold tailOuterRad; rw [tailOuterRadSq_inheritSpecs]

/-- Structurally recursive multi-level admissibility indexed by fuel `n = specs.length`. -/
def AdmissibleSpecsLen (m : ℕ) (η : ℝ) : ℕ → List (BlockSpec m) → Prop
  | 0, _ => True
  | _ + 1, [] => True
  | n + 1, s :: rest =>
    1 ≤ s.B.card ∧
    1 ≤ s.Λ ∧
    0 ≤ s.r ∧ s.r ≤ s.R ∧ s.R ≤ s.Λ * s.r ∧
    s.γ * tailOuterRad rest ≤ s.r ∧
    4 * (s.B.card : ℝ) * η * s.Λ ≤ fDepth s.B.card s.Λ ∧
    (s.B.card : ℝ) * η ≤ 1 / (m : ℝ) ∧
    8 * (m : ℝ) * (2 + steinerConst s.B.card) / fDepth s.B.card s.Λ ≤ s.γ ∧
    AdmissibleSpecsLen m η n (inheritSpecs (fDepth s.B.card s.Λ / (3 * s.Λ)) rest)

/-- Multi-level admissibility conditions (Theorem 9.5, with corrected `μ = fDepth / (3 * Λ)`). -/
abbrev AdmissibleSpecs (m : ℕ) (η : ℝ) (specs : List (BlockSpec m)) : Prop :=
  AdmissibleSpecsLen m η specs.length specs

lemma admissibleSpecs_tail {η : ℝ} {s : BlockSpec m} {rest : List (BlockSpec m)}
    (hadm : AdmissibleSpecs m η (s :: rest)) :
    AdmissibleSpecs m η (inheritSpecs (fDepth s.B.card s.Λ / (3 * s.Λ)) rest) := by
  unfold AdmissibleSpecs
  rw [inheritSpecs, List.length_map]
  exact hadm.2.2.2.2.2.2.2.2.2

lemma admissibleSpecs_cons_of_tail {η : ℝ} {s : BlockSpec m} {rest : List (BlockSpec m)}
    (h1 : 1 ≤ s.B.card) (h2 : 1 ≤ s.Λ) (h3 : 0 ≤ s.r) (h4 : s.r ≤ s.R) (h5 : s.R ≤ s.Λ * s.r)
    (h6 : s.γ * tailOuterRad rest ≤ s.r)
    (h7 : 4 * (s.B.card : ℝ) * η * s.Λ ≤ fDepth s.B.card s.Λ)
    (h8 : (s.B.card : ℝ) * η ≤ 1 / (m : ℝ))
    (h9 : 8 * (m : ℝ) * (2 + steinerConst s.B.card) / fDepth s.B.card s.Λ ≤ s.γ)
    (hrest : AdmissibleSpecs m η (inheritSpecs (fDepth s.B.card s.Λ / (3 * s.Λ)) rest)) :
    AdmissibleSpecs m η (s :: rest) := by
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  unfold AdmissibleSpecs at hrest
  rwa [inheritSpecs, List.length_map] at hrest

/-- Membership in the multi-level coordinate-block sandwich class on active coordinates `N`. -/
def InMultiLevel (N : Finset (Fin m)) (specs : List (BlockSpec m)) (K : CompactConvex m) : Prop :=
  BlockPartition N (specs.map BlockSpec.B) ∧
  ∃ a_out a_in : Fin m → ℝ,
    (∀ x ∈ K.carrier, ∀ j ∉ N, x j = a_in j) ∧
    (∀ x ∈ K.carrier, ∀ s ∈ specs, eucNorm (projVec s.B (x - a_out)) ≤ s.R) ∧
    (∀ x : Fin m → ℝ, (∀ j ∉ N, x j = a_in j) →
      (∀ s ∈ specs, eucNorm (projVec s.B (x - a_in)) ≤ s.r) → x ∈ K.carrier)

lemma tail_extent_le_of_inMultiLevel {N : Finset (Fin m)} {s : BlockSpec m}
    {rest : List (BlockSpec m)} {K : CompactConvex m}
    (hK : InMultiLevel N (s :: rest) K) :
    ∃ a_out : Fin m → ℝ, ∀ x ∈ K.carrier,
      eucNorm (projVec (N \ s.B) (x - a_out)) ≤ tailOuterRad rest := by
  rcases hK with ⟨hpart, a_out, _, _, hout, _⟩
  refine ⟨a_out, fun x hx => ?_⟩
  unfold eucNorm tailOuterRad
  apply Real.sqrt_le_sqrt
  have hrest_part : BlockPartition (N \ s.B) (rest.map BlockSpec.B) := hpart.2.2
  have hsum_eq : ∀ (M : Finset (Fin m)) (rs : List (BlockSpec m)),
      BlockPartition M (rs.map BlockSpec.B) →
      (∀ t ∈ rs, eucNorm (projVec t.B (x - a_out)) ≤ t.R) →
      eucNormSq (projVec M (x - a_out)) ≤ tailOuterRadSq rs := by
    intro M rs
    induction rs generalizing M with
    | nil =>
      intro hp _
      have hM : M = ∅ := hp
      rw [hM, eucNormSq_projVec]; simp [tailOuterRadSq]
    | cons t rs ih =>
      intro hp ht
      rcases hp with ⟨_, hsub, hrest'⟩
      have hsplit : M = t.B ∪ (M \ t.B) := (Finset.union_sdiff_of_subset hsub).symm
      rw [eucNormSq_projVec, hsplit, Finset.sum_union Finset.disjoint_sdiff,
        ← eucNormSq_projVec t.B, ← eucNormSq_projVec (M \ t.B)]
      simp only [tailOuterRadSq, List.map_cons, List.sum_cons]
      have ht1 : eucNormSq (projVec t.B (x - a_out)) ≤ t.R ^ 2 := by
        rw [← eucNorm_sq]
        exact pow_le_pow_left₀ (eucNorm_nonneg _) (ht t (List.mem_cons_self t rs)) 2
      have ht2 := ih (M \ t.B) hrest' (fun t' ht' => ht t' (List.mem_cons_of_mem t ht'))
      exact add_le_add ht1 ht2
  exact hsum_eq (N \ s.B) rest hrest_part (fun t ht => hout x hx t (List.mem_cons_of_mem s ht))

end Definitions

section FiberStability

variable {m : ℕ}

/-- **Lemma 6.1(i) (coordinate-block fiber stability at a common base point):**
if `b` has depth `≥ ρ` in `projCC B L`, `EucHausdorffOn N K L δ`, and `L` has `N \ B`-diameter `≤ W`,
then every `x ∈ sliceCC B b K` has `y'' ∈ sliceCC B b L` with `‖P_{N\B}(x - y'')‖ ≤ δ (1 + W / ρ)`. -/
lemma fiber_stability_same_base_dir {N B : Finset (Fin m)} (hsub : B ⊆ N)
    {K L : CompactConvex m} {b : Fin B.card → ℝ} {ρ δ W : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hW_L : ∀ p ∈ L.carrier, ∀ q ∈ L.carrier, eucNorm (projVec (N \ B) (p - q)) ≤ W)
    (hball : closedEucBall b ρ ⊆ (projCC B L).carrier)
    (hH : EucHausdorffOn N K L δ)
    {x : Fin m → ℝ} (hxK : x ∈ K.carrier) (hxb : projVec B x = b) :
    ∃ y'' ∈ L.carrier, projVec B y'' = b ∧
      eucNorm (projVec (N \ B) (x - y'')) ≤ δ * (1 + W / ρ) := by
  obtain ⟨_, ⟨y', hy'L, rfl⟩, hxy'⟩ := hH.1 (projVec N x) ⟨x, hxK, rfl⟩
  have hproj_norm : ∀ (S : Finset (Fin m)), S ⊆ N →
      eucNorm (projVec S (x - y')) ≤ eucNorm (projVec N (x - y')) := by
    intro S hS; unfold eucNorm; apply Real.sqrt_le_sqrt
    rw [eucNormSq_projVec, eucNormSq_projVec]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _
  have hxy'_N : eucNorm (projVec N (x - y')) ≤ δ := hxy'
  have hbb' : eucNorm (b - projVec B y') ≤ δ := by
    rw [← hxb]; exact le_trans (hproj_norm B hsub) hxy'_N
  have hFF' : eucNorm (projVec (N \ B) (x - y')) ≤ δ :=
    le_trans (hproj_norm (N \ B) Finset.sdiff_subset) hxy'_N
  set b' : Fin B.card → ℝ := projVec B y'
  by_cases hbeq : b = b'
  · refine ⟨y', hy'L, hbeq.symm, ?_⟩
    have h1 : 1 ≤ 1 + W / ρ := le_add_of_nonneg_right (div_nonneg hW hρ.le)
    exact le_trans hFF' (le_mul_of_one_le_right hδ h1)
  · set d : ℝ := eucNorm (b - b')
    have hdpos : 0 < d := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hbeq)
    set b'' : Fin B.card → ℝ := b + (ρ / d) • (b - b')
    have hb''_ball : b'' ∈ closedEucBall b ρ := by
      change eucNorm (b'' - b) ≤ ρ
      have : b'' - b = (ρ / d) • (b - b') := by dsimp [b'']; abel
      rw [this, eucNorm_smul, abs_of_nonneg (div_nonneg hρ.le hdpos.le)]
      change (ρ / d) * d ≤ ρ
      rw [div_mul_cancel₀ ρ hdpos.ne']
    obtain ⟨z, hzL, hzb''⟩ := hball hb''_ball
    set t : ℝ := d / (d + ρ)
    have ht0 : 0 ≤ t := div_nonneg hdpos.le (by linarith)
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    set y'' : Fin m → ℝ := (1 - t) • y' + t • z
    refine ⟨y'', L.convex hy'L hzL (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t), ?_, ?_⟩
    · funext j
      simp only [projVec, y'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hy'j : y' (B.orderEmbOfFin rfl j) = b' j := rfl
      have hzj : z (B.orderEmbOfFin rfl j) = b'' j := congrFun hzb'' j
      rw [hy'j, hzj]
      dsimp [b'', t]
      field_simp [hdpos.ne', show d + ρ ≠ 0 by linarith]; ring
    · have hsub_eq : projVec (N \ B) (x - y'') =
          projVec (N \ B) (x - y') - t • projVec (N \ B) (z - y') := by
        funext j; simp only [projVec, y'', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsub_eq]
      have ht_le : t ≤ δ / ρ := by
        dsimp [t]
        calc d / (d + ρ) ≤ d / ρ := div_le_div_of_nonneg_left hdpos.le hρ (by linarith)
          _ ≤ δ / ρ := div_le_div_of_nonneg_right hbb' hρ.le
      calc eucNorm (projVec (N \ B) (x - y') - t • projVec (N \ B) (z - y'))
          ≤ eucNorm (projVec (N \ B) (x - y')) + eucNorm (t • projVec (N \ B) (z - y')) :=
            eucNorm_sub_le _ _
        _ = eucNorm (projVec (N \ B) (x - y')) + t * eucNorm (projVec (N \ B) (z - y')) := by
            rw [eucNorm_smul, abs_of_nonneg ht0]
        _ ≤ δ + (δ / ρ) * W :=
            add_le_add hFF' (mul_le_mul ht_le (hW_L z hzL y' hy'L) (eucNorm_nonneg _) (div_nonneg hδ hρ.le))
        _ = δ * (1 + W / ρ) := by ring

/-- **Lemma 6.1(ii) (coordinate-block fiber stability under moving base point):**
if `b'` has depth `≥ ρ` in `projCC B L` and `L` has `N \ B`-diameter `≤ W`,
then every `x ∈ sliceCC B b L` has `y'' ∈ sliceCC B b' L` with `‖P_{N\B}(x - y'')‖ ≤ ‖b - b'‖ (W / ρ)`. -/
lemma fiber_stability_move_base_dir {N B : Finset (Fin m)}
    {L : CompactConvex m} {b b' : Fin B.card → ℝ} {ρ W : ℝ}
    (hρ : 0 < ρ) (_hW : 0 ≤ W)
    (hW_L : ∀ p ∈ L.carrier, ∀ q ∈ L.carrier, eucNorm (projVec (N \ B) (p - q)) ≤ W)
    (hball : closedEucBall b' ρ ⊆ (projCC B L).carrier)
    {x : Fin m → ℝ} (hxL : x ∈ L.carrier) (hxb : projVec B x = b) :
    ∃ y'' ∈ L.carrier, projVec B y'' = b' ∧
      eucNorm (projVec (N \ B) (x - y'')) ≤ eucNorm (b - b') * (W / ρ) := by
  by_cases hbeq : b' = b
  · refine ⟨x, hxL, by rw [hxb, hbeq], ?_⟩
    have h0 : projVec (N \ B) 0 = 0 := rfl
    simp [hbeq, h0, eucNorm_zero]
  · set d : ℝ := eucNorm (b' - b)
    have hdpos : 0 < d := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hbeq)
    set b'' : Fin B.card → ℝ := b' + (ρ / d) • (b' - b)
    have hb''_ball : b'' ∈ closedEucBall b' ρ := by
      change eucNorm (b'' - b') ≤ ρ
      have : b'' - b' = (ρ / d) • (b' - b) := by dsimp [b'']; abel
      rw [this, eucNorm_smul, abs_of_nonneg (div_nonneg hρ.le hdpos.le)]
      change (ρ / d) * d ≤ ρ
      rw [div_mul_cancel₀ ρ hdpos.ne']
    obtain ⟨z, hzL, hzb''⟩ := hball hb''_ball
    set t : ℝ := d / (d + ρ)
    have ht0 : 0 ≤ t := div_nonneg hdpos.le (by linarith)
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    set y'' : Fin m → ℝ := (1 - t) • x + t • z
    refine ⟨y'', L.convex hxL hzL (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t), ?_, ?_⟩
    · funext j
      simp only [projVec, y'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hxj : x (B.orderEmbOfFin rfl j) = b j := congrFun hxb j
      have hzj : z (B.orderEmbOfFin rfl j) = b'' j := congrFun hzb'' j
      rw [hxj, hzj]
      dsimp [b'', t]
      field_simp [hdpos.ne', show d + ρ ≠ 0 by linarith]; ring
    · have hsub_eq : projVec (N \ B) (x - y'') = -(t • projVec (N \ B) (z - x)) := by
        funext j; simp only [projVec, y'', Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      rw [hsub_eq, eucNorm_neg, eucNorm_smul, abs_of_nonneg ht0]
      have ht_le : t ≤ eucNorm (b - b') / ρ := by
        dsimp [t]; rw [eucNorm_sub_rev b b']
        exact div_le_div_of_nonneg_left hdpos.le hρ (by linarith)
      calc t * eucNorm (projVec (N \ B) (z - x))
          ≤ (eucNorm (b - b') / ρ) * W :=
            mul_le_mul ht_le (hW_L z hzL x hxL) (eucNorm_nonneg _) (div_nonneg (eucNorm_nonneg _) hρ.le)
        _ = eucNorm (b - b') * (W / ρ) := by ring

/-- Combined Lemma 6.1 fiber Hausdorff bound on `N \ B` between `sliceCC B b K` and `sliceCC B b' L`. -/
theorem euc_fiber_stability_combined {N B : Finset (Fin m)} (hsub : B ⊆ N)
    {K L : CompactConvex m} {b b' : Fin B.card → ℝ}
    (hneK : (K.carrier ∩ {x | projVec B x = b}).Nonempty)
    (hneL : (L.carrier ∩ {x | projVec B x = b'}).Nonempty)
    {ρ δ W : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (hW_K : ∀ p ∈ K.carrier, ∀ q ∈ K.carrier, eucNorm (projVec (N \ B) (p - q)) ≤ W)
    (hW_L : ∀ p ∈ L.carrier, ∀ q ∈ L.carrier, eucNorm (projVec (N \ B) (p - q)) ≤ W)
    (hbK : closedEucBall b ρ ⊆ (projCC B K).carrier)
    (hbL : closedEucBall b ρ ⊆ (projCC B L).carrier)
    (hb'L : closedEucBall b' ρ ⊆ (projCC B L).carrier)
    (hH : EucHausdorffOn N K L δ) :
    EucHausdorffOn (N \ B) (sliceCC B b K hneK) (sliceCC B b' L hneL)
      (δ * (1 + W / ρ) + eucNorm (b - b') * (W / ρ)) := by
  have hbL_mem : b ∈ (projCC B L).carrier := hbL (by simp [closedEucBall, hρ.le])
  obtain ⟨xL0, hxL0, hxbL0⟩ := hbL_mem
  have hneLb : (L.carrier ∩ {x | projVec B x = b}).Nonempty := ⟨xL0, hxL0, hxbL0⟩
  have h1 : EucHausdorffOn (N \ B) (sliceCC B b K hneK) (sliceCC B b L hneLb) (δ * (1 + W / ρ)) := by
    constructor
    · rintro _ ⟨x, ⟨hxK, hxb⟩, rfl⟩
      obtain ⟨y'', hy''L, hy''b, hdist⟩ :=
        fiber_stability_same_base_dir hsub hρ hδ hW hW_L hbL hH hxK hxb
      exact ⟨projVec (N \ B) y'', ⟨y'', ⟨hy''L, hy''b⟩, rfl⟩, hdist⟩
    · rintro _ ⟨y, ⟨hyL, hyb⟩, rfl⟩
      obtain ⟨x'', hx''K, hx''b, hdist⟩ :=
        fiber_stability_same_base_dir hsub hρ hδ hW hW_K hbK hH.symm hyL hyb
      exact ⟨projVec (N \ B) x'', ⟨x'', ⟨hx''K, hx''b⟩, rfl⟩, by rwa [eucNorm_sub_rev]⟩
  have h2 : EucHausdorffOn (N \ B) (sliceCC B b L hneLb) (sliceCC B b' L hneL)
      (eucNorm (b - b') * (W / ρ)) := by
    constructor
    · rintro _ ⟨x, ⟨hxL, hxb⟩, rfl⟩
      obtain ⟨y'', hy''L, hy''b', hdist⟩ :=
        fiber_stability_move_base_dir hρ hW hW_L hb'L hxL hxb
      exact ⟨projVec (N \ B) y'', ⟨y'', ⟨hy''L, hy''b'⟩, rfl⟩, hdist⟩
    · rintro _ ⟨y, ⟨hyL, hyb'⟩, rfl⟩
      obtain ⟨x'', hx''L, hx''b, hdist⟩ :=
        fiber_stability_move_base_dir hρ hW hW_L hbL hyL hyb'
      refine ⟨projVec (N \ B) x'', ⟨x'', ⟨hx''L, hx''b⟩, rfl⟩, ?_⟩
      have h1 : projVec (N \ B) (y - x'') = projVec (N \ B) y - projVec (N \ B) x'' := rfl
      rw [h1, eucNorm_sub_rev, eucNorm_sub_rev b' b] at hdist
      exact hdist
  exact h1.trans h2

end FiberStability

section MultiLevelMembershipAndPropagation

variable {m : ℕ}

lemma admissibleSpecsLen_r_nonneg {η : ℝ} :
    ∀ (n : ℕ) (specs : List (BlockSpec m)), n = specs.length →
      AdmissibleSpecsLen m η n specs → ∀ t ∈ specs, 0 ≤ t.r
  | 0, [], _, _, _, ht => nomatch ht
  | 0, _ :: _, hn, _, _, _ => by simp at hn
  | _ + 1, [], hn, _, _, _ => by simp at hn
  | n + 1, s :: rest, hn, ⟨hB, hΛ, hr0, _, _, _, _, _, _, hrest⟩, t, ht => by
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact hr0
    · set μ : ℝ := fDepth s.B.card s.Λ / (3 * s.Λ)
      have hμ : 0 < μ := div_pos (fDepth_pos hB hΛ) (by linarith)
      have hn' : n = (inheritSpecs μ rest).length := by
        simp only [List.length_cons] at hn; simp [inheritSpecs]; omega
      have hinh := admissibleSpecsLen_r_nonneg n (inheritSpecs μ rest) hn' hrest
        ⟨t.B, μ * t.r, t.R, t.Λ / μ, μ * t.γ⟩ (List.mem_map_of_mem _ hmem)
      exact nonneg_of_mul_nonneg_right hinh hμ

lemma admissibleSpecs_r_nonneg {η : ℝ} {specs : List (BlockSpec m)}
    (hadm : AdmissibleSpecs m η specs) : ∀ t ∈ specs, 0 ≤ t.r :=
  admissibleSpecsLen_r_nonneg specs.length specs rfl hadm

lemma one_add_inv_pow_le_exp {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (1 + 1 / (m : ℝ)) ^ k ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (m : ℝ))]
  calc (1 + 1 / (m : ℝ)) ^ k ≤ (Real.exp (1 / (m : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul _ k).symm
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one hm_pos]
        exact_mod_cast hk

lemma blockPartition_length_le :
    ∀ {N : Finset (Fin m)} {blocks : List (Finset (Fin m))},
      BlockPartition N blocks → blocks.length ≤ N.card
  | N, [], h => by simp
  | N, B :: rest, ⟨hB, hsub, hrest⟩ => by
    have ih := blockPartition_length_le hrest
    have hcard := Finset.card_sdiff hsub
    have hle : B.card ≤ N.card := Finset.card_le_card hsub
    simp only [List.length_cons]
    omega

/-- **Single-level step (Theorem 9.4(i) + degenerate block + corrected `μ = f / (3 Λ)`):**
For any admissible block `s :: rest` and `K` in `InMultiLevel N (s :: rest) K`:
1. `b = (D s.B.card _).eval (projCC s.B K)` lies in `projCC s.B K` (with depth `≥ fDepth * s.r`),
   so the slice `K' = sliceCC s.B b K hne` is nonempty;
2. `K'` satisfies `InMultiLevel (N \ s.B) (inheritSpecs μ rest) K'` with `μ = fDepth / (3 * s.Λ)`. -/
theorem sliceBlocks_step_mem {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} {s : BlockSpec m} {rest : List (BlockSpec m)} {K : CompactConvex m}
    (hadm : AdmissibleSpecs m η (s :: rest))
    (hK : InMultiLevel N (s :: rest) K) :
    let hB : 1 ≤ s.B.card := hadm.1
    let b := (D s.B.card hB).eval (projCC s.B K)
    let f := fDepth s.B.card s.Λ
    let μ := f / (3 * s.Λ)
    closedEucBall b (f * s.r) ⊆ (projCC s.B K).carrier ∧
    ∃ hne : (K.carrier ∩ {x | projVec s.B x = b}).Nonempty,
      InMultiLevel (N \ s.B) (inheritSpecs μ rest) (sliceCC s.B b K hne) := by
  have hr_all := admissibleSpecs_r_nonneg hadm
  rcases hadm with ⟨hB, hΛ, hr0, hrR, hRΛr, _, hη_depth, _, _, _⟩
  rcases hK with ⟨hpart, a_out, a_in, hconst, hout, hin⟩
  set b := (D s.B.card hB).eval (projCC s.B K)
  set f := fDepth s.B.card s.Λ
  set μ := f / (3 * s.Λ)
  have hf_pos : 0 < f := fDepth_pos hB hΛ
  have hf_lt1 : f < 1 := fDepth_lt_one hB hΛ
  have hμ_pos : 0 < μ := div_pos hf_pos (by linarith)
  have hμ_le1 : μ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have ha_in_mem : a_in ∈ K.carrier :=
    hin a_in (fun _ _ => rfl) (fun t ht => by
      have h0 : projVec t.B (a_in - a_in) = 0 := by funext j; simp [projVec]
      rw [h0, eucNorm_zero]; exact hr_all t ht)
  have hball_in : closedEucBall (projVec s.B a_in) s.r ⊆ (projCC s.B K).carrier := by
    intro y hy
    let x : Fin m → ℝ := liftVec s.B y a_in
    have hx_mem : x ∈ K.carrier := by
      apply hin x
      · intro j hjN
        have hjB : j ∉ s.B := fun hj => hjN (hpart.2.1 hj)
        exact liftVec_apply_not_mem s.B y a_in hjB
      · intro t ht
        rcases List.mem_cons.mp ht with ht_eq | ht_rest
        · rw [ht_eq]
          have hdiff : projVec s.B (x - a_in) = y - projVec s.B a_in := by
            funext j; simp only [projVec, Pi.sub_apply, x]
            have := congrFun (projVec_liftVec s.B y a_in) j
            simpa [projVec] using congrArg (· - a_in (s.B.orderEmbOfFin rfl j)) this
          rw [hdiff]; exact hy
        · have hdisj : Disjoint s.B t.B :=
            blockPartition_disjoint_head hpart t.B (List.mem_map_of_mem BlockSpec.B ht_rest)
          have h0 : projVec t.B (x - a_in) = 0 := by
            funext j
            have hmem : t.B.orderEmbOfFin rfl j ∈ t.B := Finset.orderEmbOfFin_mem t.B rfl j
            have hnot : t.B.orderEmbOfFin rfl j ∉ s.B := Finset.disjoint_right.mp hdisj hmem
            simp only [projVec, Pi.sub_apply, Pi.zero_apply, x]
            rw [liftVec_apply_not_mem s.B y a_in hnot, sub_self]
          rw [h0, eucNorm_zero]
          exact hr_all t (List.mem_cons_of_mem s ht_rest)
    exact ⟨x, hx_mem, projVec_liftVec s.B y a_in⟩
  have hdiam_B : EucDiamLe (projCC s.B K) (2 * s.R) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxR := hout x hx s (List.mem_cons_self s rest)
    have hyR := hout y hy s (List.mem_cons_self s rest)
    have htr := eucNorm_sub_le_trans (projVec s.B x) (projVec s.B a_out) (projVec s.B y)
    have h1 : projVec s.B x - projVec s.B a_out = projVec s.B (x - a_out) := rfl
    have h2 : projVec s.B y - projVec s.B a_out = projVec s.B (y - a_out) := rfl
    rw [eucNorm_sub_rev (projVec s.B a_out)] at htr
    rw [h1, h2] at htr
    linarith
  have hdiam_Λr : EucDiamLe (projCC s.B K) (2 * s.Λ * s.r) :=
    fun y₁ hy₁ y₂ hy₂ => le_trans (hdiam_B y₁ hy₁ y₂ hy₂) (by linarith)
  by_cases hr_zero : s.r = 0
  · -- Degenerate zero-width block: `projCC s.B K` is a singleton `{projVec s.B a_out}`!
    have hR0 : s.R = 0 := le_antisymm (by rw [hr_zero, mul_zero] at hRΛr; exact hRΛr) (by linarith)
    have hsing : ∀ y ∈ (projCC s.B K).carrier, y = projVec s.B a_out := by
      rintro _ ⟨x, hx, rfl⟩
      have h0 : eucNorm (projVec s.B (x - a_out)) ≤ 0 := hR0 ▸ hout x hx s (List.mem_cons_self s rest)
      have heq := eucNorm_eq_zero.mp (le_antisymm h0 (eucNorm_nonneg _))
      exact sub_eq_zero.mp heq
    have hb_eq : b = projVec s.B a_out := (D s.B.card hB).eval_singleton (projCC s.B K) _ hsing
    have ha_in_proj : projVec s.B a_in = b := by
      rw [hb_eq]; exact hsing (projVec s.B a_in) ⟨a_in, ha_in_mem, rfl⟩
    have hball_b : closedEucBall b (f * s.r) ⊆ (projCC s.B K).carrier := by
      intro y hy
      rw [hr_zero, mul_zero] at hy
      have hyb : y = b := sub_eq_zero.mp (eucNorm_eq_zero.mp (le_antisymm hy (eucNorm_nonneg _)))
      rw [hyb, ← ha_in_proj]
      exact ⟨a_in, ha_in_mem, rfl⟩
    have hne : (K.carrier ∩ {x | projVec s.B x = b}).Nonempty := ⟨a_in, ha_in_mem, ha_in_proj⟩
    refine ⟨hball_b, hne, ?_⟩
    refine ⟨by rw [inheritSpecs_blocks]; exact hpart.2.2, a_out, a_in, ?_, ?_, ?_⟩
    · intro x hx j hj
      by_cases hjN : j ∈ N
      · have hjB : j ∈ s.B := by
          by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hjN, hnot⟩)
        have hxB : projVec s.B x = b := hx.2
        have heq := congrFun (hxB.trans ha_in_proj.symm) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)
        have hidx : s.B.orderEmbOfFin rfl ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩) = j := by
          change ((s.B.orderIsoOfFin rfl) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)).val = j; simp
        simpa [projVec, hidx] using heq
      · exact hconst x hx.1 j hjN
    · intro x hx t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact hout x hx.1 t₀ (List.mem_cons_of_mem s ht₀)
    · intro x hx_out hx_in
      have hxB : projVec s.B x = b := by
        rw [← ha_in_proj]; funext j
        have hjB : s.B.orderEmbOfFin rfl j ∈ s.B := Finset.orderEmbOfFin_mem s.B rfl j
        exact hx_out _ (by simp [hjB])
      refine ⟨hin x (fun j hjN => hx_out j (fun hj => hjN (Finset.sdiff_subset hj))) ?_, hxB⟩
      intro t ht
      rcases List.mem_cons.mp ht with ht_eq | ht_rest
      · rw [ht_eq]
        have h0 : projVec s.B (x - a_in) = 0 := sub_eq_zero.mpr (hxB.trans ha_in_proj.symm)
        rw [h0, eucNorm_zero]; exact hr0
      · have hle := hx_in ⟨t.B, μ * t.r, t.R, t.Λ / μ, μ * t.γ⟩ (List.mem_map_of_mem _ ht_rest)
        exact le_trans hle (mul_le_of_le_one_left (hr_all t (List.mem_cons_of_mem s ht_rest)) hμ_le1)
  · -- Non-degenerate block `0 < s.r`: apply Theorem 9.2 and convex combination with `μ = f / (3 * Λ)`!
    have hr_pos : 0 < s.r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    obtain ⟨hball_b, hb_mem⟩ :=
      (D s.B.card hB).eval_mem_and_depth hB (projCC s.B K) hr_pos hΛ hball_in hdiam_Λr hη_depth
    obtain ⟨x_b, hx_bK, hx_b_eq⟩ := hb_mem
    have hne : (K.carrier ∩ {x | projVec s.B x = b}).Nonempty := ⟨x_b, hx_bK, hx_b_eq⟩
    refine ⟨hball_b, hne, ?_⟩
    -- Build drifted inner center `a'_in ∈ sliceCC s.B b K hne`!
    by_cases hba : b = projVec s.B a_in
    · refine ⟨by rw [inheritSpecs_blocks]; exact hpart.2.2, a_out, a_in, ?_, ?_, ?_⟩
      · intro x hx j hj
        by_cases hjN : j ∈ N
        · have hjB : j ∈ s.B := by
            by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hjN, hnot⟩)
          have heq := congrFun (hx.2.trans hba) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)
          have hidx : s.B.orderEmbOfFin rfl ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩) = j := by
            change ((s.B.orderIsoOfFin rfl) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)).val = j; simp
          simpa [projVec, hidx] using heq
        · exact hconst x hx.1 j hjN
      · intro x hx t ht
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        exact hout x hx.1 t₀ (List.mem_cons_of_mem s ht₀)
      · intro x hx_out hx_in
        have hxB : projVec s.B x = b := by
          rw [hba]; funext j
          have hjB : s.B.orderEmbOfFin rfl j ∈ s.B := Finset.orderEmbOfFin_mem s.B rfl j
          exact hx_out _ (by simp [hjB])
        refine ⟨hin x (fun j hjN => hx_out j (fun hj => hjN (Finset.sdiff_subset hj))) ?_, hxB⟩
        intro t ht
        rcases List.mem_cons.mp ht with ht_eq | ht_rest
        · rw [ht_eq]
          have h0 : projVec s.B (x - a_in) = 0 := sub_eq_zero.mpr (hxB.trans hba)
          rw [h0, eucNorm_zero]; exact hr0
        · have hle := hx_in ⟨t.B, μ * t.r, t.R, t.Λ / μ, μ * t.γ⟩ (List.mem_map_of_mem _ ht_rest)
          exact le_trans hle (mul_le_of_le_one_left (hr_all t (List.mem_cons_of_mem s ht_rest)) hμ_le1)
    · set d : ℝ := eucNorm (b - projVec s.B a_in)
      have hd_pos : 0 < d := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hba)
      have hd_le : d ≤ 2 * s.R := hdiam_B b ⟨x_b, hx_bK, hx_b_eq⟩ (projVec s.B a_in) ⟨a_in, ha_in_mem, rfl⟩
      set b'' : Fin s.B.card → ℝ := b + ((f * s.r) / d) • (b - projVec s.B a_in)
      have hb''_ball : b'' ∈ closedEucBall b (f * s.r) := by
        change eucNorm (b'' - b) ≤ f * s.r
        have : b'' - b = ((f * s.r) / d) • (b - projVec s.B a_in) := by dsimp [b'']; abel
        rw [this, eucNorm_smul, abs_of_nonneg (div_nonneg (mul_nonneg hf_pos.le hr0) hd_pos.le)]
        change ((f * s.r) / d) * d ≤ f * s.r
        rw [div_mul_cancel₀ _ hd_pos.ne']
      obtain ⟨z, hzK, hzb''⟩ := hball_b hb''_ball
      set μ_act : ℝ := (f * s.r) / (d + f * s.r)
      have hμ_act_pos : 0 < μ_act := div_pos (mul_pos hf_pos hr_pos) (by positivity)
      have hμ_act_le1 : μ_act ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hμ_le_act : μ ≤ μ_act := by
        dsimp [μ, μ_act]
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have h1 : d + f * s.r ≤ 3 * s.Λ * s.r := by nlinarith [hd_le, hRΛr, hf_lt1, hΛ, hr_pos]
        nlinarith [hf_pos, hr_pos]
      set a'_in : Fin m → ℝ := μ_act • a_in + (1 - μ_act) • z
      have ha'_proj : projVec s.B a'_in = b := by
        funext j
        simp only [projVec, a'_in, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hzj : z (s.B.orderEmbOfFin rfl j) = b'' j := congrFun hzb'' j
        rw [hzj]
        simp only [b'', μ_act, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, projVec]
        field_simp [hd_pos.ne', show d + f * s.r ≠ 0 by positivity]; ring
      have ha'_outN : ∀ j ∉ N, a'_in j = a_in j := by
        intro j hjN
        simp only [a'_in, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hconst z hzK j hjN]
        ring
      refine ⟨by rw [inheritSpecs_blocks]; exact hpart.2.2, a_out, a'_in, ?_, ?_, ?_⟩
      · intro x hx j hj
        by_cases hjN : j ∈ N
        · have hjB : j ∈ s.B := by
            by_contra hnot; exact hj (Finset.mem_sdiff.mpr ⟨hjN, hnot⟩)
          have heq := congrFun (hx.2.trans ha'_proj.symm) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)
          have hidx : s.B.orderEmbOfFin rfl ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩) = j := by
            change ((s.B.orderIsoOfFin rfl) ((s.B.orderIsoOfFin rfl).symm ⟨j, hjB⟩)).val = j; simp
          simpa [projVec, hidx] using heq
        · rw [ha'_outN j hjN]; exact hconst x hx.1 j hjN
      · intro x hx t ht
        obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
        exact hout x hx.1 t₀ (List.mem_cons_of_mem s ht₀)
      · intro x hx_out hx_in
        have hxB : projVec s.B x = b := by
          rw [← ha'_proj]; funext j
          have hjB : s.B.orderEmbOfFin rfl j ∈ s.B := Finset.orderEmbOfFin_mem s.B rfl j
          exact hx_out _ (by simp [hjB])
        -- Express `x = μ_act • y + (1 - μ_act) • z` with `y ∈ K.carrier`!
        let y : Fin m → ℝ := a_in + μ_act⁻¹ • (x - a'_in)
        have hy_mem : y ∈ K.carrier := by
          apply hin y
          · intro j hjN
            have hj_sdiff : j ∉ N \ s.B := fun h => hjN (Finset.sdiff_subset h)
            simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              hx_out j hj_sdiff, sub_self, mul_zero, add_zero]
          · intro t ht
            rcases List.mem_cons.mp ht with ht_eq | ht_rest
            · rw [ht_eq]
              have h0 : projVec s.B (y - a_in) = 0 := by
                funext j
                have hjB : s.B.orderEmbOfFin rfl j ∈ s.B := Finset.orderEmbOfFin_mem s.B rfl j
                simp only [projVec, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.zero_apply, add_sub_cancel_left]
                have hxeq := hx_out (s.B.orderEmbOfFin rfl j) (by simp [hjB])
                rw [hxeq, sub_self, mul_zero]
              rw [h0, eucNorm_zero]; exact hr0
            · have hdiff : projVec t.B (y - a_in) = μ_act⁻¹ • projVec t.B (x - a'_in) := by
                funext j; simp [projVec, y]
              rw [hdiff, eucNorm_smul, abs_of_pos (inv_pos.mpr hμ_act_pos)]
              have hle := hx_in ⟨t.B, μ * t.r, t.R, t.Λ / μ, μ * t.γ⟩ (List.mem_map_of_mem _ ht_rest)
              calc μ_act⁻¹ * eucNorm (projVec t.B (x - a'_in))
                  ≤ μ_act⁻¹ * (μ * t.r) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ_act_pos.le)
                _ = (μ / μ_act) * t.r := by ring
                _ ≤ 1 * t.r := mul_le_mul_of_nonneg_right
                      ((div_le_one hμ_act_pos).mpr hμ_le_act) (hr_all t (List.mem_cons_of_mem s ht_rest))
                _ = t.r := one_mul _
        have hx_comb : x = μ_act • y + (1 - μ_act) • z := by
          funext i
          simp only [y, a'_in, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          field_simp [hμ_act_pos.ne']; ring
        refine ⟨hx_comb ▸ K.convex hy_mem hzK hμ_act_pos.le (sub_nonneg.mpr hμ_act_le1) (add_sub_cancel _ _), hxB⟩

/-- **Theorem 9.5(i) (Multi-level membership & singleton slice characterization):**
For any admissible `specs` partitioning `N` and `K` in `InMultiLevel N specs K`,
`sliceBlocks D (specs.map BlockSpec.B) K` is a singleton `{p} ⊆ K.carrier`, so
`fixedFlagSelector D (specs.map BlockSpec.B) K ∈ (sliceBlocks D (specs.map BlockSpec.B) K).carrier ⊆ K.carrier`. -/
theorem sliceBlocks_all_mem {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} (specs : List (BlockSpec m)) {K : CompactConvex m}
    (hadm : AdmissibleSpecs m η specs) (hK : InMultiLevel N specs K) :
    (∀ x ∈ (sliceBlocks D (specs.map BlockSpec.B) K).carrier,
      x = fixedFlagSelector D (specs.map BlockSpec.B) K) ∧
    fixedFlagSelector D (specs.map BlockSpec.B) K ∈ (sliceBlocks D (specs.map BlockSpec.B) K).carrier := by
  match specs with
  | [] =>
    rcases hK with ⟨hN, _, a_in, hconst, _, _⟩
    have hN0 : N = ∅ := hN
    have hall : ∀ x ∈ K.carrier, x = a_in := fun x hx => funext fun j =>
      hconst x hx j (by rw [hN0]; exact Finset.not_mem_empty j)
    have hD0 : infDiam K = 0 := by
      by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
      · simp only [infDiam, hm, dite_true]
        refine le_antisymm ?_ (Finset.le_sup' (coordWidth K) hm.choose_spec |> le_trans (coordWidth_nonneg K _))
        rw [Finset.sup'_le_iff]
        intro i _
        obtain ⟨x, hx, hxmax⟩ := exists_mem_coordMax K i
        obtain ⟨y, hy, hymin⟩ := exists_mem_coordMin K i
        unfold coordWidth; rw [← hxmax, ← hymin, hall x hx, hall y hy, sub_self]
      · simp [infDiam, hm]
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have heq : fixedFlagSelector D [] K = x₀ := by
      unfold fixedFlagSelector sliceBlocks
      exact (eq_coordMid_of_infDiam_eq_zero K hD0 hx₀).symm
    simp only [List.map_nil]
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [heq, hall x hx, hall x₀ hx₀]
    · rwa [heq]
  | s :: rest =>
    have hstep := sliceBlocks_step_mem D hadm hK
    obtain ⟨_, hne, hK'⟩ := hstep
    have hB : 1 ≤ s.B.card := hadm.1
    set μ := fDepth s.B.card s.Λ / (3 * s.Λ)
    have hadm' : AdmissibleSpecs m η (inheritSpecs μ rest) := admissibleSpecs_tail hadm
    have ih := sliceBlocks_all_mem D (inheritSpecs μ rest) hadm' hK'
    rw [inheritSpecs_blocks] at ih
    have hsb : sliceBlocks D ((s :: rest).map BlockSpec.B) K =
        sliceBlocks D (rest.map BlockSpec.B) (sliceCC s.B ((D s.B.card hB).eval (projCC s.B K)) K hne) := by
      simp only [List.map_cons, sliceBlocks, dif_pos hB, dif_pos hne]
    simpa only [fixedFlagSelector, hsb] using ih
termination_by specs.length
decreasing_by simp [inheritSpecs]

theorem fixedFlagSelector_mem {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} {specs : List (BlockSpec m)} {K : CompactConvex m}
    (hadm : AdmissibleSpecs m η specs) (hK : InMultiLevel N specs K) :
    fixedFlagSelector D (specs.map BlockSpec.B) K ∈ K.carrier :=
  sliceBlocks_carrier_subset D _ K (sliceBlocks_all_mem D specs hadm hK).2

/-- On the first block `s.B`, `fixedFlagSelector` agrees with `(D s.B.card _).eval (projCC s.B K)`. -/
lemma fixedFlagSelector_head_proj {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} {s : BlockSpec m} {rest : List (BlockSpec m)} {K : CompactConvex m}
    (hadm : AdmissibleSpecs m η (s :: rest)) (hK : InMultiLevel N (s :: rest) K) :
    projVec s.B (fixedFlagSelector D ((s :: rest).map BlockSpec.B) K) =
      (D s.B.card hadm.1).eval (projCC s.B K) := by
  have hmem := (sliceBlocks_all_mem D (s :: rest) hadm hK).2
  obtain ⟨_, hne, _⟩ := sliceBlocks_step_mem D hadm hK
  have hsb : sliceBlocks D ((s :: rest).map BlockSpec.B) K =
      sliceBlocks D (rest.map BlockSpec.B) (sliceCC s.B ((D s.B.card hadm.1).eval (projCC s.B K)) K hne) := by
    simp only [List.map_cons, sliceBlocks, dif_pos hadm.1, dif_pos hne]
  rw [hsb] at hmem
  exact (sliceBlocks_carrier_subset D _ _ hmem).2

/-- Prefix-suffix splitting for `sliceBlocks` on admissible `specs = pref ++ suff`. -/
lemma sliceBlocks_append_admissible {η : ℝ}
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} (pref suff : List (BlockSpec m)) {K : CompactConvex m}
    (hadm : AdmissibleSpecs m η (pref ++ suff)) (hK : InMultiLevel N (pref ++ suff) K) :
    sliceBlocks D ((pref ++ suff).map BlockSpec.B) K =
      sliceBlocks D (suff.map BlockSpec.B) (sliceBlocks D (pref.map BlockSpec.B) K) := by
  match pref with
  | [] => rfl
  | s :: pref =>
    have hstep := sliceBlocks_step_mem D hadm hK
    obtain ⟨_, hne, hK'⟩ := hstep
    have hB : 1 ≤ s.B.card := hadm.1
    set μ := fDepth s.B.card s.Λ / (3 * s.Λ)
    have hadm' : AdmissibleSpecs m η (inheritSpecs μ (pref ++ suff)) := admissibleSpecs_tail hadm
    have hinh_app : inheritSpecs μ (pref ++ suff) = inheritSpecs μ pref ++ inheritSpecs μ suff :=
      List.map_append _ pref suff
    have hK'' : InMultiLevel (N \ s.B) (inheritSpecs μ (pref ++ suff))
        (sliceCC s.B ((D s.B.card hB).eval (projCC s.B K)) K hne) := hK'
    rw [hinh_app] at hadm' hK''
    have ih := sliceBlocks_append_admissible D (inheritSpecs μ pref) (inheritSpecs μ suff) hadm' hK''
    simp only [List.map_append, inheritSpecs_blocks] at ih
    simp only [List.cons_append, List.map_cons, sliceBlocks, dif_pos hB, dif_pos hne]
    simpa only [List.map_append] using ih
termination_by pref.length
decreasing_by simp [inheritSpecs]

/-- **Single-step small-perturbation propagation (Theorem 9.4 small branch):**
If `δ ≤ tailOuterRad restK`, then base move `‖bK - bL‖ ≤ (c_k + 1/m) δ` and
fiber Hausdorff distance `EucHausdorffOn (N \ B) K' L' ((1 + 1/m) δ)`. -/
theorem sliceBlocks_step_small {η : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η)
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} {sK sL : BlockSpec m} {restK restL : List (BlockSpec m)}
    {K L : CompactConvex m} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB_eq : sK.B = sL.B) (hΛ_eq : sK.Λ = sL.Λ)
    (hadmK : AdmissibleSpecs m η (sK :: restK)) (hadmL : AdmissibleSpecs m η (sL :: restL))
    (hK : InMultiLevel N (sK :: restK) K) (hL : InMultiLevel N (sL :: restL) L)
    (hH : EucHausdorffOn N K L δ)
    (hsmall : δ ≤ tailOuterRad restK) :
    let hBK : 1 ≤ sK.B.card := hadmK.1
    let bK := (D sK.B.card hBK).eval (projCC sK.B K)
    let bL := (D sK.B.card hBK).eval (projCC sK.B L)
    eucNorm (bK - bL) ≤ (steinerConst sK.B.card + 1 / (m : ℝ)) * δ ∧
    ∀ (hneK : (K.carrier ∩ {x | projVec sK.B x = bK}).Nonempty)
      (hneL : (L.carrier ∩ {x | projVec sK.B x = bL}).Nonempty),
      EucHausdorffOn (N \ sK.B) (sliceCC sK.B bK K hneK) (sliceCC sK.B bL L hneL)
        ((1 + 1 / (m : ℝ)) * δ) := by
  have hBK : 1 ≤ sK.B.card := hadmK.1
  set bK := (D sK.B.card hBK).eval (projCC sK.B K)
  set bL := (D sK.B.card hBK).eval (projCC sK.B L)
  have hH_B : EucHausdorffLe (projCC sK.B K) (projCC sK.B L) δ :=
    eucHausdorffOn_subset hK.1.2.1 hH
  have hbase : eucNorm (bK - bL) ≤ (steinerConst sK.B.card + 1 / (m : ℝ)) * δ := by
    have hlip := (D sK.B.card hBK).eval_lipschitz hδ hη hH_B
    have hηm : (sK.B.card : ℝ) * η ≤ 1 / (m : ℝ) := hadmK.2.2.2.2.2.2.2.1
    exact le_trans hlip (mul_le_mul_of_nonneg_right (by linarith) hδ)
  refine ⟨hbase, fun hneK hneL => ?_⟩
  by_cases hδ0 : δ = 0
  · subst hδ0
    have heq_N : projCC N K = projCC N L := hH.eq_of_zero
    have heq_B : projCC sK.B K = projCC sK.B L := hH_B.eq_of_zero
    have hb_eq : bK = bL := by dsimp [bK, bL]; rw [heq_B]
    -- Show `projCC (N \ sK.B) (sliceCC sK.B bK K _) = projCC (N \ sK.B) (sliceCC sK.B bL L _)`
    have hdir : ∀ (A B_cc : CompactConvex m) (b : Fin sK.B.card → ℝ)
        (hneA : (A.carrier ∩ {x | projVec sK.B x = b}).Nonempty)
        (hneB : (B_cc.carrier ∩ {x | projVec sK.B x = b}).Nonempty),
        projCC N A = projCC N B_cc →
        ∀ p ∈ (projCC (N \ sK.B) (sliceCC sK.B b A hneA)).carrier,
          ∃ q ∈ (projCC (N \ sK.B) (sliceCC sK.B b B_cc hneB)).carrier, eucNorm (p - q) ≤ 0 := by
      rintro A B_cc b hneA hneB hAB _ ⟨x, ⟨hxA, hxb⟩, rfl⟩
      have hmemN : projVec N x ∈ (projCC N B_cc).carrier := by rw [← hAB]; exact ⟨x, hxA, rfl⟩
      obtain ⟨y, hyB, hyN⟩ := hmemN
      have hy_eq : ∀ i ∈ N, y i = x i := fun i hiN => by
        have := congrFun hyN ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)
        have hidx : N.orderEmbOfFin rfl ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩) = i := by
          change ((N.orderIsoOfFin rfl) ((N.orderIsoOfFin rfl).symm ⟨i, hiN⟩)).val = i; simp
        simpa [projVec, hidx] using this
      have hyb : projVec sK.B y = b := by
        rw [← hxb]; funext j
        exact hy_eq _ (hK.1.2.1 (Finset.orderEmbOfFin_mem sK.B rfl j))
      have hy_sdiff : projVec (N \ sK.B) y = projVec (N \ sK.B) x := by
        funext j
        exact hy_eq _ (Finset.sdiff_subset (Finset.orderEmbOfFin_mem (N \ sK.B) rfl j))
      refine ⟨projVec (N \ sK.B) y, ⟨y, ⟨hyB, hyb⟩, rfl⟩, ?_⟩
      rw [hy_sdiff, sub_self, eucNorm_zero]
    rw [mul_zero]
    refine ⟨?_, ?_⟩
    · intro p hp
      have h1 := hdir K L bK hneK (hb_eq ▸ hneL) heq_N p hp
      obtain ⟨q, hq, h0⟩ := h1
      exact ⟨q, by simpa [hb_eq] using hq, h0⟩
    · intro q hq
      have h1 := hdir L K bL hneL (hb_eq.symm ▸ hneK) heq_N.symm q hq
      obtain ⟨p, hp, h0⟩ := h1
      exact ⟨p, by simpa [← hb_eq] using hp, by rw [eucNorm_sub_rev]; exact h0⟩
  · -- Positive `δ > 0`: `0 < δ ≤ tailOuterRad restK`, so `0 < sK.r`!
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hRF_pos : 0 < tailOuterRad restK := lt_of_lt_of_le hδ_pos hsmall
    set f : ℝ := fDepth sK.B.card sK.Λ
    have hΛ : 1 ≤ sK.Λ := hadmK.2.1
    have hf_pos : 0 < f := fDepth_pos hBK hΛ
    have hγ_ge : 8 * (m : ℝ) * (2 + steinerConst sK.B.card) / f ≤ sK.γ :=
      hadmK.2.2.2.2.2.2.2.2.1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_ge1 : 1 ≤ steinerConst sK.B.card := one_le_steinerConst (by omega)
    have hγ_pos : 0 < sK.γ := lt_of_lt_of_le (by positivity) hγ_ge
    have hγ_RF : sK.γ * tailOuterRad restK ≤ sK.r := hadmK.2.2.2.2.2.1
    have hrK_pos : 0 < sK.r := lt_of_lt_of_le (mul_pos hγ_pos hRF_pos) hγ_RF
    have hf_δ_le : δ ≤ f * sK.r / 2 := by
      have h1 : 16 * tailOuterRad restK ≤ f * sK.r := by
        have h2 : 16 / f ≤ sK.γ := by
          refine le_trans ?_ hγ_ge
          rw [div_le_div_iff_of_pos_right hf_pos]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith
        have h3 : (16 / f) * tailOuterRad restK ≤ sK.r :=
          le_trans (mul_le_mul_of_nonneg_right h2 hRF_pos.le) hγ_RF
        rw [div_mul_eq_mul_div, div_le_iff₀ hf_pos] at h3
        linarith
      linarith
    set ρ : ℝ := f * sK.r / 2
    have hρ_pos : 0 < ρ := by positivity
    -- Depth of `bK` in `projCC sK.B K` (`≥ f * sK.r ≥ ρ`) and in `projCC sK.B L` (`≥ f * sK.r - δ ≥ ρ`)
    have hbK_ball : closedEucBall bK (f * sK.r) ⊆ (projCC sK.B K).carrier :=
      (sliceBlocks_step_mem D hadmK hK).1
    have hbK_ρK : closedEucBall bK ρ ⊆ (projCC sK.B K).carrier := fun z hz => by
      have hhz : eucNorm (z - bK) ≤ f * sK.r / 2 := hz
      exact hbK_ball (show eucNorm (z - bK) ≤ f * sK.r by linarith [mul_pos hf_pos hrK_pos])
    have hbK_ρL : closedEucBall bK ρ ⊆ (projCC sK.B L).carrier := fun z hz => by
      have hhz : eucNorm (z - bK) ≤ f * sK.r / 2 := hz
      have hδ_le : δ ≤ f * sK.r / 2 := hf_δ_le
      exact closedEucBall_subset_of_hausdorff (mul_nonneg hf_pos.le hrK_pos.le) hbK_ball hH_B
        (show eucNorm (z - bK) ≤ f * sK.r - δ by linarith)
    -- Depth of `bL` in `projCC sK.B L` via `rL* = max sL.r (sK.r - δ)` + Theorem 9.2!
    have hbL_ρL : closedEucBall bL ρ ⊆ (projCC sK.B L).carrier := by
      have hrK_sub : sK.r / 2 ≤ sK.r - δ := by
        have hf1 : f < 1 := fDepth_lt_one hBK hΛ
        have hδ_le : δ ≤ f * sK.r / 2 := hf_δ_le
        have hfr : f * sK.r < sK.r := by nlinarith [hf1, hrK_pos]
        linarith
      set rStar : ℝ := max sL.r (sK.r - δ)
      have hrStar_ge : sK.r / 2 ≤ rStar := le_trans hrK_sub (le_max_right _ _)
      have hrStar_pos : 0 < rStar := lt_of_lt_of_le (by linarith) hrStar_ge
      -- `projCC sK.B L` contains a closed ball of radius `rStar`
      have hball_star : ∃ cStar, closedEucBall cStar rStar ⊆ (projCC sK.B L).carrier := by
        by_cases hcmp : sL.r ≥ sK.r - δ
        · -- Use `a_in` of `L`
          have hr_allL := admissibleSpecs_r_nonneg hadmL
          rcases hL with ⟨hpartL, _, a_inL, hconstL, _, hinL⟩
          refine ⟨projVec sK.B a_inL, fun y hy => ?_⟩
          have hy_sL : eucNorm (y - projVec sK.B a_inL) ≤ sL.r := by
            have heq : rStar = sL.r := max_eq_left hcmp
            rw [← heq]; exact hy
          let x : Fin m → ℝ := liftVec sK.B y a_inL
          have hx_mem : x ∈ L.carrier := by
            apply hinL x
            · intro j hjN
              have hjB : j ∉ sK.B := fun hj => hjN (hK.1.2.1 hj)
              exact liftVec_apply_not_mem sK.B y a_inL hjB
            · intro t ht
              rcases List.mem_cons.mp ht with ht_eq | ht_rest
              · rw [ht_eq]
                have hdiff_norm : eucNorm (projVec sL.B (x - a_inL)) =
                    eucNorm (projVec sK.B (x - a_inL)) := by rw [hB_eq]
                rw [hdiff_norm]
                have hdiff : projVec sK.B (x - a_inL) = y - projVec sK.B a_inL := by
                  funext j; simp only [projVec, Pi.sub_apply, x]
                  have := congrFun (projVec_liftVec sK.B y a_inL) j
                  simpa [projVec] using congrArg (· - a_inL (sK.B.orderEmbOfFin rfl j)) this
                rw [hdiff]; exact hy_sL
              · have hdisj : Disjoint sK.B t.B := by
                  rw [hB_eq]
                  exact blockPartition_disjoint_head hpartL t.B (List.mem_map_of_mem BlockSpec.B ht_rest)
                have h0 : projVec t.B (x - a_inL) = 0 := by
                  funext j
                  have hmem : t.B.orderEmbOfFin rfl j ∈ t.B := Finset.orderEmbOfFin_mem t.B rfl j
                  have hnot : t.B.orderEmbOfFin rfl j ∉ sK.B := Finset.disjoint_right.mp hdisj hmem
                  simp only [projVec, Pi.sub_apply, Pi.zero_apply, x]
                  rw [liftVec_apply_not_mem sK.B y a_inL hnot, sub_self]
                rw [h0, eucNorm_zero]
                exact hr_allL t (List.mem_cons_of_mem sL ht_rest)
          exact ⟨x, hx_mem, projVec_liftVec sK.B y a_inL⟩
        · -- Use `a_in` of `K` transferred to `L` by Hausdorff stability!
          push_neg at hcmp
          have hr_allK := admissibleSpecs_r_nonneg hadmK
          rcases hK with ⟨hpartK, _, a_inK, _, _, hinK⟩
          have hball_K : closedEucBall (projVec sK.B a_inK) sK.r ⊆ (projCC sK.B K).carrier := by
            intro y hy
            let x : Fin m → ℝ := liftVec sK.B y a_inK
            have hx_mem : x ∈ K.carrier := by
              apply hinK x
              · intro j hjN
                have hjB : j ∉ sK.B := fun hj => hjN (hpartK.2.1 hj)
                exact liftVec_apply_not_mem sK.B y a_inK hjB
              · intro t ht
                rcases List.mem_cons.mp ht with ht_eq | ht_rest
                · rw [ht_eq]
                  have hdiff : projVec sK.B (x - a_inK) = y - projVec sK.B a_inK := by
                    funext j; simp only [projVec, Pi.sub_apply, x]
                    have := congrFun (projVec_liftVec sK.B y a_inK) j
                    simpa [projVec] using congrArg (· - a_inK (sK.B.orderEmbOfFin rfl j)) this
                  rw [hdiff]; exact hy
                · have hdisj : Disjoint sK.B t.B :=
                    blockPartition_disjoint_head hpartK t.B (List.mem_map_of_mem BlockSpec.B ht_rest)
                  have h0 : projVec t.B (x - a_inK) = 0 := by
                    funext j
                    have hmem : t.B.orderEmbOfFin rfl j ∈ t.B := Finset.orderEmbOfFin_mem t.B rfl j
                    have hnot : t.B.orderEmbOfFin rfl j ∉ sK.B := Finset.disjoint_right.mp hdisj hmem
                    simp only [projVec, Pi.sub_apply, Pi.zero_apply, x]
                    rw [liftVec_apply_not_mem sK.B y a_inK hnot, sub_self]
                  rw [h0, eucNorm_zero]
                  exact hr_allK t (List.mem_cons_of_mem sK ht_rest)
            exact ⟨x, hx_mem, projVec_liftVec sK.B y a_inK⟩
          have heq : rStar = sK.r - δ := max_eq_right hcmp.le
          exact ⟨projVec sK.B a_inK, heq ▸ closedEucBall_subset_of_hausdorff hrK_pos.le hball_K hH_B⟩
      obtain ⟨cStar, hcStar⟩ := hball_star
      have hdiamL : EucDiamLe (projCC sK.B L) (2 * sK.Λ * rStar) := by
        rcases hL with ⟨_, a_outL, _, _, houtL, _⟩
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hxR : eucNorm (projVec sK.B (x - a_outL)) ≤ sL.R := by
          rw [hB_eq]; exact houtL x hx sL (List.mem_cons_self sL restL)
        have hyR : eucNorm (projVec sK.B (y - a_outL)) ≤ sL.R := by
          rw [hB_eq]; exact houtL y hy sL (List.mem_cons_self sL restL)
        have htr := eucNorm_sub_le_trans (projVec sK.B x) (projVec sK.B a_outL) (projVec sK.B y)
        rw [eucNorm_sub_rev (projVec sK.B a_outL)] at htr
        have hRΛ : sL.R ≤ sK.Λ * sL.r := hΛ_eq ▸ hadmL.2.2.2.2.1
        have hsL_le : sL.r ≤ rStar := le_max_left _ _
        have h1 : projVec sK.B x - projVec sK.B a_outL = projVec sK.B (x - a_outL) := rfl
        have h2 : projVec sK.B y - projVec sK.B a_outL = projVec sK.B (y - a_outL) := rfl
        rw [h1, h2] at htr
        nlinarith [hΛ]
      have hdepth_bL := ((D sK.B.card hBK).eval_mem_and_depth hBK (projCC sK.B L)
        hrStar_pos hΛ hcStar hdiamL hadmK.2.2.2.2.2.2.1).1
      intro z hz
      have hhz : eucNorm (z - bL) ≤ f * sK.r / 2 := hz
      exact hdepth_bL (show eucNorm (z - bL) ≤ f * rStar by nlinarith [hf_pos, hrStar_ge])
    -- Tail extent `W = 4 * tailOuterRad restK` bounds BOTH `K` and `L` on `N \ sK.B`!
    set W : ℝ := 4 * tailOuterRad restK
    have hW_nn : 0 ≤ W := by positivity
    obtain ⟨a_outK, ha_outK⟩ := tail_extent_le_of_inMultiLevel hK
    have hW_K : ∀ p ∈ K.carrier, ∀ q ∈ K.carrier, eucNorm (projVec (N \ sK.B) (p - q)) ≤ W := by
      intro p hp q hq
      have htr := eucNorm_sub_le_trans (projVec (N \ sK.B) p) (projVec (N \ sK.B) a_outK) (projVec (N \ sK.B) q)
      rw [eucNorm_sub_rev (projVec (N \ sK.B) a_outK)] at htr
      have hp1 := ha_outK p hp; have hq1 := ha_outK q hq
      change eucNorm (projVec (N \ sK.B) p - projVec (N \ sK.B) q) ≤ W
      have h1 : projVec (N \ sK.B) p - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (p - a_outK) := rfl
      have h2 : projVec (N \ sK.B) q - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (q - a_outK) := rfl
      rw [h1, h2] at htr
      dsimp [W]; linarith
    have hW_L : ∀ p ∈ L.carrier, ∀ q ∈ L.carrier, eucNorm (projVec (N \ sK.B) (p - q)) ≤ W := by
      intro p hp q hq
      have hH_tail : EucHausdorffOn (N \ sK.B) K L δ := eucHausdorffOn_subset Finset.sdiff_subset hH
      obtain ⟨_, ⟨pK, hpK, rfl⟩, hpp⟩ := hH_tail.2 (projVec (N \ sK.B) p) ⟨p, hp, rfl⟩
      obtain ⟨_, ⟨qK, hqK, rfl⟩, hqq⟩ := hH_tail.2 (projVec (N \ sK.B) q) ⟨q, hq, rfl⟩
      have h1 := eucNorm_sub_le_trans (projVec (N \ sK.B) p) (projVec (N \ sK.B) pK) (projVec (N \ sK.B) q)
      have h2 := eucNorm_sub_le_trans (projVec (N \ sK.B) pK) (projVec (N \ sK.B) qK) (projVec (N \ sK.B) q)
      have hpqK : eucNorm (projVec (N \ sK.B) pK - projVec (N \ sK.B) qK) ≤ 2 * tailOuterRad restK := by
        have htr := eucNorm_sub_le_trans (projVec (N \ sK.B) pK) (projVec (N \ sK.B) a_outK) (projVec (N \ sK.B) qK)
        rw [eucNorm_sub_rev (projVec (N \ sK.B) a_outK)] at htr
        have hp1 := ha_outK pK hpK; have hq1 := ha_outK qK hqK
        have e1 : projVec (N \ sK.B) pK - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (pK - a_outK) := rfl
        have e2 : projVec (N \ sK.B) qK - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (qK - a_outK) := rfl
        rw [e1, e2] at htr; linarith
      rw [eucNorm_sub_rev (projVec (N \ sK.B) p) (projVec (N \ sK.B) pK)] at h1
      change eucNorm (projVec (N \ sK.B) p - projVec (N \ sK.B) q) ≤ W
      dsimp [W]; linarith [hsmall]
    have hcomb := euc_fiber_stability_combined hK.1.2.1 hneK hneL hρ_pos hδ hW_nn hW_K hW_L
      hbK_ρK hbK_ρL hbL_ρL hH
    refine hcomb.mono ?_
    have hratio : (1 + (steinerConst sK.B.card + 1 / (m : ℝ))) * (W / ρ) ≤ 1 / (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 hm_pos.le
      have hfac : 1 + (steinerConst sK.B.card + 1 / (m : ℝ)) ≤ 2 + steinerConst sK.B.card := by linarith
      have hWρ : W / ρ ≤ 8 / (f * sK.γ) := by
        dsimp [W, ρ]
        rw [div_le_div_iff₀ (by positivity) (mul_pos hf_pos hγ_pos)]
        have : 4 * tailOuterRad restK * (f * sK.γ) = 4 * f * (sK.γ * tailOuterRad restK) := by ring
        rw [this]
        nlinarith [hf_pos, hγ_RF]
      have h8 : (2 + steinerConst sK.B.card) * (8 / (f * sK.γ)) ≤ 1 / (m : ℝ) := by
        have hγ_mul : 8 * (m : ℝ) * (2 + steinerConst sK.B.card) ≤ f * sK.γ := by
          have := (div_le_iff₀ hf_pos).mp hγ_ge; linarith
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hf_pos hγ_pos) hm_pos]
        linarith
      calc (1 + (steinerConst sK.B.card + 1 / (m : ℝ))) * (W / ρ)
          ≤ (2 + steinerConst sK.B.card) * (8 / (f * sK.γ)) :=
            mul_le_mul hfac hWρ (div_nonneg hW_nn hρ_pos.le) (by linarith)
        _ ≤ 1 / (m : ℝ) := h8
    calc δ * (1 + W / ρ) + eucNorm (bK - bL) * (W / ρ)
        ≤ δ * (1 + W / ρ) + ((steinerConst sK.B.card + 1 / (m : ℝ)) * δ) * (W / ρ) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hbase (div_nonneg hW_nn hρ_pos.le)) _
      _ = (1 + (1 + (steinerConst sK.B.card + 1 / (m : ℝ))) * (W / ρ)) * δ := by ring
      _ ≤ (1 + 1 / (m : ℝ)) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ

/-- **Theorem 9.5 (Prefix propagation, Appendices H.3 & J.2):**
Given matching prefix blocks `prefK, prefL` where every prefix step is in the small regime
`(1 + 1/m)^r * δ ≤ tailOuterRad (suffix after r for K)`:
1. The remaining slices satisfy `EucHausdorffOn N_tail K_u L_u ((1 + 1/m)^pref.length * δ)`
   (in particular `≤ e * δ`);
2. The fixed prefix coordinates satisfy
   `eucNormSq (projVec (N \ N_tail) (xK - xL)) ≤ (1 + 1/m)^(2 * pref.length) * (N_pref.card * (1 + 1/m)^2) * δ^2`. -/
theorem fixedFlagSelector_prefix_prop {η : ℝ} (hm : 2 ≤ m) (hη : 0 ≤ η)
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)}
    (prefK prefL suffK suffL : List (BlockSpec m))
    {K L : CompactConvex m} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hB_list : prefK.map BlockSpec.B = prefL.map BlockSpec.B)
    (hΛ_list : prefK.map BlockSpec.Λ = prefL.map BlockSpec.Λ)
    (hadmK : AdmissibleSpecs m η (prefK ++ suffK))
    (hadmL : AdmissibleSpecs m η (prefL ++ suffL))
    (hK : InMultiLevel N (prefK ++ suffK) K)
    (hL : InMultiLevel N (prefL ++ suffL) L)
    (hH : EucHausdorffOn N K L δ)
    (hsmall_all : ∀ (r : ℕ), r < prefK.length →
      (1 + 1 / (m : ℝ)) ^ r * δ ≤ tailOuterRad (prefK.drop (r + 1) ++ suffK)) :
    let prefB := prefK.map BlockSpec.B
    let N_tail := prefB.foldl (· \ ·) N
    let K_u := sliceBlocks D prefB K
    let L_u := sliceBlocks D prefB L
    EucHausdorffOn N_tail K_u L_u ((1 + 1 / (m : ℝ)) ^ prefK.length * δ) ∧
    (∀ xK ∈ K_u.carrier, ∀ xL ∈ L_u.carrier,
      eucNormSq (projVec (N \ N_tail) (xK - xL)) ≤
        (1 + 1 / (m : ℝ)) ^ (2 * prefK.length) *
          (((N \ N_tail).card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2) * δ ^ 2) := by
  match prefK, prefL with
  | [], [] =>
    simp only [List.map_nil, List.foldl_nil, sliceBlocks, List.length_nil, pow_zero, one_mul,
      Finset.sdiff_self, Finset.card_empty, CharP.cast_eq_zero, zero_mul, mul_zero]
    refine ⟨hH, fun xK _ xL _ => ?_⟩
    rw [eucNormSq_projVec]; simp
  | [], _ :: _ => nomatch hB_list
  | _ :: _, [] => nomatch hB_list
  | sK :: prefK, sL :: prefL =>
    have hB_eq : sK.B = sL.B := (List.cons.inj hB_list).1
    have hB_rest : prefK.map BlockSpec.B = prefL.map BlockSpec.B := (List.cons.inj hB_list).2
    have hΛ_eq : sK.Λ = sL.Λ := (List.cons.inj hΛ_list).1
    have hΛ_rest : prefK.map BlockSpec.Λ = prefL.map BlockSpec.Λ := (List.cons.inj hΛ_list).2
    have hsmall0 : δ ≤ tailOuterRad (prefK ++ suffK) := by
      simpa using hsmall_all 0 (Nat.zero_lt_succ _)
    have hstepK := sliceBlocks_step_mem D hadmK hK
    have hstepL := sliceBlocks_step_mem D hadmL hL
    obtain ⟨_, hneK, hK'⟩ := hstepK
    obtain ⟨_, hneL', hL'⟩ := hstepL
    have hneL : (L.carrier ∩ {x | projVec sK.B x = (D sK.B.card hadmK.1).eval (projCC sK.B L)}).Nonempty := by
      have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card),
          B₁ = B₂ →
          (L.carrier ∩ {x | projVec B₂ x = (D B₂.card h2).eval (projCC B₂ L)}).Nonempty →
          (L.carrier ∩ {x | projVec B₁ x = (D B₁.card h1).eval (projCC B₁ L)}).Nonempty := by
        rintro B _ h1 h2 rfl h; exact h
      exact haux sK.B sL.B hadmK.1 hadmL.1 hB_eq hneL'
    have hsmall_step := sliceBlocks_step_small (by omega) hη D hδ hB_eq hΛ_eq hadmK hadmL hK hL hH hsmall0
    have hbase : eucNorm ((D sK.B.card hadmK.1).eval (projCC sK.B K) -
        (D sK.B.card hadmK.1).eval (projCC sK.B L)) ≤ (steinerConst sK.B.card + 1 / (m : ℝ)) * δ :=
      hsmall_step.1
    have hH' : EucHausdorffOn (N \ sK.B)
        (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B K)) K hneK)
        (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B L)) L hneL)
        ((1 + 1 / (m : ℝ)) * δ) :=
      hsmall_step.2 hneK hneL
    set μ := fDepth sK.B.card sK.Λ / (3 * sK.Λ)
    have hμ_eq : fDepth sL.B.card sL.Λ / (3 * sL.Λ) = μ := by rw [← hB_eq, ← hΛ_eq]
    have hadmK' : AdmissibleSpecs m η (inheritSpecs μ prefK ++ inheritSpecs μ suffK) := by
      have h1 : AdmissibleSpecs m η (inheritSpecs μ (prefK ++ suffK)) := admissibleSpecs_tail hadmK
      rwa [show inheritSpecs μ (prefK ++ suffK) = inheritSpecs μ prefK ++ inheritSpecs μ suffK from
        List.map_append _ prefK suffK] at h1
    have hadmL' : AdmissibleSpecs m η (inheritSpecs μ prefL ++ inheritSpecs μ suffL) := by
      have h1 : AdmissibleSpecs m η (inheritSpecs μ (prefL ++ suffL)) := hμ_eq ▸ admissibleSpecs_tail hadmL
      rwa [show inheritSpecs μ (prefL ++ suffL) = inheritSpecs μ prefL ++ inheritSpecs μ suffL from
        List.map_append _ prefL suffL] at h1
    have hK'_app : InMultiLevel (N \ sK.B) (inheritSpecs μ prefK ++ inheritSpecs μ suffK)
        (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B K)) K hneK) := by
      have h1 : InMultiLevel (N \ sK.B) (inheritSpecs μ (prefK ++ suffK))
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B K)) K hneK) := hK'
      rwa [show inheritSpecs μ (prefK ++ suffK) = inheritSpecs μ prefK ++ inheritSpecs μ suffK from
        List.map_append _ prefK suffK] at h1
    have hL'_app : InMultiLevel (N \ sK.B) (inheritSpecs μ prefL ++ inheritSpecs μ suffL)
        (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B L)) L hneL) := by
      have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card)
          (hne1 : (L.carrier ∩ {x | projVec B₁ x = (D B₁.card h1).eval (projCC B₁ L)}).Nonempty)
          (hne2 : (L.carrier ∩ {x | projVec B₂ x = (D B₂.card h2).eval (projCC B₂ L)}).Nonempty),
          B₁ = B₂ →
          InMultiLevel (N \ B₂) (inheritSpecs μ (prefL ++ suffL))
            (sliceCC B₂ ((D B₂.card h2).eval (projCC B₂ L)) L hne2) →
          InMultiLevel (N \ B₁) (inheritSpecs μ (prefL ++ suffL))
            (sliceCC B₁ ((D B₁.card h1).eval (projCC B₁ L)) L hne1) := by
        rintro B _ h1 h2 hne1 hne2 rfl h; exact h
      have h1 := haux sK.B sL.B hadmK.1 hadmL.1 hneL hneL' hB_eq (hμ_eq ▸ hL')
      rwa [show inheritSpecs μ (prefL ++ suffL) = inheritSpecs μ prefL ++ inheritSpecs μ suffL from
        List.map_append _ prefL suffL] at h1
    have hB_inh : (inheritSpecs μ prefK).map BlockSpec.B = (inheritSpecs μ prefL).map BlockSpec.B := by
      rw [inheritSpecs_blocks, inheritSpecs_blocks]; exact hB_rest
    have hΛ_inh : (inheritSpecs μ prefK).map BlockSpec.Λ = (inheritSpecs μ prefL).map BlockSpec.Λ := by
      unfold inheritSpecs
      rw [List.map_map, List.map_map]
      change prefK.map ((· / μ) ∘ BlockSpec.Λ) = prefL.map ((· / μ) ∘ BlockSpec.Λ)
      rw [← List.map_map, ← List.map_map, hΛ_rest]
    have hsmall_inh : ∀ (r : ℕ) (h : r < (inheritSpecs μ prefK).length),
        (1 + 1 / (m : ℝ)) ^ r * ((1 + 1 / (m : ℝ)) * δ) ≤
          tailOuterRad ((inheritSpecs μ prefK).drop (r + 1) ++ inheritSpecs μ suffK) := by
      intro r hr
      rw [inheritSpecs, List.length_map] at hr
      have hr' : r + 1 < (sK :: prefK).length := Nat.succ_lt_succ hr
      have h1 := hsmall_all (r + 1) hr'
      have hdrop : (inheritSpecs μ prefK).drop (r + 1) ++ inheritSpecs μ suffK =
          inheritSpecs μ (prefK.drop (r + 1) ++ suffK) := by
        unfold inheritSpecs; rw [List.map_append, List.map_drop]
      rw [hdrop, tailOuterRad_inheritSpecs]
      have hpow : (1 + 1 / (m : ℝ)) ^ r * ((1 + 1 / (m : ℝ)) * δ) =
          (1 + 1 / (m : ℝ)) ^ (r + 1) * δ := by rw [pow_succ]; ring
      rw [hpow]; exact h1
    have ih := fixedFlagSelector_prefix_prop hm hη D
      (inheritSpecs μ prefK) (inheritSpecs μ prefL)
      (inheritSpecs μ suffK) (inheritSpecs μ suffL)
      (by positivity) hB_inh hΛ_inh hadmK' hadmL' hK'_app hL'_app hH' hsmall_inh
    have hlen_inh : (inheritSpecs μ prefK).length = prefK.length := List.length_map _ _
    rw [inheritSpecs_blocks, hlen_inh] at ih
    have hsbK : sliceBlocks D ((sK :: prefK).map BlockSpec.B) K =
        sliceBlocks D (prefK.map BlockSpec.B)
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B K)) K hneK) := by
      simp only [List.map_cons, sliceBlocks, dif_pos hadmK.1, dif_pos hneK]
    have hsbL : sliceBlocks D ((sK :: prefK).map BlockSpec.B) L =
        sliceBlocks D (prefK.map BlockSpec.B)
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B L)) L hneL) := by
      simp only [List.map_cons, sliceBlocks, dif_pos hadmK.1, dif_pos hneL]
    have htail_eq : ((sK :: prefK).map BlockSpec.B).foldl (· \ ·) N =
        (prefK.map BlockSpec.B).foldl (· \ ·) (N \ sK.B) := rfl
    refine ⟨?_, ?_⟩
    · rw [htail_eq, hsbK, hsbL]
      have hpow : (1 + 1 / (m : ℝ)) ^ (sK :: prefK).length * δ =
          (1 + 1 / (m : ℝ)) ^ prefK.length * ((1 + 1 / (m : ℝ)) * δ) := by
        simp only [List.length_cons, pow_succ]; ring
      rw [hpow]; exact ih.1
    · intro xK hxK xL hxL
      rw [hsbK] at hxK; rw [hsbL] at hxL
      rw [htail_eq]
      set N_tail := (prefK.map BlockSpec.B).foldl (· \ ·) (N \ sK.B)
      have hfold_sub : ∀ (M : Finset (Fin m)) (bs : List (Finset (Fin m))),
          bs.foldl (· \ ·) M ⊆ M := by
        intro M bs; induction bs generalizing M with
        | nil => exact Finset.Subset.rfl
        | cons B bs ihb => exact Finset.Subset.trans (ihb (M \ B)) Finset.sdiff_subset
      have hNtail_sub : N_tail ⊆ N \ sK.B := hfold_sub (N \ sK.B) (prefK.map BlockSpec.B)
      have hsK_sub : sK.B ⊆ N := hK.1.2.1
      have hdisj : Disjoint sK.B ((N \ sK.B) \ N_tail) :=
        Disjoint.mono_right Finset.sdiff_subset Finset.disjoint_sdiff
      have hunion : N \ N_tail = sK.B ∪ ((N \ sK.B) \ N_tail) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiN, hiT⟩
          by_cases hiB : i ∈ sK.B
          · exact Or.inl hiB
          · exact Or.inr ⟨⟨hiN, hiB⟩, hiT⟩
        · rintro (hiB | ⟨⟨hiN, _⟩, hiT⟩)
          · exact ⟨hsK_sub hiB, fun hiT => (Finset.mem_sdiff.mp (hNtail_sub hiT)).2 hiB⟩
          · exact ⟨hiN, hiT⟩
      have hcard_union : (N \ N_tail).card = sK.B.card + ((N \ sK.B) \ N_tail).card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hnorm_split : eucNormSq (projVec (N \ N_tail) (xK - xL)) =
          eucNormSq (projVec sK.B (xK - xL)) + eucNormSq (projVec ((N \ sK.B) \ N_tail) (xK - xL)) := by
        calc eucNormSq (projVec (N \ N_tail) (xK - xL))
            = ∑ i ∈ N \ N_tail, ((xK - xL) i) ^ 2 := eucNormSq_projVec _ _
          _ = ∑ i ∈ sK.B ∪ ((N \ sK.B) \ N_tail), ((xK - xL) i) ^ 2 := by rw [← hunion]
          _ = (∑ i ∈ sK.B, ((xK - xL) i) ^ 2) + (∑ i ∈ (N \ sK.B) \ N_tail, ((xK - xL) i) ^ 2) :=
              Finset.sum_union hdisj
          _ = eucNormSq (projVec sK.B (xK - xL)) +
                eucNormSq (projVec ((N \ sK.B) \ N_tail) (xK - xL)) := by
              rw [eucNormSq_projVec, eucNormSq_projVec]
      rw [hnorm_split]
      -- On `sK.B`, `xK` and `xL` have coordinates `bK` and `bL`!
      have hxK_B : projVec sK.B xK = (D sK.B.card hadmK.1).eval (projCC sK.B K) :=
        (sliceBlocks_carrier_subset D _ _ hxK).2
      have hxL_B : projVec sK.B xL = (D sK.B.card hadmK.1).eval (projCC sK.B L) :=
        (sliceBlocks_carrier_subset D _ _ hxL).2
      have hB_sq : eucNormSq (projVec sK.B (xK - xL)) ≤
          (sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2 * δ ^ 2 := by
        have hdiff_eq : projVec sK.B (xK - xL) = projVec sK.B xK - projVec sK.B xL := rfl
        rw [hdiff_eq, hxK_B, hxL_B, ← eucNorm_sq]
        have hcs : steinerConst sK.B.card ≤ Real.sqrt sK.B.card := steinerConst_le_sqrt _
        have hle1 : (steinerConst sK.B.card + 1 / (m : ℝ)) ^ 2 ≤
            (sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ (sK.B.card : ℝ) := by exact_mod_cast hadmK.1
          have hsq1 : (1 : ℝ) ≤ Real.sqrt sK.B.card := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
          have hrt_le : Real.sqrt sK.B.card ≤ (sK.B.card : ℝ) := by
            have : (Real.sqrt sK.B.card) ^ 2 ≤ ((sK.B.card : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith
            nlinarith [Real.sqrt_nonneg sK.B.card]
          have h1 : (steinerConst sK.B.card + 1 / (m : ℝ)) ^ 2 ≤
              (Real.sqrt sK.B.card + 1 / (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg (steinerConst_nonneg sK.B.card)
              (div_nonneg zero_le_one (Nat.cast_nonneg m))) (by linarith) 2
          calc (steinerConst sK.B.card + 1 / (m : ℝ)) ^ 2
              ≤ (Real.sqrt sK.B.card + 1 / (m : ℝ)) ^ 2 := h1
            _ = (sK.B.card : ℝ) + 2 * Real.sqrt sK.B.card * (1 / (m : ℝ)) + (1 / (m : ℝ)) ^ 2 := by
                rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
            _ ≤ (sK.B.card : ℝ) + 2 * (sK.B.card : ℝ) * (1 / (m : ℝ)) + (sK.B.card : ℝ) * (1 / (m : ℝ)) ^ 2 := by
                have hm0 : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
                nlinarith [sq_nonneg (1 / (m : ℝ))]
            _ = (sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2 := by ring
        calc eucNorm ((D sK.B.card hadmK.1).eval (projCC sK.B K) -
              (D sK.B.card hadmK.1).eval (projCC sK.B L)) ^ 2
            ≤ ((steinerConst sK.B.card + 1 / (m : ℝ)) * δ) ^ 2 :=
              pow_le_pow_left₀ (eucNorm_nonneg _) hbase 2
          _ = (steinerConst sK.B.card + 1 / (m : ℝ)) ^ 2 * δ ^ 2 := by ring
          _ ≤ (sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2 * δ ^ 2 :=
              mul_le_mul_of_nonneg_right hle1 (sq_nonneg δ)
      have hrest_sq := ih.2 xK hxK xL hxL
      have hpow_ge1 : (1 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ (2 * (sK :: prefK).length) :=
        one_le_pow₀ (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) m)])
      have hB_scaled : eucNormSq (projVec sK.B (xK - xL)) ≤
          (1 + 1 / (m : ℝ)) ^ (2 * (sK :: prefK).length) *
            ((sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2) * δ ^ 2 := by
        refine le_trans hB_sq ?_
        have hnn : 0 ≤ (sK.B.card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2 * δ ^ 2 := by positivity
        nlinarith
      have hrest_eq : (1 + 1 / (m : ℝ)) ^ (2 * prefK.length) *
            ((((N \ sK.B) \ N_tail).card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2) *
            ((1 + 1 / (m : ℝ)) * δ) ^ 2 =
          (1 + 1 / (m : ℝ)) ^ (2 * (sK :: prefK).length) *
            ((((N \ sK.B) \ N_tail).card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2) * δ ^ 2 := by
        simp only [List.length_cons]
        rw [show 2 * (prefK.length + 1) = 2 * prefK.length + 2 by omega, pow_add]
        ring
      rw [hrest_eq] at hrest_sq
      have hcast_card : ((N \ N_tail).card : ℝ) = (sK.B.card : ℝ) + (((N \ sK.B) \ N_tail).card : ℝ) := by
        exact_mod_cast hcard_union
      rw [hcast_card]
      linarith
termination_by prefK.length
decreasing_by simp [inheritSpecs]

/-- **Theorem 9.5(ii) (Full leaf Lipschitz bound):**
`eucNormSq (projVec N (fixedFlagSelector D blocks K - fixedFlagSelector D blocks L)) ≤
  (1 + 1/m)^(2 * specs.length) * (12 * N.card) * δ^2`. -/
theorem fixedFlagSelector_lipschitz_sq {η : ℝ} (hm : 2 ≤ m) (hη : 0 ≤ η)
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {N : Finset (Fin m)} (specsK specsL : List (BlockSpec m))
    {K L : CompactConvex m} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hB_list : specsK.map BlockSpec.B = specsL.map BlockSpec.B)
    (hΛ_list : specsK.map BlockSpec.Λ = specsL.map BlockSpec.Λ)
    (hadmK : AdmissibleSpecs m η specsK) (hadmL : AdmissibleSpecs m η specsL)
    (hK : InMultiLevel N specsK K) (hL : InMultiLevel N specsL L)
    (hH : EucHausdorffOn N K L δ) :
    eucNormSq (projVec N
      (fixedFlagSelector D (specsK.map BlockSpec.B) K -
       fixedFlagSelector D (specsK.map BlockSpec.B) L)) ≤
      (1 + 1 / (m : ℝ)) ^ (2 * specsK.length) * (12 * (N.card : ℝ)) * δ ^ 2 := by
  match specsK, specsL with
  | [], [] =>
    have hN : N = ∅ := hK.1
    rw [hN, eucNormSq_projVec]; simp
  | [], _ :: _ => nomatch hB_list
  | _ :: _, [] => nomatch hB_list
  | sK :: restK, sL :: restL =>
    have hB_eq : sK.B = sL.B := (List.cons.inj hB_list).1
    have hB_rest : restK.map BlockSpec.B = restL.map BlockSpec.B := (List.cons.inj hB_list).2
    have hΛ_eq : sK.Λ = sL.Λ := (List.cons.inj hΛ_list).1
    have hΛ_rest : restK.map BlockSpec.Λ = restL.map BlockSpec.Λ := (List.cons.inj hΛ_list).2
    set pK := fixedFlagSelector D ((sK :: restK).map BlockSpec.B) K
    set pL := fixedFlagSelector D ((sK :: restK).map BlockSpec.B) L
    have hpK_mem : pK ∈ K.carrier := fixedFlagSelector_mem D hadmK hK
    have hpL_mem : pL ∈ L.carrier := by
      have h1 := fixedFlagSelector_mem D hadmL hL
      simpa only [pL, ← hB_list] using h1
    -- Split `N = sK.B ∪ (N \ sK.B)` orthogonally!
    have hsK_sub : sK.B ⊆ N := hK.1.2.1
    have hsplit : N = sK.B ∪ (N \ sK.B) := (Finset.union_sdiff_of_subset hsK_sub).symm
    have hcard_split : (N.card : ℝ) = (sK.B.card : ℝ) + ((N \ sK.B).card : ℝ) := by
      have : N.card = sK.B.card + (N \ sK.B).card := by
        rw [Finset.card_sdiff hsK_sub]; have := Finset.card_le_card hsK_sub; omega
      exact_mod_cast this
    have hnorm_split : eucNormSq (projVec N (pK - pL)) =
        eucNormSq (projVec sK.B (pK - pL)) + eucNormSq (projVec (N \ sK.B) (pK - pL)) := by
      calc eucNormSq (projVec N (pK - pL))
          = ∑ i ∈ N, ((pK - pL) i) ^ 2 := eucNormSq_projVec N (pK - pL)
        _ = ∑ i ∈ sK.B ∪ (N \ sK.B), ((pK - pL) i) ^ 2 := by rw [← hsplit]
        _ = (∑ i ∈ sK.B, ((pK - pL) i) ^ 2) + (∑ i ∈ N \ sK.B, ((pK - pL) i) ^ 2) :=
            Finset.sum_union Finset.disjoint_sdiff
        _ = eucNormSq (projVec sK.B (pK - pL)) + eucNormSq (projVec (N \ sK.B) (pK - pL)) := by
            rw [eucNormSq_projVec, eucNormSq_projVec]
    rw [hnorm_split]
    -- `sK.B`-part bound: `≤ 2.25 * sK.B.card * δ^2`!
    have hB_part : eucNormSq (projVec sK.B (pK - pL)) ≤ (9 / 4 : ℝ) * (sK.B.card : ℝ) * δ ^ 2 := by
      have hpK_B := fixedFlagSelector_head_proj D hadmK hK
      have hpL_B : projVec sK.B pL = (D sK.B.card hadmK.1).eval (projCC sK.B L) := by
        have h1 := fixedFlagSelector_head_proj D hadmL hL
        have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1' : 1 ≤ B₁.card) (h2' : 1 ≤ B₂.card) (p : Fin m → ℝ),
            B₁ = B₂ →
            projVec B₂ p = (D B₂.card h2').eval (projCC B₂ L) →
            projVec B₁ p = (D B₁.card h1').eval (projCC B₁ L) := by
          rintro B _ h1' h2' p rfl h; exact h
        exact haux sK.B sL.B hadmK.1 hadmL.1 pL hB_eq (by dsimp only [pL]; rw [hB_list]; exact h1)
      have hH_B : EucHausdorffLe (projCC sK.B K) (projCC sK.B L) δ :=
        eucHausdorffOn_subset hsK_sub hH
      have hlip := (D sK.B.card hadmK.1).eval_lipschitz hδ hη hH_B
      have hηm : (sK.B.card : ℝ) * η ≤ 1 / (m : ℝ) := hadmK.2.2.2.2.2.2.2.1
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1m : 1 / (m : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hm2
      have hk1 : (1 : ℝ) ≤ (sK.B.card : ℝ) := by exact_mod_cast hadmK.1
      have hrt1 : (1 : ℝ) ≤ Real.sqrt sK.B.card := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk1
      have hconst_le : (steinerConst sK.B.card + (sK.B.card : ℝ) * η) ≤ (3 / 2 : ℝ) * Real.sqrt sK.B.card := by
        have hcs := steinerConst_le_sqrt sK.B.card
        linarith
      have hdiff_eq : projVec sK.B (pK - pL) = projVec sK.B pK - projVec sK.B pL := rfl
      rw [hdiff_eq, hpK_B, hpL_B, ← eucNorm_sq]
      calc eucNorm ((D sK.B.card hadmK.1).eval (projCC sK.B K) -
            (D sK.B.card hadmK.1).eval (projCC sK.B L)) ^ 2
          ≤ ((3 / 2 : ℝ) * Real.sqrt sK.B.card * δ) ^ 2 :=
            pow_le_pow_left₀ (eucNorm_nonneg _) (le_trans hlip (mul_le_mul_of_nonneg_right hconst_le hδ)) 2
        _ = (9 / 4 : ℝ) * (sK.B.card : ℝ) * δ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hpow_ge1 : (1 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ (2 * (sK :: restK).length) :=
      one_le_pow₀ (by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) m)])
    by_cases hsmall : δ ≤ tailOuterRad restK
    · -- Small regime: apply `sliceBlocks_step_small` + IH!
      obtain ⟨_, hneK, hK'⟩ := sliceBlocks_step_mem D hadmK hK
      obtain ⟨_, hneL', hL'⟩ := sliceBlocks_step_mem D hadmL hL
      have hneL : (L.carrier ∩ {x | projVec sK.B x = (D sK.B.card hadmK.1).eval (projCC sK.B L)}).Nonempty := by
        have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card),
            B₁ = B₂ →
            (L.carrier ∩ {x | projVec B₂ x = (D B₂.card h2).eval (projCC B₂ L)}).Nonempty →
            (L.carrier ∩ {x | projVec B₁ x = (D B₁.card h1).eval (projCC B₁ L)}).Nonempty := by
          rintro B _ h1 h2 rfl h; exact h
        exact haux sK.B sL.B hadmK.1 hadmL.1 hB_eq hneL'
      have hH' := (sliceBlocks_step_small (by omega) hη D hδ hB_eq hΛ_eq hadmK hadmL hK hL hH hsmall).2 hneK hneL
      set μ := fDepth sK.B.card sK.Λ / (3 * sK.Λ)
      have hμ_eq : fDepth sL.B.card sL.Λ / (3 * sL.Λ) = μ := by rw [← hB_eq, ← hΛ_eq]
      have hadmK' : AdmissibleSpecs m η (inheritSpecs μ restK) := admissibleSpecs_tail hadmK
      have hadmL' : AdmissibleSpecs m η (inheritSpecs μ restL) := hμ_eq ▸ admissibleSpecs_tail hadmL
      have hL'_eq : InMultiLevel (N \ sK.B) (inheritSpecs μ restL)
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B L)) L hneL) := by
        have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card)
            (hne1 : (L.carrier ∩ {x | projVec B₁ x = (D B₁.card h1).eval (projCC B₁ L)}).Nonempty)
            (hne2 : (L.carrier ∩ {x | projVec B₂ x = (D B₂.card h2).eval (projCC B₂ L)}).Nonempty),
            B₁ = B₂ →
            InMultiLevel (N \ B₂) (inheritSpecs μ restL)
              (sliceCC B₂ ((D B₂.card h2).eval (projCC B₂ L)) L hne2) →
            InMultiLevel (N \ B₁) (inheritSpecs μ restL)
              (sliceCC B₁ ((D B₁.card h1).eval (projCC B₁ L)) L hne1) := by
          rintro B _ h1 h2 hne1 hne2 rfl h; exact h
        exact haux sK.B sL.B hadmK.1 hadmL.1 hneL hneL' hB_eq (hμ_eq ▸ hL')
      have hB_inh : (inheritSpecs μ restK).map BlockSpec.B = (inheritSpecs μ restL).map BlockSpec.B := by
        rw [inheritSpecs_blocks, inheritSpecs_blocks]; exact hB_rest
      have hΛ_inh : (inheritSpecs μ restK).map BlockSpec.Λ = (inheritSpecs μ restL).map BlockSpec.Λ := by
        unfold inheritSpecs
        rw [List.map_map, List.map_map]
        change restK.map ((· / μ) ∘ BlockSpec.Λ) = restL.map ((· / μ) ∘ BlockSpec.Λ)
        rw [← List.map_map, ← List.map_map, hΛ_rest]
      have ih := fixedFlagSelector_lipschitz_sq hm hη D (inheritSpecs μ restK) (inheritSpecs μ restL)
        (by positivity) hB_inh hΛ_inh hadmK' hadmL' hK' hL'_eq hH'
      have hlen_inh : (inheritSpecs μ restK).length = restK.length := List.length_map _ _
      rw [inheritSpecs_blocks, hlen_inh] at ih
      have hpK_eq : pK = fixedFlagSelector D (restK.map BlockSpec.B)
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B K)) K hneK) := by
        dsimp [pK, fixedFlagSelector]; simp only [List.map_cons, sliceBlocks, dif_pos hadmK.1, dif_pos hneK]
      have hpL_eq : pL = fixedFlagSelector D (restK.map BlockSpec.B)
          (sliceCC sK.B ((D sK.B.card hadmK.1).eval (projCC sK.B L)) L hneL) := by
        dsimp [pL, fixedFlagSelector]; simp only [List.map_cons, sliceBlocks, dif_pos hadmK.1, dif_pos hneL]
      rw [← hpK_eq, ← hpL_eq] at ih
      have hpow_eq : (1 + 1 / (m : ℝ)) ^ (2 * restK.length) * (12 * ((N \ sK.B).card : ℝ)) *
          ((1 + 1 / (m : ℝ)) * δ) ^ 2 =
          (1 + 1 / (m : ℝ)) ^ (2 * (sK :: restK).length) * (12 * ((N \ sK.B).card : ℝ)) * δ ^ 2 := by
        simp only [List.length_cons]
        rw [show 2 * (restK.length + 1) = 2 * restK.length + 2 by omega, pow_add]; ring
      rw [hpow_eq] at ih
      rw [hcard_split]
      have hB_le : (9 / 4 : ℝ) * (sK.B.card : ℝ) * δ ^ 2 ≤
          (1 + 1 / (m : ℝ)) ^ (2 * (sK :: restK).length) * (12 * (sK.B.card : ℝ)) * δ ^ 2 := by
        have hnn : 0 ≤ (sK.B.card : ℝ) * δ ^ 2 := by positivity
        nlinarith [hpow_ge1]
      linarith
    · -- Large regime: `tailOuterRad restK < δ`, so `‖P_{N\B}(pK - pL)‖ ≤ 3 δ`!
      push_neg at hsmall
      obtain ⟨a_outK, ha_outK⟩ := tail_extent_le_of_inMultiLevel hK
      have hH_tail : EucHausdorffOn (N \ sK.B) K L δ := eucHausdorffOn_subset Finset.sdiff_subset hH
      obtain ⟨_, ⟨xK, hxK, rfl⟩, hdist⟩ := hH_tail.2 (projVec (N \ sK.B) pL) ⟨pL, hpL_mem, rfl⟩
      have htail_norm : eucNorm (projVec (N \ sK.B) (pK - pL)) ≤ 3 * δ := by
        have h1 := eucNorm_sub_le_trans (projVec (N \ sK.B) pK) (projVec (N \ sK.B) xK) (projVec (N \ sK.B) pL)
        have h2 := eucNorm_sub_le_trans (projVec (N \ sK.B) pK) (projVec (N \ sK.B) a_outK) (projVec (N \ sK.B) xK)
        rw [eucNorm_sub_rev (projVec (N \ sK.B) a_outK)] at h2
        have hp1 := ha_outK pK hpK_mem
        have hx1 := ha_outK xK hxK
        change eucNorm (projVec (N \ sK.B) pK - projVec (N \ sK.B) pL) ≤ 3 * δ
        have e1 : projVec (N \ sK.B) pK - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (pK - a_outK) := rfl
        have e2 : projVec (N \ sK.B) xK - projVec (N \ sK.B) a_outK = projVec (N \ sK.B) (xK - a_outK) := rfl
        rw [e1, e2] at h2
        linarith
      have htail_sq : eucNormSq (projVec (N \ sK.B) (pK - pL)) ≤ 9 * δ ^ 2 := by
        rw [← eucNorm_sq]
        calc eucNorm (projVec (N \ sK.B) (pK - pL)) ^ 2 ≤ (3 * δ) ^ 2 :=
              pow_le_pow_left₀ (eucNorm_nonneg _) htail_norm 2
          _ = 9 * δ ^ 2 := by ring
      have hk1 : (1 : ℝ) ≤ (sK.B.card : ℝ) := by exact_mod_cast hadmK.1
      rw [hcard_split]
      have hsum_le : (9 / 4 : ℝ) * (sK.B.card : ℝ) * δ ^ 2 + 9 * δ ^ 2 ≤
          12 * ((sK.B.card : ℝ) + ((N \ sK.B).card : ℝ)) * δ ^ 2 := by
        have hnn : 0 ≤ ((N \ sK.B).card : ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg δ]
      have hmul : 12 * ((sK.B.card : ℝ) + ((N \ sK.B).card : ℝ)) * δ ^ 2 ≤
          (1 + 1 / (m : ℝ)) ^ (2 * (sK :: restK).length) *
            (12 * ((sK.B.card : ℝ) + ((N \ sK.B).card : ℝ))) * δ ^ 2 := by
        have hnn : 0 ≤ 12 * ((sK.B.card : ℝ) + ((N \ sK.B).card : ℝ)) * δ ^ 2 := by positivity
        nlinarith [hpow_ge1]
      linarith
termination_by specsK.length
decreasing_by simp [inheritSpecs]

/-- **Theorem 9.5(ii) root form:** on `N = Finset.univ`, `fixedFlagSelector` has
Euclidean Lipschitz constant `≤ 16 √m` (in fact `≤ e √(12 m) < 10 √m`). -/
theorem fixedFlagSelector_lipschitz {η : ℝ} (hm : 2 ≤ m) (hη : 0 ≤ η)
    (D : ∀ k : ℕ, 1 ≤ k → RationalDesign k η)
    {specsK specsL : List (BlockSpec m)} {K L : CompactConvex m} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB_list : specsK.map BlockSpec.B = specsL.map BlockSpec.B)
    (hΛ_list : specsK.map BlockSpec.Λ = specsL.map BlockSpec.Λ)
    (hadmK : AdmissibleSpecs m η specsK) (hadmL : AdmissibleSpecs m η specsL)
    (hK : InMultiLevel Finset.univ specsK K) (hL : InMultiLevel Finset.univ specsL L)
    (hH : EucHausdorffLe K L δ) :
    eucNorm (fixedFlagSelector D (specsK.map BlockSpec.B) K -
      fixedFlagSelector D (specsK.map BlockSpec.B) L) ≤ 16 * Real.sqrt m * δ := by
  have hsq := fixedFlagSelector_lipschitz_sq hm hη D specsK specsL hδ hB_list hΛ_list
    hadmK hadmL hK hL ((eucHausdorffOn_univ_iff K L δ).mpr hH)
  have hlen : specsK.length ≤ m := by
    have h1 := blockPartition_length_le hK.1
    simpa using h1
  have hpow : (1 + 1 / (m : ℝ)) ^ (2 * specsK.length) ≤ (Real.exp 1) ^ 2 := by
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) (one_add_inv_pow_le_exp (by omega) hlen) 2
  have he : Real.exp 1 ≤ 279 / 100 := exp_one_le_279_div_100
  have he2 : (Real.exp 1) ^ 2 * 12 ≤ 256 := by
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hnorm_univ : eucNormSq (projVec Finset.univ
      (fixedFlagSelector D (specsK.map BlockSpec.B) K -
       fixedFlagSelector D (specsK.map BlockSpec.B) L)) =
      eucNormSq (fixedFlagSelector D (specsK.map BlockSpec.B) K -
        fixedFlagSelector D (specsK.map BlockSpec.B) L) := by
    rw [eucNormSq_projVec]; rfl
  rw [hnorm_univ, Finset.card_univ, Fintype.card_fin] at hsq
  have hfinal_sq : eucNormSq (fixedFlagSelector D (specsK.map BlockSpec.B) K -
      fixedFlagSelector D (specsK.map BlockSpec.B) L) ≤ (16 * Real.sqrt m * δ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (1 + 1 / (m : ℝ)) ^ (2 * specsK.length) * (12 * (m : ℝ)) ≤ 256 * (m : ℝ) := by
      have : (1 + 1 / (m : ℝ)) ^ (2 * specsK.length) * 12 ≤ (Real.exp 1) ^ 2 * 12 :=
        mul_le_mul_of_nonneg_right hpow (by norm_num)
      nlinarith
    calc eucNormSq _ ≤ (1 + 1 / (m : ℝ)) ^ (2 * specsK.length) * (12 * (m : ℝ)) * δ ^ 2 := hsq
      _ ≤ 256 * (m : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
      _ = 16 ^ 2 * (m : ℝ) * δ ^ 2 := by ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * Real.sqrt m * δ)]
  exact Real.sqrt_le_sqrt hfinal_sq

end MultiLevelMembershipAndPropagation

end FixedFlagComposite
end DefinableSelector

