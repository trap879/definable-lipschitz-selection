import DefinableSelector.FixedFlagComposite

/-!
# DefinableSelector.FrameAlignedSetup

Concrete construction of the frame-aligned adaptive octave-linear decision-tree selector
`frameAlignedSelector` (**Theorem 4 / Theorem 11.1**) on `CompactConvex m` (`m ≥ 2`, `Λ ≥ 1`),
together with:
* Pure path-interval combinatorics (`parsePath`, `leafIntervals`, `rankBlock`, `rankBlock_partition`,
  `rankBlock_eq_of_cut_sep`);
* Non-circular top-down adaptive rational thresholds (`pathState`, `threshAOf`, `threshBOf`,
  `B_max`, `M_max`, `designTol`, `chosenDesign`) using `FixedFlagComposite`'s corrected
  contraction factor `μ = fDepth / (3 * Λ)`;
* Single-body padded admissibility (`PaddedValid`) and **Theorem 4(i) Membership**
  (`theorem_4_frame_aligned_mem`): `InBoxClass m Λ K → frameAlignedSelector m hm Λ hΛ K ∈ K.carrier`
  (covering arbitrary width profiles, ties, and degenerate zero-width coordinates);
* Prefix-cut invariants (`SmallPrefixCuts`), prefix slice propagation (`prefix_slice_prop`),
  and coordinate sub-projection Lemma H.1 wrapper (`steinerPoint_projCC_sub_discrepancy`).
-/

open Set Finset

namespace DefinableSelector
namespace FrameAligned

open EuclideanGeometry GaussianSteiner RationalDesigns FixedFlagComposite

section PathIntervals

/-- Number of octaves `J_nat m = 24 * m * (Nat.sqrt m + 1) ≥ 24 * m * √m`. -/
def J_nat (m : ℕ) : ℕ := 24 * m * (Nat.sqrt m + 1)

lemma one_le_J_nat {m : ℕ} (hm : 2 ≤ m) : 1 ≤ J_nat m := by
  unfold J_nat
  have h1 : 1 ≤ Nat.sqrt m + 1 := Nat.succ_pos _
  nlinarith

lemma J_nat_ge_24_mul_sqrt {m : ℕ} (_hm : 2 ≤ m) :
    24 * (m : ℝ) * Real.sqrt m ≤ (J_nat m : ℝ) := by
  have hlt : m < (Nat.sqrt m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
  have hltR : (m : ℝ) ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt.le
  have hrt : Real.sqrt m ≤ ((Nat.sqrt m + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt m + 1))]
    exact Real.sqrt_le_sqrt hltR
  have hcast : (J_nat m : ℝ) = 24 * (m : ℝ) * ((Nat.sqrt m + 1 : ℕ) : ℝ) := by
    unfold J_nat; push_cast; ring
  rw [hcast]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Parse a reverse-chronological path `u : List Bool` into `(closedIntervals, currentStart)`. -/
def parsePath : List Bool → List (ℕ × ℕ) × ℕ
  | [] => ([], 0)
  | b :: u =>
    let res := parsePath u
    let j := u.length
    if b then (res.1 ++ [(res.2, j + 1)], j + 1)
    else res

/-- Full list of contiguous rank intervals `[lo, hi)` of a leaf `u` (length `m - 1`). -/
def leafIntervals (m : ℕ) (u : List Bool) : List (ℕ × ℕ) :=
  (parsePath u).1 ++ [((parsePath u).2, m)]

/-- Contiguous partition of `[a, b)` into nonempty intervals `[lo, hi)`. -/
def ContigIntervals : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | a, b, [] => a = b
  | a, b, (lo, hi) :: rest => a = lo ∧ lo < hi ∧ ContigIntervals hi b rest

lemma contigIntervals_append :
    ∀ {a b c : ℕ} {l₁ l₂ : List (ℕ × ℕ)},
      ContigIntervals a b l₁ → ContigIntervals b c l₂ → ContigIntervals a c (l₁ ++ l₂)
  | a, b, c, [], l₂, h1, h2 => by rw [h1]; exact h2
  | a, b, c, (lo, hi) :: rest, l₂, ⟨hlo, hlt, hrest⟩, h2 =>
    ⟨hlo, hlt, contigIntervals_append hrest h2⟩

lemma parsePath_spec :
    ∀ (u : List Bool),
      (parsePath u).2 ≤ u.length ∧ ContigIntervals 0 (parsePath u).2 (parsePath u).1
  | [] => ⟨le_rfl, rfl⟩
  | b :: u => by
    obtain ⟨hstart, hcontig⟩ := parsePath_spec u
    simp only [parsePath, List.length_cons]
    cases b
    · exact ⟨Nat.le_succ_of_le hstart, hcontig⟩
    · refine ⟨le_rfl, contigIntervals_append hcontig ?_⟩
      exact ⟨rfl, Nat.lt_succ_of_le hstart, rfl⟩

lemma leafIntervals_contig {m : ℕ} {u : List Bool} (hu : u.length < m) :
    ContigIntervals 0 m (leafIntervals m u) := by
  obtain ⟨hstart, hcontig⟩ := parsePath_spec u
  exact contigIntervals_append hcontig ⟨rfl, by omega, rfl⟩

lemma contigIntervals_bounds :
    ∀ {a b : ℕ} {l : List (ℕ × ℕ)},
      ContigIntervals a b l → ∀ I ∈ l, a ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ b
  | _, _, [], _, _, h => nomatch h
  | a, b, (lo, hi) :: rest, ⟨hlo, hlt, hrest⟩, I, hI => by
    subst hlo
    have hhi_le : hi ≤ b := by
      clear hI hlt
      induction rest generalizing hi with
      | nil => exact le_of_eq hrest
      | cons J rs ih =>
        rcases hrest with ⟨hJ, h1, h2⟩
        rw [hJ]
        exact le_trans (le_of_lt h1) (ih J.2 h2)
    rcases List.mem_cons.mp hI with rfl | hmem
    · exact ⟨le_rfl, hlt, hhi_le⟩
    · obtain ⟨h1, h2, h3⟩ := contigIntervals_bounds hrest I hmem
      exact ⟨le_trans (le_of_lt hlt) h1, h2, h3⟩

/-- Top `b` coordinates of `K` under `sortedOrder K`: `{σ_K(r) | r < b}`. -/
noncomputable def topSet {m : ℕ} (K : CompactConvex m) (b : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun r : Fin m => r.val < b).image (sortedOrder K)

/-- Coordinate block of `K` for rank interval `I = (lo, hi)`: `{σ_K(r) | lo ≤ r < hi}`. -/
noncomputable def rankBlock {m : ℕ} (K : CompactConvex m) (I : ℕ × ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun r : Fin m => I.1 ≤ r.val ∧ r.val < I.2).image (sortedOrder K)

/-- Tail coordinates of `K` from rank `a` onward: `{σ_K(r) | a ≤ r}`. -/
noncomputable def tailSet {m : ℕ} (K : CompactConvex m) (a : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun r : Fin m => a ≤ r.val).image (sortedOrder K)

lemma topSet_mem_iff {m : ℕ} (K : CompactConvex m) (b : ℕ) (i : Fin m) :
    i ∈ topSet K b ↔ ((sortedOrder K).symm i).val < b := by
  unfold topSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨(sortedOrder K).symm i, h, (sortedOrder K).apply_symm_apply i⟩

lemma rankBlock_mem_iff {m : ℕ} (K : CompactConvex m) (I : ℕ × ℕ) (i : Fin m) :
    i ∈ rankBlock K I ↔ I.1 ≤ ((sortedOrder K).symm i).val ∧ ((sortedOrder K).symm i).val < I.2 := by
  unfold rankBlock
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨(sortedOrder K).symm i, h, (sortedOrder K).apply_symm_apply i⟩

lemma tailSet_mem_iff {m : ℕ} (K : CompactConvex m) (a : ℕ) (i : Fin m) :
    i ∈ tailSet K a ↔ a ≤ ((sortedOrder K).symm i).val := by
  unfold tailSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨(sortedOrder K).symm i, h, (sortedOrder K).apply_symm_apply i⟩

lemma topSet_card {m : ℕ} (K : CompactConvex m) {b : ℕ} (hb : b ≤ m) :
    (topSet K b).card = b := by
  unfold topSet
  rw [Finset.card_image_of_injective _ (sortedOrder K).injective]
  have hbij : (Finset.univ.filter fun r : Fin m => r.val < b).card = (Finset.range b).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro n hn
      have hnb : n < b := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_of_lt_of_le hnb hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma rankBlock_card {m : ℕ} (K : CompactConvex m) {lo hi : ℕ} (_hlo : lo ≤ hi) (hhi : hi ≤ m) :
    (rankBlock K (lo, hi)).card = hi - lo := by
  unfold rankBlock
  rw [Finset.card_image_of_injective _ (sortedOrder K).injective]
  have hbij : (Finset.univ.filter fun r : Fin m => lo ≤ r.val ∧ r.val < hi).card =
      (Finset.Ico lo hi).card := by
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr
      have := (Finset.mem_filter.mp hr).2
      exact Finset.mem_Ico.mpr this
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro n hn
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      exact ⟨⟨n, lt_of_lt_of_le h2 hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

lemma rankBlock_eq_sdiff_topSet {m : ℕ} (K : CompactConvex m) (lo hi : ℕ) :
    rankBlock K (lo, hi) = topSet K hi \ topSet K lo := by
  ext i
  simp only [rankBlock_mem_iff, Finset.mem_sdiff, topSet_mem_iff]
  omega

lemma tailSet_zero {m : ℕ} (K : CompactConvex m) : tailSet K 0 = Finset.univ := by
  ext i; simp [tailSet_mem_iff]

lemma tailSet_m {m : ℕ} (K : CompactConvex m) : tailSet K m = ∅ := by
  ext i; simp only [tailSet_mem_iff, Finset.not_mem_empty, iff_false, not_le]
  exact ((sortedOrder K).symm i).isLt

lemma tailSet_eq_compl_topSet {m : ℕ} (K : CompactConvex m) (a : ℕ) :
    tailSet K a = Finset.univ \ topSet K a := by
  ext i; simp only [tailSet_mem_iff, Finset.mem_sdiff, Finset.mem_univ, true_and, topSet_mem_iff]; omega

lemma rankBlock_partition {m : ℕ} (K : CompactConvex m) :
    ∀ {a : ℕ} {ivs : List (ℕ × ℕ)},
      ContigIntervals a m ivs → a ≤ m →
      BlockPartition (tailSet K a) (ivs.map (rankBlock K))
  | a, [], hc, _ => by
    have ha : a = m := hc
    rw [ha]; exact tailSet_m K
  | a, (lo, hi) :: rest, ⟨hlo, hlt, hrest⟩, ha => by
    subst hlo
    have hhi : hi ≤ m := by
      clear ha hlt
      induction rest generalizing hi with
      | nil => exact le_of_eq hrest
      | cons J rs ih =>
        rcases hrest with ⟨hJ, h1, h2⟩
        rw [hJ]
        exact le_trans (le_of_lt h1) (ih J.2 h2)
    refine ⟨?_, ?_, ?_⟩
    · rw [rankBlock_card K (le_of_lt hlt) hhi]; omega
    · intro i hiB
      rw [rankBlock_mem_iff] at hiB
      exact (tailSet_mem_iff K a i).mpr hiB.1
    · have hsdiff : tailSet K a \ rankBlock K (a, hi) = tailSet K hi := by
        ext i; simp only [Finset.mem_sdiff, tailSet_mem_iff, rankBlock_mem_iff]; omega
      rw [hsdiff]
      exact rankBlock_partition K hrest hhi

lemma rankBlock_partition_univ {m : ℕ} (K : CompactConvex m) {ivs : List (ℕ × ℕ)}
    (hc : ContigIntervals 0 m ivs) :
    BlockPartition Finset.univ (ivs.map (rankBlock K)) := by
  rw [← tailSet_zero K]
  exact rankBlock_partition K hc (Nat.zero_le m)

lemma foldl_sdiff_rankBlock {m : ℕ} (K : CompactConvex m) :
    ∀ {a b : ℕ} {ivs : List (ℕ × ℕ)},
      ContigIntervals a b ivs →
      (ivs.map (rankBlock K)).foldl (· \ ·) (tailSet K a) = tailSet K b
  | a, b, [], hc => by rw [hc]; rfl
  | a, b, (lo, hi) :: rest, ⟨hlo, _, hrest⟩ => by
    subst hlo
    simp only [List.map_cons, List.foldl_cons]
    have hsdiff : tailSet K a \ rankBlock K (a, hi) = tailSet K hi := by
      ext i; simp only [Finset.mem_sdiff, tailSet_mem_iff, rankBlock_mem_iff]; omega
    rw [hsdiff]
    exact foldl_sdiff_rankBlock K hrest

/-- Strict gap `h_K(b-1) - h_K(b) > 2 δ` forces `K` and `L` to share the exact same top-`b`
coordinate set `topSet K b = topSet L b`, regardless of ties within blocks. -/
lemma topSet_eq_of_cut_sep {m : ℕ} {K L : CompactConvex m} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) {b : ℕ} (hb1 : 1 ≤ b) (hbm : b < m)
    (hsep : 2 * δ < sortedHalfWidth K ⟨b - 1, by omega⟩ - sortedHalfWidth K ⟨b, hbm⟩) :
    topSet K b = topSet L b := by
  have hsub : topSet K b ⊆ topSet L b := by
    intro i hiK
    rw [topSet_mem_iff] at hiK ⊢
    by_contra hge
    push_neg at hge
    have hK_ge : sortedHalfWidth K ⟨b - 1, by omega⟩ ≤ halfWidth K i := by
      have hr : ((sortedOrder K).symm i) ≤ ⟨b - 1, by omega⟩ := by
        show ((sortedOrder K).symm i).val ≤ b - 1; omega
      have h := sortedHalfWidth_antitone K hr
      simpa [sortedHalfWidth] using h
    have hL_le : halfWidth L i ≤ sortedHalfWidth L ⟨b, hbm⟩ := by
      have hr : (⟨b, hbm⟩ : Fin m) ≤ (sortedOrder L).symm i := hge
      have h := sortedHalfWidth_antitone L hr
      simpa [sortedHalfWidth] using h
    have hd1 := (abs_le.mp (abs_halfWidth_sub_le hH i)).2
    have hd2 := (abs_le.mp (abs_sortedHalfWidth_sub_le hH ⟨b, hbm⟩)).1
    linarith
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [topSet_card K (le_of_lt hbm), topSet_card L (le_of_lt hbm)])

lemma topSet_zero {m : ℕ} (K : CompactConvex m) : topSet K 0 = ∅ := by
  ext i; simp [topSet_mem_iff]

lemma topSet_m {m : ℕ} (K : CompactConvex m) : topSet K m = Finset.univ := by
  ext i; simp only [topSet_mem_iff, Finset.mem_univ, iff_true]
  exact ((sortedOrder K).symm i).isLt

end PathIntervals

section AdaptiveParams

/-- Stored top-down parameter record for each completed block along a tree path. -/
structure ClosedBlockInfo where
  lo : ℕ
  hi : ℕ
  lam1 : ℝ
  lamR : ℝ
  gam1 : ℝ
  curProdEnd : ℝ
  cumMuBefore : ℝ
  threshAEnd : ℕ

/-- Top-down state accumulated along a reverse-chronological path `u : List Bool`. -/
structure PathState where
  closed : List ClosedBlockInfo
  start : ℕ
  curProd : ℝ
  cumMu : ℝ

noncomputable def curLam1 (Λ : ℝ) (st : PathState) (j : ℕ) : ℝ :=
  ((j + 1 - st.start : ℕ) : ℝ) * Λ ^ 2 * st.curProd

noncomputable def curLamR (Λ : ℝ) (st : PathState) (j : ℕ) : ℝ :=
  curLam1 Λ st j / st.cumMu

noncomputable def curF (Λ : ℝ) (st : PathState) (j : ℕ) : ℝ :=
  fDepth (j + 1 - st.start) (curLamR Λ st j)

noncomputable def curMu (Λ : ℝ) (st : PathState) (j : ℕ) : ℝ :=
  curF Λ st j / (3 * curLamR Λ st j)

noncomputable def curGam1 (m : ℕ) (Λ : ℝ) (st : PathState) (j : ℕ) : ℝ :=
  (8 * (m : ℝ) * (2 + ((j + 1 - st.start : ℕ) : ℝ)) / curF Λ st j) / st.cumMu

/-- Rational-integer cut threshold `A(u)` at depth `j = u.length`
(satisfies `48 m^2 ≤ A(u)` and `(8 m^2 (2 + k) Λ^2) / (f * P_μ) ≤ A(u)`). -/
noncomputable def threshAOf (m : ℕ) (Λ : ℝ) (st : PathState) (j : ℕ) : ℕ :=
  Nat.ceil (48 * ((m : ℝ) ^ 2) +
    (8 * (m : ℝ) ^ 2 * (2 + ((j + 1 - st.start : ℕ) : ℝ)) * Λ ^ 2) /
      (curF Λ st j * st.cumMu))

/-- Upper octave threshold `B(u) = 2^{J_nat m} * A(u)`. -/
noncomputable def threshBOf (m : ℕ) (Λ : ℝ) (st : PathState) (j : ℕ) : ℕ :=
  2 ^ (J_nat m) * threshAOf m Λ st j

/-- Non-circular top-down state recursion along `u : List Bool`. -/
noncomputable def pathState (m : ℕ) (Λ : ℝ) : List Bool → PathState
  | [] => ⟨[], 0, 1, 1⟩
  | b :: u =>
    let st := pathState m Λ u
    let j := u.length
    if b then
      let blk : ClosedBlockInfo :=
        ⟨st.start, j + 1, curLam1 Λ st j, curLamR Λ st j, curGam1 m Λ st j,
          st.curProd, st.cumMu, threshAOf m Λ st j⟩
      ⟨st.closed ++ [blk], j + 1, 1, st.cumMu * curMu Λ st j⟩
    else
      ⟨st.closed, st.start, st.curProd * (2 * (threshBOf m Λ st j : ℝ)), st.cumMu⟩

lemma pathState_parsePath (m : ℕ) (Λ : ℝ) :
    ∀ u : List Bool,
      ((pathState m Λ u).closed.map fun b => (b.lo, b.hi)) = (parsePath u).1 ∧
      (pathState m Λ u).start = (parsePath u).2
  | [] => ⟨rfl, rfl⟩
  | b :: u => by
    obtain ⟨h1, h2⟩ := pathState_parsePath m Λ u
    cases b <;> simp [pathState, parsePath, h1, h2]

/-- Core positivity and range invariants of `pathState m Λ u`. -/
lemma pathState_inv {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ u : List Bool,
      (pathState m Λ u).start ≤ u.length ∧
      1 ≤ (pathState m Λ u).curProd ∧
      0 < (pathState m Λ u).cumMu ∧ (pathState m Λ u).cumMu ≤ 1
  | [] => ⟨le_rfl, le_rfl, zero_lt_one, le_rfl⟩
  | b :: u => by
    obtain ⟨hstart, hprod, hmu0, hmu1⟩ := pathState_inv hm hΛ u
    set st := pathState m Λ u
    set j := u.length
    have hk : 1 ≤ j + 1 - st.start := by omega
    have hkR : (1 : ℝ) ≤ ((j + 1 - st.start : ℕ) : ℝ) := by exact_mod_cast hk
    have hlam1 : 1 ≤ curLam1 Λ st j := by
      unfold curLam1
      have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hkR hΛ2) hprod
    have hlamR : 1 ≤ curLamR Λ st j := by
      unfold curLamR
      rw [le_div_iff₀ hmu0]
      linarith
    have hf0 : 0 < curF Λ st j := fDepth_pos hk hlamR
    have hf1 : curF Λ st j < 1 := fDepth_lt_one hk hlamR
    have hmu_cur0 : 0 < curMu Λ st j := div_pos hf0 (by linarith)
    have hmu_cur1 : curMu Λ st j ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    cases b
    · simp only [pathState, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨Nat.le_succ_of_le hstart, ?_, hmu0, hmu1⟩
      have hA_ge : 1 ≤ threshAOf m Λ st j := by
        unfold threshAOf
        have h1 : (1 : ℝ) ≤ 48 * ((m : ℝ) ^ 2) +
            (8 * (m : ℝ) ^ 2 * (2 + ((j + 1 - st.start : ℕ) : ℝ)) * Λ ^ 2) /
              (curF Λ st j * st.cumMu) := by
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hterm : 0 ≤ (8 * (m : ℝ) ^ 2 * (2 + ((j + 1 - st.start : ℕ) : ℝ)) * Λ ^ 2) /
              (curF Λ st j * st.cumMu) := by positivity
          nlinarith
        exact Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      have hB_ge : 1 ≤ threshBOf m Λ st j := by
        unfold threshBOf
        exact Nat.mul_pos (pow_pos (by norm_num) _) hA_ge
      have hBR : (1 : ℝ) ≤ (threshBOf m Λ st j : ℝ) := by exact_mod_cast hB_ge
      nlinarith
    · simp only [pathState, ↓reduceIte, List.length_cons]
      refine ⟨le_rfl, le_rfl, mul_pos hmu0 hmu_cur0, ?_⟩
      calc st.cumMu * curMu Λ st j ≤ 1 * 1 := mul_le_mul hmu1 hmu_cur1 hmu_cur0.le zero_le_one
        _ = 1 := one_mul 1

lemma curLamR_ge_one {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    1 ≤ curLamR Λ (pathState m Λ u) u.length := by
  obtain ⟨hstart, hprod, hmu0, hmu1⟩ := pathState_inv hm hΛ u
  have hk : (1 : ℝ) ≤ ((u.length + 1 - (pathState m Λ u).start : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ u.length + 1 - (pathState m Λ u).start)
  have hlam1 : 1 ≤ curLam1 Λ (pathState m Λ u) u.length := by
    unfold curLam1
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hΛ2) hprod
  unfold curLamR
  rw [le_div_iff₀ hmu0]
  linarith

lemma curF_pos {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    0 < curF Λ (pathState m Λ u) u.length := by
  obtain ⟨hstart, _, _, _⟩ := pathState_inv hm hΛ u
  exact fDepth_pos (by omega) (curLamR_ge_one hm hΛ u)

lemma threshAOf_ge_48_m_sq {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    48 * ((m : ℝ) ^ 2) ≤ (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
  obtain ⟨_, _, hmu0, _⟩ := pathState_inv hm hΛ u
  have hf0 := curF_pos hm hΛ u
  have hterm : 0 ≤ (8 * (m : ℝ) ^ 2 * (2 + ((u.length + 1 - (pathState m Λ u).start : ℕ) : ℝ)) * Λ ^ 2) /
      (curF Λ (pathState m Λ u) u.length * (pathState m Λ u).cumMu) := by positivity
  exact le_trans (by linarith) (Nat.le_ceil _)

lemma threshAOf_ge_48_m_sqrt {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    48 * (m : ℝ) * Real.sqrt m ≤ (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
  have h1 := threshAOf_ge_48_m_sq hm hΛ u
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrt : Real.sqrt m ≤ (m : ℝ) := by
    have : (Real.sqrt m) ^ 2 ≤ (m : ℝ) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; nlinarith
    nlinarith [Real.sqrt_nonneg m]
  nlinarith

lemma threshAOf_ge_gap {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (_hΛ : 1 ≤ Λ) (u : List Bool) :
    (8 * (m : ℝ) ^ 2 * (2 + ((u.length + 1 - (pathState m Λ u).start : ℕ) : ℝ)) * Λ ^ 2) /
      (curF Λ (pathState m Λ u) u.length * (pathState m Λ u).cumMu) ≤
    (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
  have h1 : 0 ≤ 48 * ((m : ℝ) ^ 2) := by positivity
  exact le_trans (by linarith) (Nat.le_ceil _)

lemma threshAOf_pos {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    0 < (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
  have h := threshAOf_ge_48_m_sq hm hΛ u
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [sq_pos_of_pos hm_pos]

/-- All bitstrings of exact length `n`. -/
def allPaths : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allPaths n).image (true :: ·) ∪ (allPaths n).image (false :: ·)

lemma mem_allPaths_iff : ∀ (n : ℕ) (u : List Bool), u ∈ allPaths n ↔ u.length = n
  | 0, [] => by simp [allPaths]
  | 0, _ :: _ => by simp [allPaths]
  | n + 1, [] => by simp [allPaths]
  | n + 1, b :: u => by
    simp only [allPaths, Finset.mem_union, Finset.mem_image, List.length_cons, Nat.succ.injEq]
    cases b
    · simp [mem_allPaths_iff n u]
    · simp [mem_allPaths_iff n u]

/-- All decision-tree prefixes of length `< m`. -/
def allPrefixes (m : ℕ) : Finset (List Bool) :=
  (Finset.range m).biUnion allPaths

lemma mem_allPrefixes_iff {m : ℕ} (u : List Bool) : u ∈ allPrefixes m ↔ u.length < m := by
  simp only [allPrefixes, Finset.mem_biUnion, Finset.mem_range, mem_allPaths_iff]
  exact ⟨fun ⟨_, hk, hlen⟩ => hlen ▸ hk, fun h => ⟨u.length, h, rfl⟩⟩

lemma allPrefixes_nonempty {m : ℕ} (hm : 2 ≤ m) : (allPrefixes m).Nonempty :=
  ⟨[], (mem_allPrefixes_iff []).mpr (by simp only [List.length_nil]; omega)⟩

/-- Maximum upper threshold `B_max(m, Λ) = max_{u.length < m} B(u)`. -/
noncomputable def B_max (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) : ℕ :=
  (allPrefixes m).sup' (allPrefixes_nonempty hm) fun u => threshBOf m Λ (pathState m Λ u) u.length

lemma threshBOf_le_B_max {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) {u : List Bool} (hu : u.length < m) :
    threshBOf m Λ (pathState m Λ u) u.length ≤ B_max m hm Λ :=
  Finset.le_sup' (f := fun v => threshBOf m Λ (pathState m Λ v) v.length)
    ((mem_allPrefixes_iff u).mpr hu)

lemma one_le_B_max {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ B_max m hm Λ := by
  have h0 := threshBOf_le_B_max hm Λ (u := []) (by simp only [List.length_nil]; omega)
  have hA : 1 ≤ threshAOf m Λ (pathState m Λ []) 0 := by
    have := threshAOf_pos hm hΛ []
    exact_mod_cast (by
      have hlt : (0 : ℕ) < threshAOf m Λ (pathState m Λ []) 0 := by exact_mod_cast this
      exact hlt)
  have hB : 1 ≤ threshBOf m Λ (pathState m Λ []) 0 := by
    unfold threshBOf
    exact Nat.mul_pos (pow_pos (by norm_num) _) hA
  exact le_trans hB h0

/-- Maximum within-block product factor `M_max(m, Λ) = (2 * B_max)^m`. -/
noncomputable def M_max (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) : ℝ :=
  (2 * (B_max m hm Λ : ℝ)) ^ m

lemma one_le_M_max {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ M_max m hm Λ := by
  unfold M_max
  have hB : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
  exact one_le_pow₀ (by linarith)

lemma curProd_le_M_max {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {u : List Bool}, u.length < m → (pathState m Λ u).curProd ≤ (2 * (B_max m hm Λ : ℝ)) ^ u.length
  | [], _ => by simp [pathState]
  | b :: u, hu => by
    have hulen : u.length < m := by simp only [List.length_cons] at hu; omega
    have ih := curProd_le_M_max hm hΛ hulen
    have hB_ge1 : (1 : ℝ) ≤ 2 * (B_max m hm Λ : ℝ) := by
      have : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
      linarith
    cases b
    · simp only [pathState, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      have hBle : (threshBOf m Λ (pathState m Λ u) u.length : ℝ) ≤ (B_max m hm Λ : ℝ) := by
        exact_mod_cast threshBOf_le_B_max hm Λ hulen
      have h2le : 2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ) ≤ 2 * (B_max m hm Λ : ℝ) := by
        linarith
      exact mul_le_mul ih h2le (by positivity) (by positivity)
    · simp only [pathState, ↓reduceIte, List.length_cons]
      exact one_le_pow₀ hB_ge1

lemma curProd_mul_two_B_le_M_max {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {u : List Bool} (hu : u.length + 1 < m) :
    (pathState m Λ u).curProd * (2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ)) ≤ M_max m hm Λ := by
  have h1 := curProd_le_M_max hm hΛ (show u.length < m by omega)
  have hB_ge1 : (1 : ℝ) ≤ 2 * (B_max m hm Λ : ℝ) := by
    have : (1 : ℝ) ≤ (B_max m hm Λ : ℝ) := by exact_mod_cast one_le_B_max hm hΛ
    linarith
  have hBle : 2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ) ≤ 2 * (B_max m hm Λ : ℝ) := by
    have : (threshBOf m Λ (pathState m Λ u) u.length : ℝ) ≤ (B_max m hm Λ : ℝ) := by
      exact_mod_cast threshBOf_le_B_max hm Λ (by omega)
    linarith
  calc (pathState m Λ u).curProd * (2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ))
      ≤ (2 * (B_max m hm Λ : ℝ)) ^ u.length * (2 * (B_max m hm Λ : ℝ)) :=
        mul_le_mul h1 hBle (by positivity) (by positivity)
    _ = (2 * (B_max m hm Λ : ℝ)) ^ (u.length + 1) := (pow_succ _ _).symm
    _ ≤ (2 * (B_max m hm Λ : ℝ)) ^ m := pow_le_pow_right₀ hB_ge1 (by omega)

/-- Per-node depth tolerance requirement `curF / (4 * m * curLamR)`. -/
noncomputable def nodeDepthTol (m : ℕ) (Λ : ℝ) (u : List Bool) : ℝ :=
  curF Λ (pathState m Λ u) u.length / (4 * (m : ℝ) * curLamR Λ (pathState m Λ u) u.length)

lemma nodeDepthTol_pos {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (u : List Bool) :
    0 < nodeDepthTol m Λ u := by
  unfold nodeDepthTol
  have hf := curF_pos hm hΛ u
  have hlam := curLamR_ge_one hm hΛ u
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Global design precision `η(m, Λ) > 0` meeting Theorem 9.5 on all `2^{m-1}` leaves and
all quadrature error budgets across Appendix H.2 and Appendix J. -/
noncomputable def designTol (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) : ℝ :=
  min
    ((allPrefixes m).inf' (allPrefixes_nonempty hm) (nodeDepthTol m Λ))
    (min (1 / ((m : ℝ) ^ 2))
      (1 / (4 * (m : ℝ) ^ 2 *
        (2 * Real.sqrt m * M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) + 1))))

lemma designTol_pos {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 < designTol m hm Λ := by
  unfold designTol
  refine lt_min ?_ (lt_min ?_ ?_)
  · rw [Finset.lt_inf'_iff]
    intro u _; exact nodeDepthTol_pos hm hΛ u
  · have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM := one_le_M_max hm hΛ
    have hB : (0 : ℝ) ≤ (B_max m hm Λ : ℝ) := Nat.cast_nonneg _
    positivity

lemma designTol_le_node {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) {u : List Bool} (hu : u.length < m) :
    designTol m hm Λ ≤ nodeDepthTol m Λ u :=
  le_trans (min_le_left _ _) (Finset.inf'_le (nodeDepthTol m Λ) ((mem_allPrefixes_iff u).mpr hu))

lemma designTol_le_inv_sq {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) :
    designTol m hm Λ ≤ 1 / ((m : ℝ) ^ 2) :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma designTol_le_quad {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) :
    designTol m hm Λ ≤ 1 / (4 * (m : ℝ) ^ 2 *
      (2 * Real.sqrt m * M_max m hm Λ * (5 * (B_max m hm Λ : ℝ) + 1) + 1)) :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-- Fixed family of `B_k`-invariant rational designs `D_k` of precision `designTol m hm Λ`,
chosen once per `(m, Λ, k)` via Lemma 4.2 (`exists_Bk_invariant_rational_design`). -/
noncomputable def chosenDesign (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (k : ℕ) (hk : 1 ≤ k) : RationalDesign k (designTol m hm Λ) :=
  Classical.choice (exists_Bk_invariant_rational_design hk (designTol_pos hm hΛ))

/-- Octave-linear cut weight `χ_u(K)` at node `u` of depth `j = u.length < m - 1`. -/
noncomputable def cutWeight (m : ℕ) (_hm : 2 ≤ m) (Λ : ℝ)
    (u : List Bool) (K : CompactConvex m) : ℝ :=
  if hu : u.length + 1 < m then
    PolynomialCore.octaveChi (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (J_nat m)
      (sortedHalfWidth K ⟨u.length, by omega⟩)
      (sortedHalfWidth K ⟨u.length + 1, hu⟩)
  else 0

lemma cutWeight_bounds {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) (u : List Bool) (K : CompactConvex m) :
    0 ≤ cutWeight m hm Λ u K ∧ cutWeight m hm Λ u K ≤ 1 := by
  unfold cutWeight
  split_ifs
  · exact ⟨PolynomialCore.octaveChi_nonneg _ _ _ _,
      PolynomialCore.octaveChi_le_one _ _ (one_le_J_nat hm) _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Leaf selector at leaf `C`: Theorem 9.5's fixed-flag composite on `K`'s rank blocks. -/
noncomputable def leafSelector (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (C : List Bool) (K : CompactConvex m) : Fin m → ℝ :=
  fixedFlagSelector (chosenDesign m hm Λ hΛ) ((leafIntervals m C).map (rankBlock K)) K

/-- **Theorem 4 / Theorem 11.1 Frame-Aligned Adaptive Selector:**
top-down octave-linear decision tree over sorted coordinate half-widths with `B_k`-invariant
rational spherical designs at every leaf. -/
noncomputable def frameAlignedSelector (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (K : CompactConvex m) : Fin m → ℝ :=
  PolynomialCore.evalTree (cutWeight m hm Λ) (leafSelector m hm Λ hΛ) (m - 1) [] K

end AdaptiveParams

section MembershipAndLeafAdmissibility

/-- Single-body `2×`-padded path admissibility:
* every `true` cut at level `t < u.length` satisfies `h_lo = 0 ∨ A(u_t) * h_lo < h_hi`;
* every `false` non-cut at level `t < u.length` satisfies `0 < h_lo ∧ h_hi ≤ 2 * B(u_t) * h_lo`. -/
def PaddedValid {m : ℕ} (Λ : ℝ) : List Bool → CompactConvex m → Prop
  | [], _ => True
  | b :: u, K =>
    PaddedValid Λ u K ∧
    ∀ (hu : u.length + 1 < m),
      let h_hi := sortedHalfWidth K ⟨u.length, by omega⟩
      let h_lo := sortedHalfWidth K ⟨u.length + 1, hu⟩
      if b then
        h_lo = 0 ∨ (threshAOf m Λ (pathState m Λ u) u.length : ℝ) * h_lo < h_hi
      else
        0 < h_lo ∧ h_hi ≤ 2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ) * h_lo

lemma paddedValid_true_of_chi_pos {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {u : List Bool} {K : CompactConvex m}
    (hval : PaddedValid Λ u K) (hchi : 0 < cutWeight m hm Λ u K) :
    PaddedValid Λ (true :: u) K := by
  refine ⟨hval, fun hu => ?_⟩
  simp only [↓reduceIte]
  unfold cutWeight at hchi
  rw [dif_pos hu] at hchi
  set h_hi := sortedHalfWidth K ⟨u.length, by omega⟩
  set h_lo := sortedHalfWidth K ⟨u.length + 1, hu⟩
  by_cases h0 : h_lo = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hlo_pos : 0 < h_lo := lt_of_le_of_ne (sortedHalfWidth_nonneg K _) (Ne.symm h0)
    by_contra hle
    push_neg at hle
    have hz := PolynomialCore.octaveChi_eq_zero_of_le
      (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (threshAOf_pos hm hΛ u) (J_nat m) hlo_pos hle
    linarith

lemma paddedValid_false_of_chi_lt_one {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {u : List Bool} {K : CompactConvex m}
    (hval : PaddedValid Λ u K) (hchi : cutWeight m hm Λ u K < 1) :
    PaddedValid Λ (false :: u) K := by
  refine ⟨hval, fun hu => ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold cutWeight at hchi
  rw [dif_pos hu] at hchi
  set h_hi := sortedHalfWidth K ⟨u.length, by omega⟩
  set h_lo := sortedHalfWidth K ⟨u.length + 1, hu⟩
  have hlo_pos : 0 < h_lo := by
    by_contra hle
    push_neg at hle
    have h1 : PolynomialCore.octaveChi (threshAOf m Λ (pathState m Λ u) u.length : ℝ)
        (J_nat m) h_hi h_lo = 1 := by
      unfold PolynomialCore.octaveChi; rw [if_pos hle]
    linarith
  refine ⟨hlo_pos, ?_⟩
  by_contra hgt
  push_neg at hgt
  have hge : (threshAOf m Λ (pathState m Λ u) u.length : ℝ) * (2 : ℝ) ^ J_nat m * h_lo ≤ h_hi := by
    have hB_eq : (threshBOf m Λ (pathState m Λ u) u.length : ℝ) =
        (2 : ℝ) ^ J_nat m * (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
      unfold threshBOf; push_cast; ring
    have hnn : 0 ≤ (threshBOf m Λ (pathState m Λ u) u.length : ℝ) * h_lo := by positivity
    nlinarith
  have h1 := PolynomialCore.octaveChi_eq_one_of_ge
    (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (threshAOf_pos hm hΛ u)
    (J_nat m) (one_le_J_nat hm) hlo_pos hge
  linarith

lemma leafReachable_paddedValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (K : CompactConvex m) :
    ∀ (rem : ℕ) (u C : List Bool),
      PaddedValid Λ u K →
      PolynomialCore.LeafReachable (cutWeight m hm Λ) rem u K C →
      PaddedValid Λ C K ∧ C.length = u.length + rem
  | 0, u, C, hval, hreach => by
    have hEq : C = u := hreach
    subst hEq; exact ⟨hval, by simp⟩
  | rem + 1, u, C, hval, hreach => by
    rcases hreach with ⟨hpos, hr⟩ | ⟨hlt, hr⟩
    · obtain ⟨hC, hlen⟩ := leafReachable_paddedValid hm hΛ K rem (true :: u) C
        (paddedValid_true_of_chi_pos hm hΛ hval hpos) hr
      exact ⟨hC, by simp only [List.length_cons] at hlen; omega⟩
    · obtain ⟨hC, hlen⟩ := leafReachable_paddedValid hm hΛ K rem (false :: u) C
        (paddedValid_false_of_chi_lt_one hm hΛ hval hlt) hr
      exact ⟨hC, by simp only [List.length_cons] at hlen; omega⟩

/-- Within the current open block `[st.start, u.length]`, `h(start) ≤ curProd * h(u.length)`. -/
lemma curBlock_ratio_of_paddedValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K : CompactConvex m} :
    ∀ {u : List Bool} (hu : u.length < m),
      PaddedValid Λ u K →
      sortedHalfWidth K ⟨(pathState m Λ u).start, lt_of_le_of_lt (pathState_inv hm hΛ u).1 hu⟩ ≤
        (pathState m Λ u).curProd * sortedHalfWidth K ⟨u.length, hu⟩
  | [], _, _ => by simp [pathState]
  | b :: u, hu, ⟨hval, hstep⟩ => by
    have hulen : u.length + 1 < m := by simpa using hu
    cases b
    · simp only [pathState, Bool.false_eq_true, ↓reduceIte]
      have ih := curBlock_ratio_of_paddedValid hm hΛ (by omega : u.length < m) hval
      have hs := (hstep hulen).2
      have hprod0 : 0 ≤ (pathState m Λ u).curProd := by linarith [(pathState_inv hm hΛ u).2.1]
      calc sortedHalfWidth K ⟨(pathState m Λ u).start, _⟩
          ≤ (pathState m Λ u).curProd * sortedHalfWidth K ⟨u.length, by omega⟩ := ih
        _ ≤ (pathState m Λ u).curProd *
              (2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ) *
                sortedHalfWidth K ⟨u.length + 1, hulen⟩) :=
            mul_le_mul_of_nonneg_left hs hprod0
        _ = (pathState m Λ u).curProd * (2 * (threshBOf m Λ (pathState m Λ u) u.length : ℝ)) *
              sortedHalfWidth K ⟨u.length + 1, hulen⟩ := by ring
    · simp only [pathState, ↓reduceIte, one_mul]
      exact le_rfl

/-- All closed blocks recorded in `pathState m Λ u` satisfy the ratio and cut-gap inequalities
whenever `PaddedValid Λ u K`. -/
lemma closedBlocks_valid_of_paddedValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K : CompactConvex m} :
    ∀ {u : List Bool} (_hu : u.length < m),
      PaddedValid Λ u K →
      ∀ blk ∈ (pathState m Λ u).closed,
        blk.lo < blk.hi ∧ blk.hi < m ∧
        (∀ (hlo : blk.lo < m) (hhi1 : blk.hi - 1 < m),
          sortedHalfWidth K ⟨blk.lo, hlo⟩ ≤ blk.curProdEnd * sortedHalfWidth K ⟨blk.hi - 1, hhi1⟩) ∧
        (∀ (hhi : blk.hi < m),
          sortedHalfWidth K ⟨blk.hi, hhi⟩ = 0 ∨
            (blk.threshAEnd : ℝ) * sortedHalfWidth K ⟨blk.hi, hhi⟩ <
              sortedHalfWidth K ⟨blk.hi - 1, by omega⟩) := by
  intro u
  induction u with
  | nil => intro _ _ blk hblk; simp [pathState] at hblk
  | cons b u ih =>
    intro hu ⟨hval, hstep⟩ blk hblk
    have hulen : u.length + 1 < m := by simpa using hu
    cases b
    · simp only [pathState, Bool.false_eq_true, ↓reduceIte] at hblk
      exact ih (by omega) hval blk hblk
    · simp only [pathState, ↓reduceIte, List.mem_append, List.mem_singleton] at hblk
      rcases hblk with hmem | rfl
      · exact ih (by omega) hval blk hmem
      · have hstart : (pathState m Λ u).start ≤ u.length := (pathState_inv hm hΛ u).1
        have hrat := curBlock_ratio_of_paddedValid hm hΛ (by omega : u.length < m) hval
        have hcut := hstep hulen
        simp only [↓reduceIte] at hcut
        refine ⟨by dsimp only; omega, by dsimp only; exact hulen, fun hlo hhi1 => ?_, fun hhi => ?_⟩
        · simpa using hrat
        · simpa using hcut

/-- Full list of `ClosedBlockInfo` for a leaf `C` (length `m - 1`). -/
noncomputable def leafBlocks (m : ℕ) (Λ : ℝ) (C : List Bool) : List ClosedBlockInfo :=
  let st := pathState m Λ C
  st.closed ++ [⟨st.start, m, curLam1 Λ st (m - 1), curLamR Λ st (m - 1), curGam1 m Λ st (m - 1),
    st.curProd, st.cumMu, threshAOf m Λ st (m - 1)⟩]

/-- Convert a `ClosedBlockInfo` to a `BlockSpec m` for body `K`. -/
noncomputable def blockSpecOfInfo {m : ℕ} (Λ : ℝ) (K : CompactConvex m)
    (b : ClosedBlockInfo) : BlockSpec m :=
  ⟨rankBlock K (b.lo, b.hi),
   if h : b.hi - 1 < m then sortedHalfWidth K ⟨b.hi - 1, h⟩ / Λ else 0,
   if h : b.lo < m then Real.sqrt ((b.hi - b.lo : ℕ) : ℝ) * Λ * sortedHalfWidth K ⟨b.lo, h⟩ else 0,
   b.lam1,
   b.gam1⟩

/-- Full list of `BlockSpec m` for a leaf `C` and body `K`. -/
noncomputable def specsOfLeaf {m : ℕ} (Λ : ℝ) (C : List Bool) (K : CompactConvex m) :
    List (BlockSpec m) :=
  (leafBlocks m Λ C).map (blockSpecOfInfo Λ K)

lemma specsOfLeaf_blocks {m : ℕ} (Λ : ℝ) (C : List Bool) (K : CompactConvex m) :
    (specsOfLeaf Λ C K).map BlockSpec.B = (leafIntervals m C).map (rankBlock K) := by
  unfold specsOfLeaf leafBlocks leafIntervals blockSpecOfInfo
  rw [List.map_map, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
  have h1 := (pathState_parsePath m Λ C).1
  have h2 := (pathState_parsePath m Λ C).2
  rw [← h1, ← h2]
  simp [List.map_map, Function.comp_def]

lemma inheritSpecs_inheritSpecs {m : ℕ} (μ₁ μ₂ : ℝ) (rest : List (BlockSpec m)) :
    inheritSpecs μ₂ (inheritSpecs μ₁ rest) = inheritSpecs (μ₁ * μ₂) rest := by
  unfold inheritSpecs
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, BlockSpec.mk.injEq]
  refine ⟨trivial, by ring, trivial, ?_, by ring⟩
  rw [div_div]

/-- Pure path-level chain consistency for `ClosedBlockInfo` lists. -/
def ChainValid (m : ℕ) (hm : 2 ≤ m) (Λ : ℝ) : ℝ → List ClosedBlockInfo → Prop
  | _, [] => True
  | P, b :: rest =>
    b.lo < b.hi ∧ b.hi ≤ m ∧
    0 < P ∧ P ≤ 1 ∧
    b.cumMuBefore = P ∧
    1 ≤ b.lam1 ∧
    b.lamR = b.lam1 / P ∧
    1 ≤ b.lamR ∧
    b.gam1 = (8 * (m : ℝ) * (2 + ((b.hi - b.lo : ℕ) : ℝ)) / fDepth (b.hi - b.lo) b.lamR) / P ∧
    4 * ((b.hi - b.lo : ℕ) : ℝ) * designTol m hm Λ * b.lamR ≤ fDepth (b.hi - b.lo) b.lamR ∧
    ((b.hi - b.lo : ℕ) : ℝ) * designTol m hm Λ ≤ 1 / (m : ℝ) ∧
    (8 * (m : ℝ) ^ 2 * (2 + ((b.hi - b.lo : ℕ) : ℝ)) * Λ ^ 2) /
      (fDepth (b.hi - b.lo) b.lamR * P) ≤ (b.threshAEnd : ℝ) ∧
    b.lam1 = ((b.hi - b.lo : ℕ) : ℝ) * Λ ^ 2 * b.curProdEnd ∧
    ChainValid m hm Λ (P * (fDepth (b.hi - b.lo) b.lamR / (3 * b.lamR))) rest

/-- Final cumulative `μ` after executing a `ClosedBlockInfo` chain starting at `P`. -/
noncomputable def chainEndMu : ℝ → List ClosedBlockInfo → ℝ
  | P, [] => P
  | P, b :: rest => chainEndMu (P * (fDepth (b.hi - b.lo) b.lamR / (3 * b.lamR))) rest

lemma chainValid_append_single {m : ℕ} {hm : 2 ≤ m} {Λ : ℝ} :
    ∀ {P : ℝ} {l : List ClosedBlockInfo} {b : ClosedBlockInfo},
      ChainValid m hm Λ P l →
      ChainValid m hm Λ (chainEndMu P l) [b] →
      ChainValid m hm Λ P (l ++ [b]) ∧
      chainEndMu P (l ++ [b]) =
        chainEndMu P l * (fDepth (b.hi - b.lo) b.lamR / (3 * b.lamR))
  | P, [], b, _, hb => ⟨hb, rfl⟩
  | P, x :: xs, b, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hrest⟩, hb => by
    obtain ⟨hcv, hend⟩ := chainValid_append_single hrest hb
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcv⟩, hend⟩

lemma node_single_chainValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {u : List Bool} (hu : u.length < m) :
    let st := pathState m Λ u
    let j := u.length
    let blk : ClosedBlockInfo :=
      ⟨st.start, j + 1, curLam1 Λ st j, curLamR Λ st j, curGam1 m Λ st j,
        st.curProd, st.cumMu, threshAOf m Λ st j⟩
    ChainValid m hm Λ st.cumMu [blk] := by
  obtain ⟨hstart, hprod, hmu0, hmu1⟩ := pathState_inv hm hΛ u
  set st := pathState m Λ u
  set j := u.length
  have hk : 1 ≤ j + 1 - st.start := by omega
  have hkm : j + 1 - st.start ≤ m := by omega
  have hkR : (1 : ℝ) ≤ ((j + 1 - st.start : ℕ) : ℝ) := by exact_mod_cast hk
  have hkmR : ((j + 1 - st.start : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hlam1 : 1 ≤ curLam1 Λ st j := by
    unfold curLam1
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hkR (one_le_pow₀ hΛ)) hprod
  have hlamR : 1 ≤ curLamR Λ st j := curLamR_ge_one hm hΛ u
  have htol_node := designTol_le_node hm Λ hu
  have htol_sq := designTol_le_inv_sq hm Λ
  have hgap := threshAOf_ge_gap hm hΛ u
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [ChainValid]
  refine ⟨by omega, by omega, hmu0, hmu1, rfl, hlam1, rfl, hlamR, rfl, ?_, ?_, ?_, rfl, trivial⟩
  · have h1 : 4 * (m : ℝ) * designTol m hm Λ * curLamR Λ st j ≤ curF Λ st j := by
      unfold nodeDepthTol at htol_node
      have hden : 0 < 4 * (m : ℝ) * curLamR Λ st j := by positivity
      have := (le_div_iff₀ hden).mp htol_node
      linarith
    have htol0 : 0 ≤ designTol m hm Λ := (designTol_pos hm hΛ).le
    calc 4 * ((j + 1 - st.start : ℕ) : ℝ) * designTol m hm Λ * curLamR Λ st j
        ≤ 4 * (m : ℝ) * designTol m hm Λ * curLamR Λ st j := by
          have : 0 ≤ 4 * designTol m hm Λ * curLamR Λ st j := by positivity
          nlinarith
      _ ≤ curF Λ st j := h1
  · calc ((j + 1 - st.start : ℕ) : ℝ) * designTol m hm Λ
        ≤ (m : ℝ) * (1 / ((m : ℝ) ^ 2)) :=
          mul_le_mul hkmR htol_sq (designTol_pos hm hΛ).le hm_pos.le
      _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
  · exact hgap

lemma pathState_chainValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {u : List Bool}, u.length < m →
      ChainValid m hm Λ 1 (pathState m Λ u).closed ∧
      chainEndMu 1 (pathState m Λ u).closed = (pathState m Λ u).cumMu
  | [], _ => ⟨trivial, rfl⟩
  | b :: u, hu => by
    have hulen : u.length < m := by simp only [List.length_cons] at hu; omega
    obtain ⟨hcv, hend⟩ := pathState_chainValid hm hΛ hulen
    cases b
    · simpa [pathState] using ⟨hcv, hend⟩
    · simp only [pathState, ↓reduceIte]
      have hsingle := node_single_chainValid hm hΛ hulen
      dsimp only at hsingle
      have hsingle' : ChainValid m hm Λ (chainEndMu 1 (pathState m Λ u).closed)
          [⟨(pathState m Λ u).start, u.length + 1,
            curLam1 Λ (pathState m Λ u) u.length,
            curLamR Λ (pathState m Λ u) u.length,
            curGam1 m Λ (pathState m Λ u) u.length,
            (pathState m Λ u).curProd,
            (pathState m Λ u).cumMu,
            threshAOf m Λ (pathState m Λ u) u.length⟩] := by
        rw [hend]; exact hsingle
      obtain ⟨hcv', hend'⟩ := chainValid_append_single hcv hsingle'
      refine ⟨hcv', ?_⟩
      rw [hend', hend]; rfl

lemma leafBlocks_chainValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {C : List Bool} (hC : C.length = m - 1) :
    ChainValid m hm Λ 1 (leafBlocks m Λ C) := by
  have hClt : C.length < m := by omega
  obtain ⟨hcv, hend⟩ := pathState_chainValid hm hΛ hClt
  have hsingle := node_single_chainValid hm hΛ hClt
  dsimp only at hsingle
  have hlen_eq : C.length = m - 1 := hC
  have hm1 : m - 1 + 1 = m := by omega
  have hsingle' : ChainValid m hm Λ (chainEndMu 1 (pathState m Λ C).closed)
      [⟨(pathState m Λ C).start, m,
        curLam1 Λ (pathState m Λ C) (m - 1),
        curLamR Λ (pathState m Λ C) (m - 1),
        curGam1 m Λ (pathState m Λ C) (m - 1),
        (pathState m Λ C).curProd,
        (pathState m Λ C).cumMu,
        threshAOf m Λ (pathState m Λ C) (m - 1)⟩] := by
    rw [hend]
    simpa only [hlen_eq, hm1] using hsingle
  exact (chainValid_append_single hcv hsingle').1

private lemma contigIntervals_le {a b : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, ContigIntervals a b l → a ≤ b
  | [], h => le_of_eq h
  | (_, hi) :: rest, ⟨hlo, hlt, hrest⟩ => by
    rw [hlo]; exact le_trans (le_of_lt hlt) (contigIntervals_le hrest)

/-- Tail outer radius bound for any suffix of `leafBlocks`: `tailOuterRad ≤ √m * Λ * h_K(a)`. -/
lemma tailOuterRad_leafSuffix_le {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (K : CompactConvex m) :
    ∀ {a : ℕ} (ha : a < m) (rs : List ClosedBlockInfo),
      ContigIntervals a m (rs.map fun b => (b.lo, b.hi)) →
      tailOuterRad (rs.map (blockSpecOfInfo Λ K)) ≤
        Real.sqrt m * Λ * sortedHalfWidth K ⟨a, ha⟩ := by
  intro a ha rs hcontig
  have hsq : tailOuterRadSq (rs.map (blockSpecOfInfo Λ K)) ≤
      ((m - a : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 := by
    induction rs generalizing a with
    | nil =>
      simp only [List.map_nil, tailOuterRadSq, List.sum_nil]
      positivity
    | cons b rest ih =>
      simp only [List.map_cons] at hcontig ⊢
      rcases hcontig with ⟨rfl, hlt, hrest⟩
      simp only [tailOuterRadSq, List.map_cons, List.sum_cons]
      have hhi_le : b.hi ≤ m := contigIntervals_le hrest
      have hhead : (blockSpecOfInfo Λ K b).R ^ 2 =
          ((b.hi - b.lo : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 := by
        unfold blockSpecOfInfo
        simp only [dif_pos ha]
        rw [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hhead]
      by_cases hhm : b.hi < m
      · have hrest_le := ih hhm hrest
        have hanti : sortedHalfWidth K ⟨b.hi, hhm⟩ ≤ sortedHalfWidth K ⟨b.lo, ha⟩ :=
          sortedHalfWidth_antitone K (by show b.lo ≤ b.hi; omega)
        have hsq_le : (Λ * sortedHalfWidth K ⟨b.hi, hhm⟩) ^ 2 ≤
            (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 := by
          apply pow_le_pow_left₀ (mul_nonneg (by linarith) (sortedHalfWidth_nonneg K _))
          exact mul_le_mul_of_nonneg_left hanti (by linarith)
        have hrest_le2 : tailOuterRadSq (rest.map (blockSpecOfInfo Λ K)) ≤
            ((m - b.hi : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 :=
          le_trans hrest_le (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))
        have hcard : ((b.hi - b.lo : ℕ) : ℝ) + ((m - b.hi : ℕ) : ℝ) = ((m - b.lo : ℕ) : ℝ) := by
          have : (b.hi - b.lo) + (m - b.hi) = m - b.lo := by omega
          exact_mod_cast this
        calc ((b.hi - b.lo : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 +
              tailOuterRadSq (rest.map (blockSpecOfInfo Λ K))
            ≤ ((b.hi - b.lo : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 +
              ((m - b.hi : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 :=
              add_le_add_left hrest_le2 _
          _ = (((b.hi - b.lo : ℕ) : ℝ) + ((m - b.hi : ℕ) : ℝ)) *
                (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 := by ring
          _ = ((m - b.lo : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, ha⟩) ^ 2 := by rw [hcard]
      · have hbm : b.hi = m := by omega
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b' rs' =>
            simp only [List.map_cons] at hrest
            rcases hrest with ⟨h1, h2, h3⟩
            have hb'_le : b'.hi ≤ m := contigIntervals_le h3
            omega
        subst hrest_nil
        simp only [List.map_nil, tailOuterRadSq, List.sum_nil, add_zero, hbm, le_refl]
  unfold tailOuterRad
  have hle_m : ((m - a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m a
  have hsq2 : tailOuterRadSq (rs.map (blockSpecOfInfo Λ K)) ≤
      (Real.sqrt m * Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 := by
    calc tailOuterRadSq (rs.map (blockSpecOfInfo Λ K))
        ≤ ((m - a : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 := hsq
      _ ≤ (m : ℝ) * (Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 :=
          mul_le_mul_of_nonneg_right hle_m (sq_nonneg _)
      _ = (Real.sqrt m) ^ 2 * (Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      _ = (Real.sqrt m * Λ * sortedHalfWidth K ⟨a, ha⟩) ^ 2 := by ring
  rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) (by linarith))
    (sortedHalfWidth_nonneg K _))]
  exact Real.sqrt_le_sqrt hsq2

/-- Inductive helper converting `ChainValid` + per-block ratio/cut bounds to `AdmissibleSpecs`. -/
private lemma admissibleSpecs_of_chainValid {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (K : CompactConvex m) :
    ∀ {P : ℝ} {a : ℕ} (rs : List ClosedBlockInfo),
      ContigIntervals a m (rs.map fun b => (b.lo, b.hi)) →
      ChainValid m hm Λ P rs →
      (∀ b ∈ rs, ∀ (hlo : b.lo < m) (hhi : b.hi - 1 < m),
        sortedHalfWidth K ⟨b.lo, hlo⟩ ≤ b.curProdEnd * sortedHalfWidth K ⟨b.hi - 1, hhi⟩) →
      (∀ b ∈ rs, ∀ (hhi : b.hi < m),
        sortedHalfWidth K ⟨b.hi, hhi⟩ = 0 ∨
          (b.threshAEnd : ℝ) * sortedHalfWidth K ⟨b.hi, hhi⟩ <
            sortedHalfWidth K ⟨b.hi - 1, by omega⟩) →
      AdmissibleSpecs m (designTol m hm Λ) (inheritSpecs P (rs.map (blockSpecOfInfo Λ K)))
  | _, _, [], _, _, _, _ => trivial
  | P, a, b :: rest, hcontig,
      ⟨hlt, hhi_le, hP0, hP1, _, hlam1, hlamR_eq, hlamR1, hgam1_eq, hη_depth, hη_m, hgapA,
        hlam1_eq, hcv_rest⟩,
      hrat, hcut => by
    simp only [List.map_cons] at hcontig ⊢
    rcases hcontig with ⟨rfl, _, hrest_contig⟩
    have hlo_lt : b.lo < m := by omega
    have hhi1_lt : b.hi - 1 < m := by omega
    set k : ℕ := b.hi - b.lo
    have hk : 1 ≤ k := by omega
    have hcard : (rankBlock K (b.lo, b.hi)).card = k := rankBlock_card K (le_of_lt hlt) hhi_le
    have hΛ_pos : 0 < Λ := by linarith
    have hhi_nn : 0 ≤ sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ := sortedHalfWidth_nonneg K _
    have hlo_nn : 0 ≤ sortedHalfWidth K ⟨b.lo, hlo_lt⟩ := sortedHalfWidth_nonneg K _
    have hanti : sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ ≤ sortedHalfWidth K ⟨b.lo, hlo_lt⟩ :=
      sortedHalfWidth_antitone K (by show b.lo ≤ b.hi - 1; omega)
    have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    have hrt_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (k : ℝ) := Real.sqrt_sq (Nat.cast_nonneg k)
    have hrtm : Real.sqrt m ≤ (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      calc Real.sqrt m ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (m : ℝ) := Real.sqrt_sq (Nat.cast_nonneg m)
    rw [show inheritSpecs P (blockSpecOfInfo Λ K b :: rest.map (blockSpecOfInfo Λ K)) =
        ⟨(blockSpecOfInfo Λ K b).B, P * (blockSpecOfInfo Λ K b).r, (blockSpecOfInfo Λ K b).R,
          (blockSpecOfInfo Λ K b).Λ / P, P * (blockSpecOfInfo Λ K b).γ⟩ ::
        inheritSpecs P (rest.map (blockSpecOfInfo Λ K)) from rfl]
    refine admissibleSpecs_cons_of_tail ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [blockSpecOfInfo, hcard] using hk
    · simpa [blockSpecOfInfo, ← hlamR_eq] using hlamR1
    · simp only [blockSpecOfInfo, dif_pos hhi1_lt]; positivity
    · -- `P * (h(hi-1) / Λ) ≤ √k * Λ * h(lo)`
      simp only [blockSpecOfInfo, dif_pos hhi1_lt, dif_pos hlo_lt]
      calc P * (sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ)
          ≤ 1 * (sortedHalfWidth K ⟨b.lo, hlo_lt⟩ / 1) :=
            mul_le_mul hP1 (div_le_div₀ hlo_nn hanti zero_lt_one hΛ) (by positivity) zero_le_one
        _ = 1 * sortedHalfWidth K ⟨b.lo, hlo_lt⟩ := by ring
        _ ≤ (Real.sqrt (k : ℝ) * Λ) * sortedHalfWidth K ⟨b.lo, hlo_lt⟩ :=
            mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hrt_ge1 hΛ) hlo_nn
        _ = Real.sqrt (k : ℝ) * Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩ := by ring
    · -- `√k * Λ * h(lo) ≤ b.lamR * (P * (h(hi-1) / Λ))`
      simp only [blockSpecOfInfo, dif_pos hhi1_lt, dif_pos hlo_lt, ← hlamR_eq]
      have hrat_b := hrat b (List.mem_cons_self b rest) hlo_lt hhi1_lt
      have hlamP : b.lamR * P = b.lam1 := by rw [hlamR_eq, div_mul_cancel₀ _ hP0.ne']
      calc Real.sqrt (k : ℝ) * Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩
          ≤ (k : ℝ) * Λ * (b.curProdEnd * sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩) := by
            have h1 : Real.sqrt (k : ℝ) * Λ ≤ (k : ℝ) * Λ :=
              mul_le_mul_of_nonneg_right hrt_le_k hΛ_pos.le
            exact mul_le_mul h1 hrat_b hlo_nn (by positivity)
        _ = ((k : ℝ) * Λ ^ 2 * b.curProdEnd) * (sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ) := by
            field_simp [hΛ_pos.ne']; ring
        _ = b.lam1 * (sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ) := by rw [← hlam1_eq]
        _ = b.lamR * (P * (sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ)) := by
            rw [← mul_assoc, hlamP]
    · -- `P * b.gam1 * tailOuterRad (inheritSpecs P rest) ≤ P * (h(hi-1) / Λ)`
      simp only [blockSpecOfInfo, dif_pos hhi1_lt, tailOuterRad_inheritSpecs]
      by_cases hhm : b.hi < m
      · have htail_le := tailOuterRad_leafSuffix_le hΛ K hhm rest hrest_contig
        rcases hcut b (List.mem_cons_self b rest) hhm with hzero | hA_lt
        · rw [hzero, mul_zero] at htail_le
          have htail0 : tailOuterRad (rest.map (blockSpecOfInfo Λ K)) = 0 :=
            le_antisymm htail_le (tailOuterRad_nonneg _)
          rw [htail0, mul_zero]; positivity
        · have hf0 : 0 < fDepth k b.lamR := fDepth_pos hk hlamR1
          have hPgam : P * b.gam1 = 8 * (m : ℝ) * (2 + (k : ℝ)) / fDepth k b.lamR := by
            rw [hgam1_eq, mul_div_cancel₀ _ hP0.ne']
          rw [hPgam]
          have hhi_b_nn : 0 ≤ sortedHalfWidth K ⟨b.hi, hhm⟩ := sortedHalfWidth_nonneg K _
          calc (8 * (m : ℝ) * (2 + (k : ℝ)) / fDepth k b.lamR) *
                tailOuterRad (rest.map (blockSpecOfInfo Λ K))
              ≤ (8 * (m : ℝ) * (2 + (k : ℝ)) / fDepth k b.lamR) *
                  (Real.sqrt m * Λ * sortedHalfWidth K ⟨b.hi, hhm⟩) :=
                mul_le_mul_of_nonneg_left htail_le (by positivity)
            _ ≤ (8 * (m : ℝ) * (2 + (k : ℝ)) / fDepth k b.lamR) *
                  ((m : ℝ) * Λ * sortedHalfWidth K ⟨b.hi, hhm⟩) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrtm hΛ_pos.le) hhi_b_nn
            _ = (P / Λ) * (((8 * (m : ℝ) ^ 2 * (2 + (k : ℝ)) * Λ ^ 2) /
                  (fDepth k b.lamR * P)) * sortedHalfWidth K ⟨b.hi, hhm⟩) := by
                field_simp [hf0.ne', hP0.ne', hΛ_pos.ne']; ring
            _ ≤ (P / Λ) * ((b.threshAEnd : ℝ) * sortedHalfWidth K ⟨b.hi, hhm⟩) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgapA hhi_b_nn) (by positivity)
            _ ≤ (P / Λ) * sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ :=
                mul_le_mul_of_nonneg_left hA_lt.le (by positivity)
            _ = P * (sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ) := by ring
      · have hbm : b.hi = m := by omega
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b' rs' =>
            simp only [List.map_cons] at hrest_contig
            rcases hrest_contig with ⟨h1, h2, h3⟩
            have hb'_le : b'.hi ≤ m := contigIntervals_le h3
            omega
        subst hrest_nil
        simp only [List.map_nil, tailOuterRad, tailOuterRadSq, List.sum_nil, Real.sqrt_zero, mul_zero]
        positivity
    · simpa only [blockSpecOfInfo, hcard, ← hlamR_eq] using hη_depth
    · simpa only [blockSpecOfInfo, hcard] using hη_m
    · -- `8 * m * (2 + c_k) / fDepth k b.lamR ≤ P * b.gam1`
      simp only [blockSpecOfInfo, hcard, ← hlamR_eq]
      rw [hgam1_eq, mul_div_cancel₀ _ hP0.ne']
      have hf0 : 0 < fDepth k b.lamR := fDepth_pos hk hlamR1
      apply div_le_div_of_nonneg_right _ hf0.le
      have hcs : steinerConst k ≤ (k : ℝ) := le_trans (steinerConst_le_sqrt k) hrt_le_k
      exact mul_le_mul_of_nonneg_left (by linarith [hcs]) (by positivity)
    · -- Recursive `AdmissibleSpecs` on `rest`
      have hB_card : (blockSpecOfInfo Λ K b).B.card = k := hcard
      have hΛ_val : (blockSpecOfInfo Λ K b).Λ / P = b.lamR := hlamR_eq.symm
      rw [hB_card, hΛ_val, inheritSpecs_inheritSpecs]
      exact admissibleSpecs_of_chainValid hm hΛ K rest hrest_contig hcv_rest
        (fun b' hb' => hrat b' (List.mem_cons_of_mem b hb'))
        (fun b' hb' => hcut b' (List.mem_cons_of_mem b hb'))

/-- **Every leaf `C` satisfying `PaddedValid Λ C K` for `K ∈ 𝒦_box(Λ)` yields an admissible
Theorem 9.5 multi-level specification `specsOfLeaf Λ C K`.** -/
theorem leaf_admissible_and_inMultiLevel {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {C : List Bool} (hC : C.length = m - 1) {K : CompactConvex m}
    (hKbox : InBoxClass m Λ K) (hval : PaddedValid Λ C K) :
    AdmissibleSpecs m (designTol m hm Λ) (specsOfLeaf Λ C K) ∧
    InMultiLevel Finset.univ (specsOfLeaf Λ C K) K := by
  have hClt : C.length < m := by omega
  have hcontig_iv : ContigIntervals 0 m (leafIntervals m C) := leafIntervals_contig hClt
  have hcontig_lb : ContigIntervals 0 m ((leafBlocks m Λ C).map fun b => (b.lo, b.hi)) := by
    have heq : ((leafBlocks m Λ C).map fun b => (b.lo, b.hi)) = leafIntervals m C := by
      unfold leafBlocks leafIntervals
      rw [List.map_append, List.map_singleton, (pathState_parsePath m Λ C).1,
        (pathState_parsePath m Λ C).2]
    rwa [heq]
  have hclosed := closedBlocks_valid_of_paddedValid hm hΛ hClt hval
  have hcur_rat := curBlock_ratio_of_paddedValid hm hΛ hClt hval
  have hcv := leafBlocks_chainValid hm hΛ hC
  have hadm1 : AdmissibleSpecs m (designTol m hm Λ)
      (inheritSpecs 1 ((leafBlocks m Λ C).map (blockSpecOfInfo Λ K))) := by
    refine admissibleSpecs_of_chainValid hm hΛ K (leafBlocks m Λ C) hcontig_lb hcv ?_ ?_
    · intro b hb hlo hhi
      unfold leafBlocks at hb
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hmem | rfl
      · exact (hclosed b hmem).2.2.1 hlo hhi
      · dsimp only
        have hlen_eq : C.length = m - 1 := hC
        simpa only [hlen_eq] using hcur_rat
    · intro b hb hhi
      unfold leafBlocks at hb
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with hmem | rfl
      · exact (hclosed b hmem).2.2.2 hhi
      · exact absurd hhi (lt_irrefl m)
  have hinh1 : inheritSpecs 1 (specsOfLeaf Λ C K) = specsOfLeaf Λ C K := by
    unfold inheritSpecs specsOfLeaf
    simp only [one_mul, div_one]
    exact List.map_id _
  have hadm : AdmissibleSpecs m (designTol m hm Λ) (specsOfLeaf Λ C K) := by
    rwa [← hinh1]
  refine ⟨hadm, ?_⟩
  rcases hKbox with ⟨a, r_box, R_box, hrR, hin_box, hout_box⟩
  refine ⟨by rw [specsOfLeaf_blocks]; exact rankBlock_partition_univ K hcontig_iv,
    a, a, fun _ _ j hj => absurd (Finset.mem_univ j) hj, ?_, ?_⟩
  · -- Outer Euclidean ball on each block
    intro x hx s hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, hlt, hhi_le⟩ := contigIntervals_bounds hcontig_lb (b.lo, b.hi)
      (List.mem_map_of_mem (fun b => (b.lo, b.hi)) hb)
    have hlo_lt : b.lo < m := by omega
    unfold blockSpecOfInfo
    simp only [dif_pos hlo_lt]
    have hcard : (rankBlock K (b.lo, b.hi)).card = b.hi - b.lo :=
      rankBlock_card K (le_of_lt hlt) hhi_le
    have hsq : eucNormSq (projVec (rankBlock K (b.lo, b.hi)) (x - a)) ≤
        (Real.sqrt ((b.hi - b.lo : ℕ) : ℝ) * Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩) ^ 2 := by
      rw [eucNormSq_projVec]
      calc ∑ i ∈ rankBlock K (b.lo, b.hi), (x i - a i) ^ 2
          ≤ ∑ _i ∈ rankBlock K (b.lo, b.hi), (Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hxi : |x i - a i| ≤ R_box i := hout_box hx i
            have hhb := inBoxClass_halfWidth_bounds hrR hin_box hout_box i
            have hRi : R_box i ≤ Λ * halfWidth K i := le_trans (hrR i).2.2
              (mul_le_mul_of_nonneg_left hhb.1 (by linarith))
            have hhi_le_lo : halfWidth K i ≤ sortedHalfWidth K ⟨b.lo, hlo_lt⟩ := by
              have hmem := (rankBlock_mem_iff K (b.lo, b.hi) i).mp hi
              have h := sortedHalfWidth_antitone K (show (⟨b.lo, hlo_lt⟩ : Fin m) ≤ (sortedOrder K).symm i from hmem.1)
              simpa [sortedHalfWidth] using h
            have hbound : |x i - a i| ≤ Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩ :=
              le_trans hxi (le_trans hRi (mul_le_mul_of_nonneg_left hhi_le_lo (by linarith)))
            rw [← sq_abs (x i - a i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
        _ = ((b.hi - b.lo : ℕ) : ℝ) * (Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩) ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (Real.sqrt ((b.hi - b.lo : ℕ) : ℝ)) ^ 2 * (Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ = (Real.sqrt ((b.hi - b.lo : ℕ) : ℝ) * Λ * sortedHalfWidth K ⟨b.lo, hlo_lt⟩) ^ 2 := by ring
    rw [eucNorm, ← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
      (sortedHalfWidth_nonneg K _))]
    exact Real.sqrt_le_sqrt hsq
  · -- Inner Euclidean ball on each block implies box membership
    intro x _ hx_blocks
    apply hin_box
    intro i
    have hpart := rankBlock_partition_univ K hcontig_iv
    rw [← specsOfLeaf_blocks Λ C K] at hpart
    obtain ⟨B, hB_mem, hiB⟩ := blockPartition_mem_exists hpart i (Finset.mem_univ i)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hB_mem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, hlt, hhi_le⟩ := contigIntervals_bounds hcontig_lb (b.lo, b.hi)
      (List.mem_map_of_mem (fun b => (b.lo, b.hi)) hb)
    have hhi1_lt : b.hi - 1 < m := by omega
    have hle_s := hx_blocks (blockSpecOfInfo Λ K b) (List.mem_map_of_mem _ hb)
    unfold blockSpecOfInfo at hle_s
    simp only [dif_pos hhi1_lt] at hle_s
    have hmem_rank := (rankBlock_mem_iff K (b.lo, b.hi) i).mp hiB
    have hcoord : |x i - a i| ≤ eucNorm (projVec (rankBlock K (b.lo, b.hi)) (x - a)) := by
      set B := rankBlock K (b.lo, b.hi)
      let j : Fin B.card := (B.orderIsoOfFin rfl).symm ⟨i, hiB⟩
      have hj : B.orderEmbOfFin rfl j = i := by
        change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hiB⟩)).val = i; simp
      have h1 := abs_apply_le_eucNorm (projVec B (x - a)) j
      simpa [projVec, hj] using h1
    have hanti : sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ ≤ halfWidth K i := by
      have hr : (sortedOrder K).symm i ≤ ⟨b.hi - 1, hhi1_lt⟩ := by
        show ((sortedOrder K).symm i).val ≤ b.hi - 1; omega
      have h := sortedHalfWidth_antitone K hr
      simpa [sortedHalfWidth] using h
    have hhb := inBoxClass_halfWidth_bounds hrR hin_box hout_box i
    have hΛ_pos : 0 < Λ := by linarith
    calc |x i - a i|
        ≤ eucNorm (projVec (rankBlock K (b.lo, b.hi)) (x - a)) := hcoord
      _ ≤ sortedHalfWidth K ⟨b.hi - 1, hhi1_lt⟩ / Λ := hle_s
      _ ≤ halfWidth K i / Λ := div_le_div_of_nonneg_right hanti hΛ_pos.le
      _ ≤ R_box i / Λ := div_le_div_of_nonneg_right hhb.2 hΛ_pos.le
      _ ≤ (Λ * r_box i) / Λ := div_le_div_of_nonneg_right (hrR i).2.2 hΛ_pos.le
      _ = r_box i := by field_simp [hΛ_pos.ne']

/-- **Theorem 4(i) / Theorem 11.1(i) (Membership on all of `𝒦_box(Λ)`):**
For every `m ≥ 2`, `Λ ≥ 1`, and `K ∈ 𝒦_box(Λ)` (including arbitrary ties and degenerate
zero-width profiles), `frameAlignedSelector m hm Λ hΛ K ∈ K.carrier`. -/
theorem theorem_4_frame_aligned_mem {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K : CompactConvex m} (hK : InBoxClass m Λ K) :
    frameAlignedSelector m hm Λ hΛ K ∈ K.carrier := by
  unfold frameAlignedSelector
  refine PolynomialCore.adaptive_decision_tree_mem (cutWeight m hm Λ) (leafSelector m hm Λ hΛ)
    K.carrier K.convex K (fun u => cutWeight_bounds hm Λ u K) (m - 1) [] ?_
  intro C hreach
  obtain ⟨hval, hlen⟩ := leafReachable_paddedValid hm hΛ K (m - 1) [] C trivial hreach
  simp only [List.length_nil, zero_add] at hlen
  obtain ⟨hadm, hmulti⟩ := leaf_admissible_and_inMultiLevel hm hΛ hlen hK hval
  unfold leafSelector
  rw [← specsOfLeaf_blocks Λ C K]
  exact fixedFlagSelector_mem (chosenDesign m hm Λ hΛ) hadm hmulti

end MembershipAndLeafAdmissibility

section PrefixAndSubprojection

/-- Coordinate sub-projection version of **Lemma H.1** (`steinerPoint_proj_discrepancy`):
for `E ⊆ B`, `‖P_E (st(π_B J)) - st(π_E J)‖_2 ≤ c_{|B|} * R_F`. -/
theorem steinerPoint_projCC_sub_discrepancy {m : ℕ} {E B : Finset (Fin m)} (hEB : E ⊆ B)
    (J : CompactConvex m) (z : Fin m → ℝ) {R_F : ℝ} (hRF : 0 ≤ R_F)
    (hcirc : ∀ x ∈ J.carrier, eucNorm (projVec (B \ E) (x - z)) ≤ R_F) :
    eucNorm (projVec E (liftVec B (steinerPoint (projCC B J)) 0) -
      steinerPoint (projCC E J)) ≤ steinerConst B.card * R_F := by
  classical
  let E_sub : Finset (Fin B.card) := Finset.univ.filter fun j => B.orderEmbOfFin rfl j ∈ E
  have hE_card : E_sub.card = E.card := by
    refine Finset.card_bij (fun j _ => B.orderEmbOfFin rfl j) ?_ ?_ ?_
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact (B.orderEmbOfFin rfl).injective h
    · intro i hi
      have hiB : i ∈ B := hEB hi
      let j : Fin B.card := (B.orderIsoOfFin rfl).symm ⟨i, hiB⟩
      have hj : B.orderEmbOfFin rfl j = i := by
        change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hiB⟩)).val = i; simp
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm ▸ hi⟩, hj⟩
  have hcast_id : ∀ x : Fin E_sub.card, Fin.cast hE_card.symm (Fin.cast hE_card x) = x :=
    fun _ => Fin.ext rfl
  have hcast_id' : ∀ s : Fin E.card, Fin.cast hE_card (Fin.cast hE_card.symm s) = s :=
    fun _ => Fin.ext rfl
  -- The composed order embedding `Fin E_sub.card ↪o Fin m` equals `E.orderEmbOfFin rfl` via `Fin.cast`
  have hemb_eq : ∀ r : Fin E_sub.card,
      B.orderEmbOfFin rfl (E_sub.orderEmbOfFin rfl r) = E.orderEmbOfFin rfl (Fin.cast hE_card r) := by
    let f1 : Fin E.card ↪o Fin m :=
      ((Fin.castOrderIso hE_card.symm).toOrderEmbedding.trans
        (E_sub.orderEmbOfFin rfl)).trans (B.orderEmbOfFin rfl)
    have hrange : ∀ r : Fin E.card, f1 r ∈ E := by
      intro r
      change B.orderEmbOfFin rfl (E_sub.orderEmbOfFin rfl (Fin.cast hE_card.symm r)) ∈ E
      have hmem := Finset.orderEmbOfFin_mem E_sub rfl (Fin.cast hE_card.symm r)
      exact (Finset.mem_filter.mp hmem).2
    have huniq := Finset.orderEmbOfFin_unique (s := E) rfl (f := f1) hrange f1.strictMono
    intro r
    have h1 := congrFun huniq (Fin.cast hE_card r)
    change B.orderEmbOfFin rfl (E_sub.orderEmbOfFin rfl (Fin.cast hE_card.symm (Fin.cast hE_card r))) =
      E.orderEmbOfFin rfl (Fin.cast hE_card r) at h1
    rwa [hcast_id r] at h1
  have hcirc_sub : ∀ y ∈ (projCC B J).carrier, eucNorm (projVec E_subᶜ (y - projVec B z)) ≤ R_F := by
    rintro _ ⟨x, hx, rfl⟩
    have hsq_eq : eucNormSq (projVec E_subᶜ (projVec B x - projVec B z)) =
        eucNormSq (projVec (B \ E) (x - z)) := by
      rw [eucNormSq_projVec, eucNormSq_projVec]
      refine Finset.sum_nbij (fun j => B.orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjB : B.orderEmbOfFin rfl j ∈ B := Finset.orderEmbOfFin_mem B rfl j
        have hjnot : B.orderEmbOfFin rfl j ∉ E := by
          have := Finset.mem_compl.mp hj
          simpa [E_sub] using this
        exact Finset.mem_sdiff.mpr ⟨hjB, hjnot⟩
      · intro j₁ _ j₂ _ h; exact (B.orderEmbOfFin rfl).injective h
      · intro i hi
        obtain ⟨hiB, hiE⟩ := Finset.mem_sdiff.mp hi
        let j : Fin B.card := (B.orderIsoOfFin rfl).symm ⟨i, hiB⟩
        have hj : B.orderEmbOfFin rfl j = i := by
          change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hiB⟩)).val = i; simp
        refine ⟨j, Finset.mem_compl.mpr ?_, hj⟩
        simp [E_sub, hj, hiE]
      · intro j _; rfl
    unfold eucNorm
    rw [hsq_eq]
    exact hcirc x hx
  have hdisc := steinerPoint_proj_discrepancy (projCC B J) E_sub (projVec B z) hRF hcirc_sub
  -- Show `eucNorm (projVec E (liftVec B (st (projCC B J)) 0) - st (projCC E J))` equals LHS of `hdisc`
  have hproj_eq : ∀ y : Fin B.card → ℝ, ∀ r : Fin E_sub.card,
      projVec E_sub y r = projVec E (liftVec B y 0) (Fin.cast hE_card r) := by
    intro y r
    simp only [projVec]
    rw [← hemb_eq r]
    exact (congrFun (projVec_liftVec B y 0) (E_sub.orderEmbOfFin rfl r)).symm
  have hsupp_cast : ∀ u : Fin E_sub.card → ℝ,
      supp (projCC E_sub (projCC B J)) u = supp (projCC E J) (fun s => u (Fin.cast hE_card.symm s)) := by
    intro u
    unfold supp
    congr 1; ext t
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨projVec E x, ⟨x, hx, rfl⟩, ?_⟩
      unfold dot
      refine Finset.sum_nbij (fun s => Fin.cast hE_card.symm s)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using h)
        (fun r _ => ⟨Fin.cast hE_card r, Finset.mem_univ _, by simp⟩) (fun s _ => ?_)
      have h1 := hproj_eq (projVec B x) (Fin.cast hE_card.symm s)
      have hlift : projVec E (liftVec B (projVec B x) 0) = projVec E x := by
        funext s'; simp only [projVec]
        have hm' : E.orderEmbOfFin rfl s' ∈ B := hEB (Finset.orderEmbOfFin_mem E rfl s')
        have := congrFun (liftVec_projVec_self B x) (E.orderEmbOfFin rfl s')
        unfold liftVec at this ⊢
        rw [dif_pos hm'] at this ⊢; exact this
      rw [hlift] at h1
      simpa using congrArg (· * u (Fin.cast hE_card.symm s)) h1.symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨projVec E_sub (projVec B x), ⟨projVec B x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      unfold dot
      refine Finset.sum_nbij (fun r => Fin.cast hE_card r)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using h)
        (fun s _ => ⟨Fin.cast hE_card.symm s, Finset.mem_univ _, by simp⟩) (fun r _ => ?_)
      have h1 := hproj_eq (projVec B x) r
      have hlift : projVec E (liftVec B (projVec B x) 0) = projVec E x := by
        funext s'; simp only [projVec]
        have hm' : E.orderEmbOfFin rfl s' ∈ B := hEB (Finset.orderEmbOfFin_mem E rfl s')
        have := congrFun (liftVec_projVec_self B x) (E.orderEmbOfFin rfl s')
        unfold liftVec at this ⊢
        rw [dif_pos hm'] at this ⊢; exact this
      rw [hlift] at h1
      simpa using congrArg (· * u r) h1
  have hst_cast : ∀ r : Fin E_sub.card,
      steinerPoint (projCC E_sub (projCC B J)) r =
        steinerPoint (projCC E J) (Fin.cast hE_card r) := by
    intro r
    unfold steinerPoint
    let eCast' : Fin E.card ≃ Fin E_sub.card := (Fin.castOrderIso hE_card.symm).toEquiv
    have hmp := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin E_sub.card => stdGauss1) eCast').symm
    have hcomp : (fun g : Fin E_sub.card → ℝ => supp (projCC E_sub (projCC B J)) g * g r) =
        fun g => (fun y : Fin E.card → ℝ => supp (projCC E J) y * y (Fin.cast hE_card r))
          ((MeasurableEquiv.piCongrLeft (fun _ : Fin E_sub.card => ℝ) eCast').symm g) := by
      ext g
      rw [hsupp_cast]
      have harg : (MeasurableEquiv.piCongrLeft (fun _ : Fin E_sub.card => ℝ) eCast').symm g =
          fun s => g (Fin.cast hE_card.symm s) := rfl
      rw [harg]
      dsimp only
      rw [hcast_id r]
    have hf_cont : Continuous (fun y : Fin E.card → ℝ => supp (projCC E J) y * y (Fin.cast hE_card r)) :=
      (continuous_supp _).mul (continuous_apply (Fin.cast hE_card r))
    rw [hcomp]
    exact mp_integral_comp hmp hf_cont.aestronglyMeasurable
  have hnorm_eq : eucNorm (projVec E (liftVec B (steinerPoint (projCC B J)) 0) -
        steinerPoint (projCC E J)) =
      eucNorm (projVec E_sub (steinerPoint (projCC B J)) -
        steinerPoint (projCC E_sub (projCC B J))) := by
    unfold eucNorm; congr 1; unfold eucNormSq
    refine Finset.sum_nbij (fun s => Fin.cast hE_card.symm s)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by simpa using h)
      (fun r _ => ⟨Fin.cast hE_card r, Finset.mem_univ _, hcast_id r⟩) (fun s _ => ?_)
    have h1 := hproj_eq (steinerPoint (projCC B J)) (Fin.cast hE_card.symm s)
    have h2 := hst_cast (Fin.cast hE_card.symm s)
    simp only [Pi.sub_apply, hcast_id' s] at h1 h2 ⊢
    rw [h1, h2]
  rw [hnorm_eq]
  exact hdisc

/-- Shared prefix-cut invariant between `K` and `L` at node `u`:
every completed prefix block `b ∈ (pathState m Λ u).closed` had small perturbation at its cut
(`4 * δ ≤ h_K(b.hi)` and `4 * δ ≤ h_L(b.hi)`) and identical coordinate sets
`rankBlock K (b.lo, b.hi) = rankBlock L (b.lo, b.hi)`. -/
def SmallPrefixCuts {m : ℕ} (Λ δ : ℝ) (u : List Bool) (K L : CompactConvex m) : Prop :=
  ∀ b ∈ (pathState m Λ u).closed,
    (∀ (hhi : b.hi < m), 4 * δ ≤ sortedHalfWidth K ⟨b.hi, hhi⟩ ∧
      4 * δ ≤ sortedHalfWidth L ⟨b.hi, hhi⟩) ∧
    rankBlock K (b.lo, b.hi) = rankBlock L (b.lo, b.hi)

lemma smallPrefixCuts_nil {m : ℕ} (Λ δ : ℝ) (K L : CompactConvex m) :
    SmallPrefixCuts Λ δ [] K L := by
  intro b hb; simp [pathState] at hb

lemma smallPrefixCuts_symm {m : ℕ} {Λ δ : ℝ} {u : List Bool} {K L : CompactConvex m}
    (h : SmallPrefixCuts Λ δ u K L) : SmallPrefixCuts Λ δ u L K := fun b hb =>
  ⟨fun hhi => ⟨((h b hb).1 hhi).2, ((h b hb).1 hhi).1⟩, (h b hb).2.symm⟩

lemma smallPrefixCuts_false {m : ℕ} {Λ δ : ℝ} {u : List Bool} {K L : CompactConvex m}
    (h : SmallPrefixCuts Λ δ u K L) : SmallPrefixCuts Λ δ (false :: u) K L := by
  simpa [SmallPrefixCuts, pathState] using h

lemma smallPrefixCuts_tailSet_eq {m : ℕ} {Λ δ : ℝ} {u : List Bool} {K L : CompactConvex m}
    (hpref : SmallPrefixCuts Λ δ u K L) :
    tailSet K (pathState m Λ u).start = tailSet L (pathState m Λ u).start := by
  have hparse := pathState_parsePath m Λ u
  have hcontig := (parsePath_spec u).2
  rw [← hparse.1, ← hparse.2] at hcontig
  have hK := foldl_sdiff_rankBlock K hcontig
  have hL := foldl_sdiff_rankBlock L hcontig
  rw [tailSet_zero] at hK hL
  have hmap : ((pathState m Λ u).closed.map fun b => (b.lo, b.hi)).map (rankBlock K) =
      ((pathState m Λ u).closed.map fun b => (b.lo, b.hi)).map (rankBlock L) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun b hb => (hpref b hb).2
  rw [← hK, hmap, hL]

lemma smallPrefixCuts_true {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 < δ)
    {u : List Bool} {K L : CompactConvex m} (hu : u.length + 1 < m)
    (hH : EucHausdorffLe K L δ) (hpref : SmallPrefixCuts Λ δ u K L)
    (hsmallK : 4 * δ ≤ sortedHalfWidth K ⟨u.length + 1, hu⟩)
    (hsmallL : 4 * δ ≤ sortedHalfWidth L ⟨u.length + 1, hu⟩)
    (hchiK : 0 < cutWeight m hm Λ u K) :
    SmallPrefixCuts Λ δ (true :: u) K L := by
  intro b hb
  simp only [pathState, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
  rcases hb with hmem | rfl
  · exact hpref b hmem
  · refine ⟨fun _ => ⟨hsmallK, hsmallL⟩, ?_⟩
    have hlo_pos : 0 < sortedHalfWidth K ⟨u.length + 1, hu⟩ := by linarith
    have hA_lt : (threshAOf m Λ (pathState m Λ u) u.length : ℝ) *
        sortedHalfWidth K ⟨u.length + 1, hu⟩ < sortedHalfWidth K ⟨u.length, by omega⟩ := by
      unfold cutWeight at hchiK; rw [dif_pos hu] at hchiK
      by_contra hle; push_neg at hle
      have hz := PolynomialCore.octaveChi_eq_zero_of_le
        (threshAOf m Λ (pathState m Λ u) u.length : ℝ) (threshAOf_pos hm hΛ u) (J_nat m) hlo_pos hle
      linarith
    have hA_ge : (4 : ℝ) ≤ (threshAOf m Λ (pathState m Λ u) u.length : ℝ) := by
      have := threshAOf_ge_48_m_sq hm hΛ u
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hsep : 2 * δ < sortedHalfWidth K ⟨u.length, by omega⟩ -
        sortedHalfWidth K ⟨u.length + 1, hu⟩ := by nlinarith
    have htop_hi : topSet K (u.length + 1) = topSet L (u.length + 1) :=
      topSet_eq_of_cut_sep hH (Nat.succ_pos _) hu (by simpa using hsep)
    have htop_lo : topSet K (pathState m Λ u).start = topSet L (pathState m Λ u).start := by
      have htail := smallPrefixCuts_tailSet_eq hpref
      ext i
      have hi : i ∈ tailSet K (pathState m Λ u).start ↔ i ∈ tailSet L (pathState m Λ u).start := by
        rw [htail]
      simp only [tailSet_eq_compl_topSet, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      tauto
    rw [rankBlock_eq_sdiff_topSet, rankBlock_eq_sdiff_topSet, htop_hi, htop_lo]

/-- Prefix coordinate blocks of `K` at node `u`. -/
noncomputable def prefixBlocks {m : ℕ} (u : List Bool) (K : CompactConvex m) :
    List (Finset (Fin m)) :=
  (parsePath u).1.map (rankBlock K)

/-- Prefix slice `K'_u = sliceBlocks D (prefixBlocks u K) K` at node `u`. -/
noncomputable def prefixSlice {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (u : List Bool) (K : CompactConvex m) : CompactConvex m :=
  sliceBlocks (chosenDesign m hm Λ hΛ) (prefixBlocks u K) K

/-- Every path `C` extending `u` has `(parsePath u).1` as a prefix of `leafIntervals m C`,
with the first block after the prefix starting at `(parsePath u).2` and ending at some `i_C`
with `u.length < i_C ≤ m`. -/
lemma leafIntervals_prefix_split {m : ℕ} (hm : 2 ≤ m) :
    ∀ (rem : ℕ) (u C : List Bool),
      rem + u.length = m - 1 →
      (∀ (_K : CompactConvex m), True) →
      (∃ suffix : List Bool, suffix.length = rem ∧ C = suffix ++ u) →
        ∃ (i_C : ℕ) (tail_ivs : List (ℕ × ℕ)),
          u.length + 1 ≤ i_C ∧ i_C ≤ m ∧
          leafIntervals m C = (parsePath u).1 ++ ((parsePath u).2, i_C) :: tail_ivs := by
  intro rem
  induction rem with
  | zero =>
    intro u C hlen _ ⟨suff, hsuff, hC⟩
    subst hC
    have hs0 : suff = [] := List.eq_nil_of_length_eq_zero hsuff
    subst hs0
    simp only [List.nil_append]
    refine ⟨m, [], by omega, le_rfl, rfl⟩
  | succ rem ih =>
    intro u C hlen _ ⟨suff, hsuff, hC⟩
    cases suff with
    | nil => simp at hsuff
    | cons b rest =>
      have hne : (b :: rest) ≠ [] := List.cons_ne_nil b rest
      obtain ⟨init, last, hsplit⟩ : ∃ init last, b :: rest = init ++ [last] :=
        ⟨(b :: rest).dropLast, (b :: rest).getLast hne, (List.dropLast_append_getLast hne).symm⟩
      have hinit_len : init.length = rem := by
        have := congrArg List.length hsplit
        simp only [List.length_cons, List.length_append, List.length_nil] at this hsuff
        omega
      have hC' : C = init ++ (last :: u) := by rw [hC, hsplit, List.append_assoc]; rfl
      obtain ⟨i_C, tail_ivs, hi1, hi2, hleaf⟩ :=
        ih (last :: u) C (by simp only [List.length_cons]; omega) (fun _ => trivial)
          ⟨init, hinit_len, hC'⟩
      cases last
      · simp only [parsePath, Bool.false_eq_true, ↓reduceIte] at hleaf
        exact ⟨i_C, tail_ivs, by simp only [List.length_cons] at hi1; omega, hi2, hleaf⟩
      · simp only [parsePath, ↓reduceIte, List.append_assoc, List.singleton_append] at hleaf
        exact ⟨u.length + 1, ((u.length + 1, i_C) :: tail_ivs), le_rfl, by omega, hleaf⟩

lemma leafReachable_exists_suffix {m : ℕ} (hm : 2 ≤ m) (Λ : ℝ) (K : CompactConvex m) :
    ∀ (rem : ℕ) (u C : List Bool),
      PolynomialCore.LeafReachable (cutWeight m hm Λ) rem u K C →
      ∃ suffix : List Bool, suffix.length = rem ∧ C = suffix ++ u
  | 0, u, C, h => ⟨[], rfl, h⟩
  | rem + 1, u, C, h => by
    rcases h with ⟨_, hr⟩ | ⟨_, hr⟩
    · obtain ⟨s, hs, rfl⟩ := leafReachable_exists_suffix hm Λ K rem (true :: u) C hr
      exact ⟨s ++ [true], by simp [hs], by simp [List.append_assoc]⟩
    · obtain ⟨s, hs, rfl⟩ := leafReachable_exists_suffix hm Λ K rem (false :: u) C hr
      exact ⟨s ++ [false], by simp [hs], by simp [List.append_assoc]⟩

/-- **Prefix slice propagation (`fixedFlagSelector_prefix_prop` instantiated for `frameAlignedSelector`):**
Under `PaddedValid Λ u K`, `PaddedValid Λ u L`, and `SmallPrefixCuts Λ δ u K L`,
the prefix slices `K'_u = prefixSlice u K` and `L'_u = prefixSlice u L` satisfy:
1. `EucHausdorffOn (tailSet K start) K'_u L'_u (Real.exp 1 * δ)`;
2. `eucNormSq (projVec (Finset.univ \ tailSet K start) (xK - xL)) ≤ Real.exp 1 ^ 2 * (3 / 2 * m) * δ ^ 2`
   for all `xK ∈ K'_u`, `xL ∈ L'_u`! -/
theorem prefix_slice_prop {m : ℕ} (hm : 2 ≤ m) {Λ δ : ℝ} (hΛ : 1 ≤ Λ) (hδ : 0 ≤ δ)
    {u : List Bool} (hu : u.length < m) {K L : CompactConvex m}
    (hKbox : InBoxClass m Λ K) (hLbox : InBoxClass m Λ L)
    (hH : EucHausdorffLe K L δ)
    (hvalK : PaddedValid Λ u K) (hvalL : PaddedValid Λ u L)
    (hpref : SmallPrefixCuts Λ δ u K L) :
    let N_tail := tailSet K (pathState m Λ u).start
    let K_u := prefixSlice hm hΛ u K
    let L_u := prefixSlice hm hΛ u L
    EucHausdorffOn N_tail K_u L_u (Real.exp 1 * δ) ∧
    (∀ xK ∈ K_u.carrier, ∀ xL ∈ L_u.carrier,
      eucNormSq (projVec (Finset.univ \ N_tail) (xK - xL)) ≤
        (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2) := by
  -- Extend `u` to a leaf `C_K` (and `C_L`) by taking `true` at all remaining levels ≥ `u.length`?
  -- Even simpler: use the suffix `List.replicate (m - 1 - u.length) true`? No, wait: `C` only needs
  -- `specs = pref ++ suff` to be admissible! Wait: `suff` for `K` can be ANY active leaf under `u` for `K`!
  -- Actually, EVERY `K` has at least one `LeafReachable` leaf `C_K` from `(m - 1 - u.length, u)`!
  have hex_leaf : ∀ (M : CompactConvex m),
      ∃ C : List Bool, PolynomialCore.LeafReachable (cutWeight m hm Λ) (m - 1 - u.length) u M C := by
    intro M
    have haux : ∀ (r : ℕ) (v : List Bool),
        ∃ C : List Bool, PolynomialCore.LeafReachable (cutWeight m hm Λ) r v M C := by
      intro r
      induction r with
      | zero => intro v; exact ⟨v, rfl⟩
      | succ r ih =>
        intro v
        by_cases hpos : 0 < cutWeight m hm Λ v M
        · obtain ⟨C, hC⟩ := ih (true :: v)
          exact ⟨C, Or.inl ⟨hpos, hC⟩⟩
        · have h0 : cutWeight m hm Λ v M = 0 :=
            le_antisymm (le_of_not_gt hpos) (cutWeight_bounds hm Λ v M).1
          obtain ⟨C, hC⟩ := ih (false :: v)
          exact ⟨C, Or.inr ⟨by linarith, hC⟩⟩
    exact haux (m - 1 - u.length) u
  obtain ⟨C_K, hreachK⟩ := hex_leaf K
  obtain ⟨C_L, hreachL⟩ := hex_leaf L
  obtain ⟨hvalCK, hlenCK⟩ := leafReachable_paddedValid hm hΛ K (m - 1 - u.length) u C_K hvalK hreachK
  obtain ⟨hvalCL, hlenCL⟩ := leafReachable_paddedValid hm hΛ L (m - 1 - u.length) u C_L hvalL hreachL
  have hCK_len : C_K.length = m - 1 := by omega
  have hCL_len : C_L.length = m - 1 := by omega
  obtain ⟨hadmCK, hmultiCK⟩ := leaf_admissible_and_inMultiLevel hm hΛ hCK_len hKbox hvalCK
  obtain ⟨hadmCL, hmultiCL⟩ := leaf_admissible_and_inMultiLevel hm hΛ hCL_len hLbox hvalCL
  -- Split `leafBlocks m Λ C_K = (pathState m Λ u).closed ++ suffBlocksK` (and same for `L`)!
  have hsplit_blocks : ∀ (C : List Bool),
      (∃ s : List Bool, s.length = m - 1 - u.length ∧ C = s ++ u) →
      ∃ suff : List ClosedBlockInfo, leafBlocks m Λ C = (pathState m Λ u).closed ++ suff := by
    intro C ⟨s, _, hC⟩
    subst hC
    have hclosed_pref : ∀ (t : List Bool),
        ∃ extra : List ClosedBlockInfo,
          (pathState m Λ (t ++ u)).closed = (pathState m Λ u).closed ++ extra := by
      intro t
      induction t with
      | nil => exact ⟨[], by simp⟩
      | cons b t iht =>
        obtain ⟨extra, he⟩ := iht
        cases b
        · exact ⟨extra, by simpa [pathState] using he⟩
        · refine ⟨extra ++ [⟨(pathState m Λ (t ++ u)).start, (t ++ u).length + 1,
            curLam1 Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            curLamR Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            curGam1 m Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            (pathState m Λ (t ++ u)).curProd, (pathState m Λ (t ++ u)).cumMu,
            threshAOf m Λ (pathState m Λ (t ++ u)) (t ++ u).length⟩], ?_⟩
          simp only [List.cons_append, pathState, ↓reduceIte, he, List.append_assoc]
    obtain ⟨extra, he⟩ := hclosed_pref s
    refine ⟨extra ++ [⟨(pathState m Λ (s ++ u)).start, m,
      curLam1 Λ (pathState m Λ (s ++ u)) (m - 1), curLamR Λ (pathState m Λ (s ++ u)) (m - 1),
      curGam1 m Λ (pathState m Λ (s ++ u)) (m - 1), (pathState m Λ (s ++ u)).curProd,
      (pathState m Λ (s ++ u)).cumMu, threshAOf m Λ (pathState m Λ (s ++ u)) (m - 1)⟩], ?_⟩
    unfold leafBlocks; dsimp only
    rw [he, List.append_assoc]
  obtain ⟨suffK_info, hsuffK_eq⟩ :=
    hsplit_blocks C_K (leafReachable_exists_suffix hm Λ K (m - 1 - u.length) u C_K hreachK)
  obtain ⟨suffL_info, hsuffL_eq⟩ :=
    hsplit_blocks C_L (leafReachable_exists_suffix hm Λ L (m - 1 - u.length) u C_L hreachL)
  let prefK := (pathState m Λ u).closed.map (blockSpecOfInfo Λ K)
  let prefL := (pathState m Λ u).closed.map (blockSpecOfInfo Λ L)
  let suffK := suffK_info.map (blockSpecOfInfo Λ K)
  let suffL := suffL_info.map (blockSpecOfInfo Λ L)
  have hspecK_eq : specsOfLeaf Λ C_K K = prefK ++ suffK := by
    unfold specsOfLeaf; rw [hsuffK_eq, List.map_append]
  have hspecL_eq : specsOfLeaf Λ C_L L = prefL ++ suffL := by
    unfold specsOfLeaf; rw [hsuffL_eq, List.map_append]
  rw [hspecK_eq] at hadmCK hmultiCK
  rw [hspecL_eq] at hadmCL hmultiCL
  have hB_eq : prefK.map BlockSpec.B = prefL.map BlockSpec.B := by
    dsimp [prefK, prefL]
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun b hb => (hpref b hb).2
  have hΛ_eq : prefK.map BlockSpec.Λ = prefL.map BlockSpec.Λ := by
    dsimp [prefK, prefL]; simp [List.map_map, Function.comp_def, blockSpecOfInfo]
  have hprefB_eq : prefK.map BlockSpec.B = prefixBlocks u K := by
    dsimp [prefK, prefixBlocks, blockSpecOfInfo]
    rw [List.map_map, ← (pathState_parsePath m Λ u).1, List.map_map]; rfl
  have hprefB_L_eq : prefK.map BlockSpec.B = prefixBlocks u L := by
    rw [hB_eq]
    dsimp [prefL, prefixBlocks, blockSpecOfInfo]
    rw [List.map_map, ← (pathState_parsePath m Λ u).1, List.map_map]; rfl
  have hNtail_eq : (prefK.map BlockSpec.B).foldl (· \ ·) Finset.univ =
      tailSet K (pathState m Λ u).start := by
    rw [hprefB_eq, prefixBlocks, ← tailSet_zero K]
    have hparse := pathState_parsePath m Λ u
    rw [hparse.2]
    exact foldl_sdiff_rankBlock K (parsePath_spec u).2
  -- Check smallness at every prefix cut `r < prefK.length`!
  have hsmall_all : ∀ (r : ℕ) (hr : r < prefK.length),
      (1 + 1 / (m : ℝ)) ^ r * δ ≤ tailOuterRad (prefK.drop (r + 1) ++ suffK) := by
    intro r hr
    have hr_cl : r < (pathState m Λ u).closed.length := by simpa [prefK] using hr
    have hdrop_eq : prefK.drop (r + 1) ++ suffK =
        ((leafBlocks m Λ C_K).drop (r + 1)).map (blockSpecOfInfo Λ K) := by
      rw [hsuffK_eq, List.drop_append_of_le_length (by omega), List.map_append, List.map_drop]
    rw [hdrop_eq]
    -- The first element of `(leafBlocks m Λ C_K).drop (r + 1)` has `lo = blk_r.hi`!
    let blk_r := (pathState m Λ u).closed[r]'hr_cl
    have hblk_mem : blk_r ∈ (pathState m Λ u).closed := List.getElem_mem hr_cl
    have hclosed_val := closedBlocks_valid_of_paddedValid hm hΛ hu hvalK blk_r hblk_mem
    have hhi_lt : blk_r.hi < m := hclosed_val.2.1
    have h4δ : 4 * δ ≤ sortedHalfWidth K ⟨blk_r.hi, hhi_lt⟩ := ((hpref blk_r hblk_mem).1 hhi_lt).1
    have hlen_lb : r + 1 < (leafBlocks m Λ C_K).length := by
      rw [hsuffK_eq, List.length_append]
      have hsne : suffK_info ≠ [] := by
        intro h0
        have hlen1 := congrArg List.length hsuffK_eq
        unfold leafBlocks at hlen1
        have h1 : (pathState m Λ C_K).closed.length + 1 = (pathState m Λ u).closed.length := by
          simpa [h0] using hlen1
        have hparse_u := (pathState_parsePath m Λ u).1
        -- impossible because `leafBlocks` covers up to `m`, while `closed` stops at `start ≤ u.length < m`
        have hcontig := leafIntervals_contig (m := m) (u := C_K) (by omega)
        have hcl_u := (parsePath_spec u).2
        have hst_u := (parsePath_spec u).1
        have hlast_eq : (leafBlocks m Λ C_K).map (fun b => (b.lo, b.hi)) =
            (pathState m Λ u).closed.map (fun b => (b.lo, b.hi)) := by
          rw [hsuffK_eq, h0, List.append_nil]
        have h1' : ContigIntervals 0 m ((pathState m Λ u).closed.map (fun b => (b.lo, b.hi))) := by
          rw [← hlast_eq]
          have : (leafBlocks m Λ C_K).map (fun b => (b.lo, b.hi)) = leafIntervals m C_K := by
            unfold leafBlocks leafIntervals
            rw [List.map_append, List.map_singleton, (pathState_parsePath m Λ C_K).1,
              (pathState_parsePath m Λ C_K).2]
          rw [this]; exact hcontig
        have h2' : ContigIntervals 0 (pathState m Λ u).start
            ((pathState m Λ u).closed.map (fun b => (b.lo, b.hi))) := by
          rw [hparse_u, (pathState_parsePath m Λ u).2]; exact hcl_u
        have heq_end : ∀ {a b₁ b₂ : ℕ} {l : List (ℕ × ℕ)},
            ContigIntervals a b₁ l → ContigIntervals a b₂ l → b₁ = b₂ := by
          intro a b₁ b₂ l; induction l generalizing a with
          | nil => intro x y; exact x.symm.trans y
          | cons I ls ih =>
            rintro ⟨_, _, x⟩ ⟨_, _, y⟩; exact ih x y
        have : m = (pathState m Λ u).start := heq_end h1' h2'
        have := (pathState_inv hm hΛ u).1
        omega
      have : 0 < suffK_info.length := List.length_pos.mpr hsne
      omega
    -- Head of `drop (r + 1)` is `blk_next` with `blk_next.lo = blk_r.hi`!
    have hdrop_cons : (leafBlocks m Λ C_K).drop (r + 1) =
        (leafBlocks m Λ C_K)[r + 1] :: (leafBlocks m Λ C_K).drop (r + 2) :=
      List.drop_eq_getElem_cons hlen_lb
    have hlo_eq : ((leafBlocks m Λ C_K)[r + 1]).lo = blk_r.hi := by
      have hcontig_lb : ContigIntervals 0 m ((leafBlocks m Λ C_K).map fun b => (b.lo, b.hi)) := by
        have : (leafBlocks m Λ C_K).map (fun b => (b.lo, b.hi)) = leafIntervals m C_K := by
          unfold leafBlocks leafIntervals
          rw [List.map_append, List.map_singleton, (pathState_parsePath m Λ C_K).1,
            (pathState_parsePath m Λ C_K).2]
        rw [this]; exact leafIntervals_contig (by omega)
      have hadj : ∀ {a b : ℕ} (l : List (ℕ × ℕ)) (i : ℕ) (hi : i + 1 < l.length),
          ContigIntervals a b l → (l[i + 1]).1 = (l[i]).2 := by
        intro a b l; induction l generalizing a with
        | nil => intro i hi; simp at hi
        | cons I ls ih =>
          intro i hi hc
          rcases I with ⟨lo, hi'⟩
          rcases hc with ⟨_, _, hrest⟩
          cases i with
          | zero =>
            cases ls with
            | nil => simp at hi
            | cons J ls' =>
              rcases J with ⟨lo₂, hi₂⟩
              rcases hrest with ⟨h1, _, _⟩
              exact h1.symm
          | succ i' =>
            exact ih i' (by simpa using hi) hrest
      have h1 := hadj ((leafBlocks m Λ C_K).map fun b => (b.lo, b.hi)) r (by simpa using hlen_lb) hcontig_lb
      simp only [List.getElem_map] at h1
      have hget_r : (leafBlocks m Λ C_K)[r]'(by omega) = blk_r := by
        simp only [blk_r, hsuffK_eq, List.getElem_append_left hr_cl]
      rwa [hget_r] at h1
    have hblk_next_lt : ((leafBlocks m Λ C_K)[r + 1]).lo < ((leafBlocks m Λ C_K)[r + 1]).hi := by
      have hcontig_lb : ContigIntervals 0 m ((leafBlocks m Λ C_K).map fun b => (b.lo, b.hi)) := by
        have : (leafBlocks m Λ C_K).map (fun b => (b.lo, b.hi)) = leafIntervals m C_K := by
          unfold leafBlocks leafIntervals
          rw [List.map_append, List.map_singleton, (pathState_parsePath m Λ C_K).1,
            (pathState_parsePath m Λ C_K).2]
        rw [this]; exact leafIntervals_contig (by omega)
      exact (contigIntervals_bounds hcontig_lb _
        (List.mem_map_of_mem _ (List.getElem_mem hlen_lb))).2.1
    have hR_ge : sortedHalfWidth K ⟨blk_r.hi, hhi_lt⟩ ≤
        (blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R := by
      unfold blockSpecOfInfo
      have hlo_lt : ((leafBlocks m Λ C_K)[r + 1]).lo < m := by rw [hlo_eq]; exact hhi_lt
      rw [dif_pos hlo_lt]
      have hk1 : (1 : ℝ) ≤ Real.sqrt (((leafBlocks m Λ C_K)[r + 1]).hi -
          ((leafBlocks m Λ C_K)[r + 1]).lo : ℕ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ _))
      have hfin : (⟨((leafBlocks m Λ C_K)[r + 1]).lo, hlo_lt⟩ : Fin m) = ⟨blk_r.hi, hhi_lt⟩ :=
        Fin.ext hlo_eq
      rw [hfin]
      have hnn := sortedHalfWidth_nonneg K ⟨blk_r.hi, hhi_lt⟩
      have h1 : 1 ≤ Real.sqrt (((leafBlocks m Λ C_K)[r + 1]).hi -
          ((leafBlocks m Λ C_K)[r + 1]).lo : ℕ) * Λ :=
        one_le_mul_of_one_le_of_one_le hk1 hΛ
      dsimp only
      nlinarith
    have htail_ge_R : (blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R ≤
        tailOuterRad (((leafBlocks m Λ C_K).drop (r + 1)).map (blockSpecOfInfo Λ K)) := by
      rw [hdrop_cons, List.map_cons]
      unfold tailOuterRad tailOuterRadSq
      simp only [List.map_cons, List.sum_cons]
      have hR_nn : 0 ≤ (blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R :=
        le_trans (sortedHalfWidth_nonneg K _) hR_ge
      calc (blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R
          = Real.sqrt ((blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R ^ 2) := (Real.sqrt_sq hR_nn).symm
        _ ≤ Real.sqrt ((blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R ^ 2 +
              (List.map (fun s => s.R ^ 2)
                (List.map (blockSpecOfInfo Λ K) (List.drop (r + 2) (leafBlocks m Λ C_K)))).sum) :=
            Real.sqrt_le_sqrt (by
              have := tailOuterRadSq_nonneg ((List.drop (r + 2) (leafBlocks m Λ C_K)).map (blockSpecOfInfo Λ K))
              unfold tailOuterRadSq at this; linarith)
    have hr_le_m : r ≤ m := by
      have hlen_le : prefK.length ≤ m := by
        have h1 := blockPartition_length_le hmultiCK.1
        rw [List.map_append, List.length_append] at h1
        simp only [List.length_map, Finset.card_univ, Fintype.card_fin] at h1
        omega
      omega
    have hpow_le : (1 + 1 / (m : ℝ)) ^ r ≤ 4 := by
      calc (1 + 1 / (m : ℝ)) ^ r ≤ Real.exp 1 := one_add_inv_pow_le_exp (by omega) hr_le_m
        _ ≤ 279 / 100 := exp_one_le_279_div_100
        _ ≤ 4 := by norm_num
    calc (1 + 1 / (m : ℝ)) ^ r * δ ≤ 4 * δ := mul_le_mul_of_nonneg_right hpow_le hδ
      _ ≤ sortedHalfWidth K ⟨blk_r.hi, hhi_lt⟩ := h4δ
      _ ≤ (blockSpecOfInfo Λ K ((leafBlocks m Λ C_K)[r + 1])).R := hR_ge
      _ ≤ tailOuterRad (((leafBlocks m Λ C_K).drop (r + 1)).map (blockSpecOfInfo Λ K)) := htail_ge_R
  have hprop := fixedFlagSelector_prefix_prop hm (designTol_pos hm hΛ).le
    (chosenDesign m hm Λ hΛ) prefK prefL suffK suffL hδ hB_eq hΛ_eq hadmCK hadmCL hmultiCK hmultiCL
    ((eucHausdorffOn_univ_iff K L δ).mpr hH) hsmall_all
  have hpref_len_le : prefK.length ≤ m := by
    have h1 := blockPartition_length_le hmultiCK.1
    rw [List.map_append, List.length_append] at h1
    simp only [List.length_map, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hpow_exp : (1 + 1 / (m : ℝ)) ^ prefK.length ≤ Real.exp 1 :=
    one_add_inv_pow_le_exp (by omega) hpref_len_le
  refine ⟨?_, ?_⟩
  · have h1 := hprop.1
    dsimp only [prefixSlice]
    rw [← hprefB_eq, ← hNtail_eq]
    have h2 : sliceBlocks (chosenDesign m hm Λ hΛ) (prefK.map BlockSpec.B) L =
        sliceBlocks (chosenDesign m hm Λ hΛ) (prefixBlocks u L) L := by
      rw [hprefB_L_eq]
    rw [← h2]
    exact h1.mono (mul_le_mul_of_nonneg_right hpow_exp hδ)
  · intro xK hxK xL hxL
    have h2 := hprop.2
    dsimp only [prefixSlice] at hxK hxL
    rw [← hprefB_eq] at hxK
    rw [← hprefB_L_eq] at hxL
    have hsq := h2 xK hxK xL hxL
    rw [hNtail_eq] at hsq
    have hpow2 : (1 + 1 / (m : ℝ)) ^ (2 * prefK.length) ≤ (Real.exp 1) ^ 2 := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (by positivity) hpow_exp 2
    -- Card of `Finset.univ \ tailSet K start` is `start ≤ u.length ≤ m - 1`!
    have hcard_pref : (Finset.univ \ tailSet K (pathState m Λ u).start).card ≤ m - 1 := by
      have heq : Finset.univ \ tailSet K (pathState m Λ u).start =
          topSet K (pathState m Λ u).start := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, tailSet_mem_iff, topSet_mem_iff]; omega
      rw [heq, topSet_card K (le_trans (pathState_inv hm hΛ u).1 (le_of_lt hu))]
      have := (pathState_inv hm hΛ u).1
      omega
    have hcard_bound : (((Finset.univ \ tailSet K (pathState m Λ u).start).card : ℝ) *
        (1 + 1 / (m : ℝ)) ^ 2) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hc : ((Finset.univ \ tailSet K (pathState m Λ u).start).card : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : (Finset.univ \ tailSet K (pathState m Λ u).start).card + 1 ≤ m := by omega
        have h2 : ((Finset.univ \ tailSet K (pathState m Λ u).start).card : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast h1
        linarith
      have hcalc : ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) * (m : ℝ) := by
        have heq : ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2 =
            (m : ℝ) + 1 - 1 / (m : ℝ) - 1 / ((m : ℝ) ^ 2) := by
          field_simp [hm_pos.ne']; ring
        rw [heq]
        have h1 : 0 ≤ 1 / (m : ℝ) := by positivity
        have h2 : 0 ≤ 1 / ((m : ℝ) ^ 2) := by positivity
        linarith
      calc ((Finset.univ \ tailSet K (pathState m Λ u).start).card : ℝ) * (1 + 1 / (m : ℝ)) ^ 2
          ≤ ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ ≤ (3 / 2 : ℝ) * (m : ℝ) := hcalc
    calc eucNormSq (projVec (Finset.univ \ tailSet K (pathState m Λ u).start) (xK - xL))
        ≤ (1 + 1 / (m : ℝ)) ^ (2 * prefK.length) *
            (((Finset.univ \ tailSet K (pathState m Λ u).start).card : ℝ) *
              (1 + 1 / (m : ℝ)) ^ 2) * δ ^ 2 := hsq
      _ ≤ (Real.exp 1) ^ 2 * ((3 / 2 : ℝ) * (m : ℝ)) * δ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
          exact mul_le_mul hpow2 hcard_bound (by positivity) (by positivity)

/-- **Leaf structure under node `u`:**
If `C` is a leaf reachable from `(rem, u)` for `K ∈ 𝒦_box(Λ)` (with `rem + u.length = m - 1`,
`PaddedValid Λ u K`), then `leafSelector C K` lies in `prefixSlice u K`, and for the first
post-prefix block `B' = rankBlock K ((parsePath u).2, i_C)` (with `u.length + 1 ≤ i_C ≤ m`),
its `B'`-projection is `(chosenDesign B'.card _).eval (projCC B' (prefixSlice u K))`! -/
theorem leaf_under_u_props {m : ℕ} (hm : 2 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {rem : ℕ} {u C : List Bool} (hlen : rem + u.length = m - 1)
    {K : CompactConvex m} (hKbox : InBoxClass m Λ K) (hval : PaddedValid Λ u K)
    (hreach : PolynomialCore.LeafReachable (cutWeight m hm Λ) rem u K C) :
    leafSelector m hm Λ hΛ C K ∈ (prefixSlice hm hΛ u K).carrier ∧
    ∃ (i_C : ℕ), u.length + 1 ≤ i_C ∧ i_C ≤ m ∧
      (∀ (hB : 1 ≤ (rankBlock K ((parsePath u).2, i_C)).card),
        projVec (rankBlock K ((parsePath u).2, i_C)) (leafSelector m hm Λ hΛ C K) =
          (chosenDesign m hm Λ hΛ _ hB).eval
            (projCC (rankBlock K ((parsePath u).2, i_C)) (prefixSlice hm hΛ u K))) ∧
      (∀ (hi_lt : i_C < m),
        sortedHalfWidth K ⟨i_C, hi_lt⟩ = 0 ∨
          ∃ (v : List Bool), v.length = i_C - 1 ∧
            (threshAOf m Λ (pathState m Λ v) v.length : ℝ) *
              sortedHalfWidth K ⟨i_C, hi_lt⟩ <
                sortedHalfWidth K ⟨i_C - 1, by omega⟩) := by
  obtain ⟨hvalC, hClen⟩ := leafReachable_paddedValid hm hΛ K rem u C hval hreach
  have hC_m : C.length = m - 1 := by omega
  obtain ⟨hadmC, hmultiC⟩ := leaf_admissible_and_inMultiLevel hm hΛ hC_m hKbox hvalC
  obtain ⟨suff_bool, hsuff_len, hC_eq⟩ := leafReachable_exists_suffix hm Λ K rem u C hreach
  obtain ⟨i_C, tail_ivs, hi1, hi2, hleaf_iv⟩ :=
    leafIntervals_prefix_split hm rem u C hlen (fun _ => trivial) ⟨suff_bool, hsuff_len, hC_eq⟩
  -- Split `specsOfLeaf Λ C K = prefSpecs ++ suffSpecs` matching `leafIntervals_prefix_split`!
  have hclosed_pref : ∃ extra : List ClosedBlockInfo,
      (pathState m Λ C).closed = (pathState m Λ u).closed ++ extra := by
    have haux : ∀ (t : List Bool), ∃ extra : List ClosedBlockInfo,
        (pathState m Λ (t ++ u)).closed = (pathState m Λ u).closed ++ extra := by
      intro t
      induction t with
      | nil => exact ⟨[], by simp⟩
      | cons b t iht =>
        obtain ⟨extra, he⟩ := iht
        cases b
        · exact ⟨extra, by simpa [pathState] using he⟩
        · refine ⟨extra ++ [⟨(pathState m Λ (t ++ u)).start, (t ++ u).length + 1,
            curLam1 Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            curLamR Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            curGam1 m Λ (pathState m Λ (t ++ u)) (t ++ u).length,
            (pathState m Λ (t ++ u)).curProd, (pathState m Λ (t ++ u)).cumMu,
            threshAOf m Λ (pathState m Λ (t ++ u)) (t ++ u).length⟩], ?_⟩
          simp only [List.cons_append, pathState, ↓reduceIte, he, List.append_assoc]
    rw [hC_eq]; exact haux suff_bool
  obtain ⟨extra, hextra⟩ := hclosed_pref
  let prefSpecs := (pathState m Λ u).closed.map (blockSpecOfInfo Λ K)
  let suffSpecs := (extra ++ [(⟨(pathState m Λ C).start, m,
    curLam1 Λ (pathState m Λ C) (m - 1), curLamR Λ (pathState m Λ C) (m - 1),
    curGam1 m Λ (pathState m Λ C) (m - 1), (pathState m Λ C).curProd,
    (pathState m Λ C).cumMu, threshAOf m Λ (pathState m Λ C) (m - 1)⟩ : ClosedBlockInfo)]).map
      (blockSpecOfInfo Λ K)
  have hspecs_split : specsOfLeaf Λ C K = prefSpecs ++ suffSpecs := by
    unfold specsOfLeaf leafBlocks; dsimp only
    rw [hextra, List.append_assoc, List.map_append]
  have hprefB : prefSpecs.map BlockSpec.B = prefixBlocks u K := by
    dsimp [prefSpecs, prefixBlocks, blockSpecOfInfo]
    rw [List.map_map, ← (pathState_parsePath m Λ u).1, List.map_map]; rfl
  have hsuffB : suffSpecs.map BlockSpec.B =
      (rankBlock K ((parsePath u).2, i_C)) :: (tail_ivs.map (rankBlock K)) := by
    have hall := specsOfLeaf_blocks Λ C K
    rw [hspecs_split, List.map_append, hprefB, hleaf_iv, List.map_append, List.map_cons] at hall
    exact List.append_cancel_left hall
  -- Apply `sliceBlocks_append_admissible` to split `sliceBlocks` at the prefix!
  rw [hspecs_split] at hadmC hmultiC
  have happ := sliceBlocks_append_admissible (chosenDesign m hm Λ hΛ) prefSpecs suffSpecs hadmC hmultiC
  have hsb_eq : sliceBlocks (chosenDesign m hm Λ hΛ) ((leafIntervals m C).map (rankBlock K)) K =
      sliceBlocks (chosenDesign m hm Λ hΛ) (suffSpecs.map BlockSpec.B) (prefixSlice hm hΛ u K) := by
    rw [← specsOfLeaf_blocks Λ C K, hspecs_split, happ, hprefB]
    rfl
  have hmem_sb := (sliceBlocks_all_mem (chosenDesign m hm Λ hΛ) (prefSpecs ++ suffSpecs) hadmC hmultiC).2
  rw [← hspecs_split, specsOfLeaf_blocks Λ C K] at hmem_sb
  have hmem_slice : leafSelector m hm Λ hΛ C K ∈ (prefixSlice hm hΛ u K).carrier := by
    unfold leafSelector
    rw [hsb_eq] at hmem_sb
    exact sliceBlocks_carrier_subset _ _ _ hmem_sb
  refine ⟨hmem_slice, i_C, hi1, hi2, ?_, ?_⟩
  · intro hB
    -- `suffSpecs` is nonempty with head block `rankBlock K ((parsePath u).2, i_C)`!
    cases hsuff_def : suffSpecs with
    | nil => simp [hsuff_def] at hsuffB
    | cons s0 srest =>
      have hs0B : s0.B = rankBlock K ((parsePath u).2, i_C) := by
        rw [hsuff_def, List.map_cons] at hsuffB
        exact (List.cons.inj hsuffB).1
      -- Walk `prefSpecs` to get `AdmissibleSpecs` and `InMultiLevel` for `suffSpecs` on `prefixSlice u K`!
      have hwalk : ∀ (n : ℕ) (N : Finset (Fin m)) (p q : List (BlockSpec m)) (M : CompactConvex m),
          p.length = n →
          AdmissibleSpecs m (designTol m hm Λ) (p ++ q) →
          InMultiLevel N (p ++ q) M →
          ∃ μ > 0, AdmissibleSpecs m (designTol m hm Λ) (inheritSpecs μ q) ∧
            InMultiLevel ((p.map BlockSpec.B).foldl (· \ ·) N) (inheritSpecs μ q)
              (sliceBlocks (chosenDesign m hm Λ hΛ) (p.map BlockSpec.B) M) := by
        intro n
        induction n with
        | zero =>
          intro N p q M hp ha hm'
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero hp
          subst hp0
          refine ⟨1, zero_lt_one, ?_, ?_⟩
          · have : inheritSpecs 1 q = q := by unfold inheritSpecs; simp [List.map_id]
            simpa [this] using ha
          · have : inheritSpecs 1 q = q := by unfold inheritSpecs; simp [List.map_id]
            simpa [this, sliceBlocks] using hm'
        | succ n ihn =>
          intro N p q M hp ha hm'
          cases p with
          | nil => simp at hp
          | cons sp pr =>
            obtain ⟨_, hne, hM'⟩ := sliceBlocks_step_mem (chosenDesign m hm Λ hΛ) ha hm'
            set μ0 := fDepth sp.B.card sp.Λ / (3 * sp.Λ)
            have hμ0 : 0 < μ0 := div_pos (fDepth_pos ha.1 ha.2.1) (by linarith [ha.2.1])
            have ha' : AdmissibleSpecs m (designTol m hm Λ) (inheritSpecs μ0 pr ++ inheritSpecs μ0 q) := by
              have h1 : AdmissibleSpecs m (designTol m hm Λ) (inheritSpecs μ0 (pr ++ q)) :=
                admissibleSpecs_tail ha
              rwa [show inheritSpecs μ0 (pr ++ q) = inheritSpecs μ0 pr ++ inheritSpecs μ0 q from
                List.map_append _ pr q] at h1
            have hm'' : InMultiLevel (N \ sp.B) (inheritSpecs μ0 pr ++ inheritSpecs μ0 q)
                (sliceCC sp.B ((chosenDesign m hm Λ hΛ sp.B.card ha.1).eval (projCC sp.B M)) M hne) := by
              have h1 : InMultiLevel (N \ sp.B) (inheritSpecs μ0 (pr ++ q))
                  (sliceCC sp.B ((chosenDesign m hm Λ hΛ sp.B.card ha.1).eval (projCC sp.B M)) M hne) := hM'
              rwa [show inheritSpecs μ0 (pr ++ q) = inheritSpecs μ0 pr ++ inheritSpecs μ0 q from
                List.map_append _ pr q] at h1
            have hlen_pr : (inheritSpecs μ0 pr).length = n := by
              simp only [inheritSpecs, List.length_map]; simp only [List.length_cons] at hp; omega
            obtain ⟨μ1, hμ1, ha1, hm1⟩ := ihn (N \ sp.B) (inheritSpecs μ0 pr) (inheritSpecs μ0 q) _ hlen_pr ha' hm''
            rw [inheritSpecs_inheritSpecs] at ha1 hm1
            rw [inheritSpecs_blocks] at hm1
            refine ⟨μ0 * μ1, mul_pos hμ0 hμ1, ha1, ?_⟩
            have hBne : sp.B.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one ha.1)
            simpa [List.map_cons, List.foldl_cons, sliceBlocks, dif_pos hBne, dif_pos hne] using hm1
      obtain ⟨μ, hμ, hadm_suff, hmulti_suff⟩ := hwalk prefSpecs.length Finset.univ prefSpecs suffSpecs K rfl hadmC hmultiC
      rw [hprefB] at hmulti_suff
      rw [hsuff_def] at hadm_suff hmulti_suff
      have hhead := fixedFlagSelector_head_proj (chosenDesign m hm Λ hΛ) hadm_suff hmulti_suff
      have hhead' : projVec s0.B
          (fixedFlagSelector (chosenDesign m hm Λ hΛ)
            ((inheritSpecs μ (s0 :: srest)).map BlockSpec.B) (prefixSlice hm hΛ u K)) =
          (chosenDesign m hm Λ hΛ s0.B.card hadm_suff.1).eval (projCC s0.B (prefixSlice hm hΛ u K)) :=
        hhead
      have heq_sel : fixedFlagSelector (chosenDesign m hm Λ hΛ)
          ((inheritSpecs μ (s0 :: srest)).map BlockSpec.B) (prefixSlice hm hΛ u K) =
          leafSelector m hm Λ hΛ C K := by
        unfold leafSelector fixedFlagSelector
        rw [inheritSpecs_blocks, ← hsuff_def, ← hsb_eq]
      rw [heq_sel] at hhead'
      have haux : ∀ (B₁ B₂ : Finset (Fin m)) (h1 : 1 ≤ B₁.card) (h2 : 1 ≤ B₂.card),
          B₁ = B₂ →
          projVec B₁ (leafSelector m hm Λ hΛ C K) =
            (chosenDesign m hm Λ hΛ B₁.card h1).eval (projCC B₁ (prefixSlice hm hΛ u K)) →
          projVec B₂ (leafSelector m hm Λ hΛ C K) =
            (chosenDesign m hm Λ hΛ B₂.card h2).eval (projCC B₂ (prefixSlice hm hΛ u K)) := by
        rintro B _ h1 h2 rfl h; exact h
      exact haux s0.B (rankBlock K ((parsePath u).2, i_C)) hadm_suff.1 hB hs0B hhead'
  · intro hi_lt
    -- If `i_C < m`, then `((parsePath u).2, i_C)` is a closed block in `(pathState m Λ C).closed`!
    have hmem_closed : ∃ blk ∈ (pathState m Λ C).closed, blk.hi = i_C := by
      have h1 := congrArg (List.map fun x => x) hleaf_iv
      unfold leafIntervals at hleaf_iv
      have hmem_iv : ((parsePath u).2, i_C) ∈ (parsePath C).1 ++ [((parsePath C).2, m)] := by
        rw [hleaf_iv]; simp
      rw [List.mem_append, List.mem_singleton] at hmem_iv
      rcases hmem_iv with hcl | hlast
      · rw [← (pathState_parsePath m Λ C).1, List.mem_map] at hcl
        obtain ⟨blk, hblk, hpair⟩ := hcl
        exact ⟨blk, hblk, congrArg Prod.snd hpair⟩
      · have : i_C = m := congrArg Prod.snd hlast
        omega
    obtain ⟨blk, hblk, hblk_hi⟩ := hmem_closed
    have hclosedC := closedBlocks_valid_of_paddedValid hm hΛ (by omega : C.length < m) hvalC blk hblk
    have hfin : (⟨blk.hi, by omega⟩ : Fin m) = ⟨i_C, hi_lt⟩ := Fin.ext hblk_hi
    have hfin1 : (⟨blk.hi - 1, by omega⟩ : Fin m) = ⟨i_C - 1, by omega⟩ :=
      Fin.ext (show blk.hi - 1 = i_C - 1 by omega)
    rcases hclosedC.2.2.2 (by omega) with hz | hlt
    · rw [hfin] at hz; exact Or.inl hz
    · -- Retrieve the exact prefix `v` of `C` of length `i_C - 1` where `blk` was closed!
      have hex_v : ∀ (w : List Bool) (b : ClosedBlockInfo),
          b ∈ (pathState m Λ w).closed →
          ∃ v : List Bool, v.length = b.hi - 1 ∧ b.threshAEnd = threshAOf m Λ (pathState m Λ v) v.length := by
        intro w
        induction w with
        | nil => intro b hb; simp [pathState] at hb
        | cons fl w ihw =>
          intro b hb
          cases fl
          · simp only [pathState, Bool.false_eq_true, ↓reduceIte] at hb
            exact ihw b hb
          · simp only [pathState, ↓reduceIte, List.mem_append, List.mem_singleton] at hb
            rcases hb with hmem | rfl
            · exact ihw b hmem
            · exact ⟨w, by simp, rfl⟩
      obtain ⟨v, hv_len, hvA⟩ := hex_v C blk hblk
      refine Or.inr ⟨v, by omega, ?_⟩
      rw [← hvA, ← hfin, ← hfin1]
      exact hlt

end PrefixAndSubprojection

end FrameAligned
end DefinableSelector
