import DefinableSelector.FlagLeaf
import DefinableSelector.FlagSandwich
import DefinableSelector.MinMaxWidth
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.List.GetD

/-!
# The adaptive tree with top-down thresholds: Theorem 13.1 (i) for full-dimensional bodies

The selector `treeSel m λ` is the note's adaptive tree. At ratio position `j` (between the `j`-th and
`(j+1)`-st min–max widths) a node mixes its two children with the weight
`χ = clamp₀₁(log(q_j(K)/A)/log λ)`, `q_j = ρ_{j+1}/ρ_{j+2}`: the child that cuts at `j` and the
child that does not. A leaf is a block composition; its selector is the chain selector of
Theorem 12.3 for those blocks (the Steiner point when there is no cut).

**The thresholds are top-down.** A node records its closed blocks, their fatness bounds, the open
block and its running fatness bound; its threshold `thr` is computed from these data only, and
its children's data from its own and its threshold (`cutN`, `keepN`). Fatness bounds grow by
`D λ A` at each position that is not cut. The gap a leaf needs at its cut `ℓ` is `Γ(L)_ℓ`, which
depends only on `L_0, …, L_ℓ` (`FlagSWExist`), and these are known when the cut is made. Here
`Γ` is the minimum over all compositions of `m` (`gamStar`), so one threshold serves every leaf
below the node.

`tree_mem`: `treeSel m λ K ∈ K` for every full-dimensional `K`. The proof follows a body down the
tree: with the sorted ellipsoid frame (`sorted_frame`, `σ_j/(2m²) ≤ ρ_{j+1} ≤ 2m√m σ_j`), a
weight `> 0` gives the cut gap `σ_{j+1} ≤ Dσ_j/A` and a weight `< 1` gives the fatness step
`σ_j ≤ DλAσ_{j+1}`. So every leaf of positive weight satisfies its chain's conditions
(`FlagLeaf.leaf_sw`), and the tree value is a convex combination of points of `K`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagTree

open EuclideanGeometry RotatedFrame SimplexRounding MinMaxWidth SliceSandwich FlagSW FlagChain
  FlagChain.Chain FlagLeaf GapRecursion GaussianSteiner

/-! ### The sorted ellipsoid frame -/

/-- **The sorted ellipsoid frame** with the min–max widths: `σ` nonincreasing,
`σ_j/(2m²) ≤ ρ_{j+1}(K) ≤ 2m√m σ_j`. -/
theorem sorted_frame {m : ℕ} (K : CompactConvex m) (hm : 1 ≤ m)
    (hfull : ∃ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) :
    ∃ (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsOrthMat A) (z σ : Fin m → ℝ),
      (∀ i, 0 < σ i) ∧ Antitone σ ∧
      SW A hA K z (fun i => σ i / (2 * m ^ 2)) (fun i => 2 * m * σ i) ∧
      (∀ j : Fin m, σ j / (2 * m ^ 2) ≤ rhoW K (j + 1)) ∧
      (∀ j : Fin m, rhoW K (j + 1) ≤ Real.sqrt m * (2 * m * σ j)) := by
  obtain ⟨A, hA, z, σ, hσ, hout, hin, hS, hT⟩ := rhoW_frame K hm hfull
  set τ := Tuple.sort (fun i => -σ i) with hτ
  have hmon := Tuple.monotone_sort (fun i => -σ i)
  have hanti : Antitone (fun i => σ (τ i)) := fun a b hab => by
    have := hmon hab
    simp only [Function.comp, neg_le_neg_iff] at this
    exact this
  obtain ⟨A', hA', hin', hout'⟩ := FlagSandwich.frame_relabel hA τ hin hout
  refine ⟨A', hA', A' *ᵥ z, fun i => σ (τ i), fun i => hσ _, hanti, ⟨fun y hy => ?_, ?_⟩,
    fun j => ?_, fun j => ?_⟩
  · refine ⟨z + A'ᵀ *ᵥ y, hin' y hy, ?_⟩
    rw [orthEquiv_apply, mulVec_add, mulVec_mulVec, hA'.2, one_mulVec]
  · rintro _ ⟨x, hx, rfl⟩ i
    rw [orthEquiv_apply, ← mulVec_sub]
    exact hout' x hx i
  · have hc : ((Finset.Iic j).map τ.toEmbedding).card = j + 1 := by
      rw [Finset.card_map, Fin.card_Iic]
    have := hS ((Finset.Iic j).map τ.toEmbedding) (by simp) (σ (τ j)) (hσ _).le (by
      intro i hi
      obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
      exact hanti (Finset.mem_Iic.mp hi'))
    rwa [hc] at this
  · have hc : ((Finset.Ici j).map τ.toEmbedding).card = m - j := by
      rw [Finset.card_map, Fin.card_Ici]
    have hj := j.2
    exact hT (j + 1) (by omega) ((Finset.Ici j).map τ.toEmbedding) (by rw [hc]; omega)
      (σ (τ j)) (by
        intro i hi
        obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
        exact hanti (Finset.mem_Ici.mp hi'))

/-! ### The gap functions of the leaves -/

lemma foldr_eq_sum (l : List ℕ) : l.foldr (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.foldr_cons, ih, List.sum_cons]

lemma foldr_concat (l : List ℕ) (x : ℕ) : (l ++ [x]).foldr (· + ·) 0 = l.foldr (· + ·) 0 + x := by
  rw [foldr_eq_sum, foldr_eq_sum, List.sum_append]; simp

/-- The gap function of the leaf with bases `k :: ks` and thin block `p` (constant `1` when
these sizes are not admissible). -/
noncomputable def gam (k : ℕ) (ks : List ℕ) (p : ℕ) : (ℕ → ℝ) → ℕ → ℝ :=
  if h : 1 ≤ k ∧ (∀ x ∈ ks, 1 ≤ x) ∧ 1 ≤ p then Classical.choose (leaf_sw ks k p h.1 h.2.1 h.2.2)
  else fun _ _ => 1

lemma gam_pre (k : ℕ) (ks : List ℕ) (p : ℕ) (Ls Ls' : ℕ → ℝ) (i : ℕ)
    (h : ∀ j ≤ i, Ls j = Ls' j) : gam k ks p Ls i = gam k ks p Ls' i := by
  unfold gam
  split_ifs with hv
  · exact (Classical.choose_spec (leaf_sw ks k p hv.1 hv.2.1 hv.2.2)).1 Ls Ls' i h
  · rfl

lemma gam_pos (k : ℕ) (ks : List ℕ) (p : ℕ) {Ls : ℕ → ℝ} (hLs : ∀ i, 1 ≤ Ls i) (i : ℕ) :
    0 < gam k ks p Ls i ∧ gam k ks p Ls i ≤ 1 := by
  unfold gam
  split_ifs with hv
  · have := (Classical.choose_spec (leaf_sw ks k p hv.1 hv.2.1 hv.2.2)).2 Ls hLs
    exact ⟨this.1 i, this.2.1 i⟩
  · exact ⟨one_pos, le_rfl⟩

/-- The gap function used by the tree: the least over all compositions of `m`. -/
noncomputable def gamStar (m : ℕ) (Ls : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Finset.univ : Finset (Composition m)).inf' ⟨Composition.ones m, Finset.mem_univ _⟩
    (fun c => gam c.blocks.headI c.blocks.tail.dropLast (c.blocks.getLastD 0) Ls i)

lemma gamStar_pre (m : ℕ) (Ls Ls' : ℕ → ℝ) (i : ℕ) (h : ∀ j ≤ i, Ls j = Ls' j) :
    gamStar m Ls i = gamStar m Ls' i := by
  unfold gamStar
  congr 1
  funext c
  exact gam_pre _ _ _ Ls Ls' i h

lemma gamStar_pos (m : ℕ) {Ls : ℕ → ℝ} (hLs : ∀ i, 1 ≤ Ls i) (i : ℕ) :
    0 < gamStar m Ls i ∧ gamStar m Ls i ≤ 1 := by
  refine ⟨(Finset.lt_inf'_iff _).mpr fun c _ => (gam_pos _ _ _ hLs i).1, ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ (Composition.ones m))).trans (gam_pos _ _ _ hLs i).2

/-- The gap of a leaf bounds the tree's gap function. -/
lemma gamStar_le (m k : ℕ) (ks : List ℕ) (p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x)
    (hp : 1 ≤ p) (hsum : k + (ks.foldr (· + ·) 0 + p) = m) (Ls : ℕ → ℝ) (i : ℕ) :
    gamStar m Ls i ≤ gam k ks p Ls i := by
  have hpos : ∀ {x}, x ∈ (k :: ks) ++ [p] → 0 < x := by
    intro x hx
    rw [List.mem_append, List.mem_cons, List.mem_singleton] at hx
    rcases hx with (h | h) | h
    · rw [h]; omega
    · exact hks x h
    · rw [h]; omega
  have hs : ((k :: ks) ++ [p]).sum = m := by
    rw [← hsum, ← foldr_eq_sum, foldr_concat, List.foldr_cons]; omega
  let c : Composition m := ⟨(k :: ks) ++ [p], hpos, hs⟩
  have := Finset.inf'_le (fun c : Composition m =>
    gam c.blocks.headI c.blocks.tail.dropLast (c.blocks.getLastD 0) Ls i) (Finset.mem_univ c)
  have e1 : c.blocks.headI = k := rfl
  have e2 : c.blocks.tail.dropLast = ks := by
    show (ks ++ [p]).dropLast = ks
    exact List.dropLast_concat
  have e3 : c.blocks.getLastD 0 = p := by
    show ((k :: ks) ++ [p]).getLastD 0 = p
    exact List.getLastD_concat _ _ _
  rw [e1, e2, e3] at this
  exact this

/-! ### Nodes and thresholds -/

/-- A node of the tree: the closed blocks with their fatness bounds, the open block with its
running fatness bound, and the current ratio position. -/
structure Node where
  closed : List ℕ
  fat : List ℝ
  op : ℕ
  lo : ℝ
  pos : ℕ

/-- One coordinate's fatness `hi/lo = 4m³`. -/
noncomputable def F (m : ℕ) : ℝ := 4 * (m : ℝ) ^ 3

/-- The ratio constant `D = 2m² · 2m√m` (`σ_j ≤ D q_j σ_{j+1}`). -/
noncomputable def D (m : ℕ) : ℝ := 2 * (m : ℝ) ^ 2 * (Real.sqrt m * (2 * m))

/-- The fatness bounds known at a node: the closed blocks, then the open one. -/
noncomputable def nodeLs (N : Node) : ℕ → ℝ := fun r => (N.fat ++ [N.lo]).getD r 1

/-- **The threshold of a node**, from its own data only. -/
noncomputable def thr (m : ℕ) (N : Node) : ℝ := F m * D m / gamStar m (nodeLs N) N.closed.length

/-- The child that cuts at the node's position. -/
noncomputable def cutN (m : ℕ) (N : Node) : Node :=
  ⟨N.closed ++ [N.op], N.fat ++ [N.lo], 1, F m, N.pos + 1⟩

/-- The child that does not cut. -/
noncomputable def keepN (m : ℕ) (lam : ℝ) (N : Node) : Node :=
  ⟨N.closed, N.fat, N.op + 1, N.lo * (D m * lam * thr m N), N.pos + 1⟩

/-- The root: one coordinate placed, no cut. -/
noncomputable def root (m : ℕ) : Node := ⟨[], [], 1, F m, 0⟩

/-- The width ratio at position `j`. -/
noncomputable def qr {m : ℕ} (K : CompactConvex m) (j : ℕ) : ℝ := rhoW K (j + 1) / rhoW K (j + 2)

/-- **The cut weight** of a node, octave-linear in the ratio between `A` and `λA`. -/
noncomputable def chi {m : ℕ} (lam : ℝ) (N : Node) (K : CompactConvex m) : ℝ :=
  max 0 (min 1 (Real.log (qr K N.pos / thr m N) / Real.log lam))

/-! ### Leaves and the tree -/

/-- A selector in `Fin N` coordinates moved to `Fin m`. -/
noncomputable def transSel {N m : ℕ} (h : N = m) (s : CompactConvex N → Fin N → ℝ) :
    CompactConvex m → Fin m → ℝ :=
  fun K => tvec (finCongr h).symm (s (transportCC (finCongr h) K))

lemma transSel_mem {N m : ℕ} (h : N = m) {s : CompactConvex N → Fin N → ℝ} {K : CompactConvex m}
    (hs : s (transportCC (finCongr h) K) ∈ (transportCC (finCongr h) K).carrier) :
    transSel h s K ∈ K.carrier := by
  obtain ⟨x, hx, hxe⟩ := hs
  unfold transSel
  rw [← hxe, tvec_symm_tvec]
  exact hx

/-- The chain of a leaf for given fatness bounds. -/
noncomputable def leafChain (k : ℕ) (ks : List ℕ) (p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x)
    (hp : 1 ≤ p) (Ls : ℕ → ℝ) (hLs : ∀ i, 1 ≤ Ls i) : Chain k (ks.foldr (· + ·) 0) p :=
  Classical.choose ((Classical.choose_spec (leaf_sw ks k p hk hks hp)).2 Ls hLs).2.2

open Classical in
/-- **The leaf selector:** the chain selector of the leaf's blocks, the Steiner point without a
cut. -/
noncomputable def leafSel (m : ℕ) (N : Node) : CompactConvex m → Fin m → ℝ :=
  if h : 1 ≤ N.closed.headI ∧ (∀ x ∈ N.closed.tail, 1 ≤ x) ∧ 1 ≤ N.op ∧
      (∀ i, 1 ≤ N.fat.getD i 1) ∧ N.closed.headI + (N.closed.tail.foldr (· + ·) 0 + N.op) = m then
    transSel h.2.2.2.2 (leafChain N.closed.headI N.closed.tail N.op h.1 h.2.1 h.2.2.1
      (fun i => N.fat.getD i 1) h.2.2.2.1).sel
  else steinerPoint

/-- The tree below a node, `n` positions from the leaves. -/
noncomputable def tsel (m : ℕ) (lam : ℝ) : ℕ → Node → CompactConvex m → Fin m → ℝ
  | 0, N => leafSel m N
  | n + 1, N => fun K =>
      chi lam N K • tsel m lam n (cutN m N) K + (1 - chi lam N K) • tsel m lam n (keepN m lam N) K

/-- **The adaptive tree selector** on `ℝ^m`. -/
noncomputable def treeSel (m : ℕ) (lam : ℝ) : CompactConvex m → Fin m → ℝ :=
  tsel m lam (m - 1) (root m)

/-! ### Following a body down the tree -/

lemma ps_concat : ∀ (l : List ℕ) (x : ℕ) (r : ℕ), r ≤ l.length → ps (l ++ [x]) r = ps l r
  | [], _, r, h => by simp at h; subst h; simp
  | a :: l, x, r, h => by
      cases r with
      | zero => simp
      | succ r =>
          simp only [List.cons_append, ps_cons_succ]
          rw [ps_concat l x r (by simp at h; omega)]

lemma ps_concat_last (l : List ℕ) (x : ℕ) :
    ps (l ++ [x]) (l.length + 1) = l.foldr (· + ·) 0 + x := by
  induction l with
  | nil => simp [ps]
  | cons a l ih => simp only [List.cons_append, List.length_cons, ps_cons_succ, ih,
      List.foldr_cons]; omega

/-- The data of a node are consistent with the sorted scales `σ` of a body (`lo = σ/(2m²)`,
`hi = 2mσ`). -/
structure Good (m : ℕ) (lo hi : ℕ → ℝ) (N : Node) : Prop where
  sum : N.closed.foldr (· + ·) 0 + N.op = N.pos + 1
  posm : N.pos + 1 ≤ m
  cpos : ∀ x ∈ N.closed, 1 ≤ x
  opos : 1 ≤ N.op
  flen : N.fat.length = N.closed.length
  fge : ∀ i, 1 ≤ N.fat.getD i 1
  loge : 1 ≤ N.lo
  cfat : ∀ r < N.closed.length, hi (ps N.closed r) ≤ N.fat.getD r 1 * lo (ps N.closed (r + 1) - 1)
  cgap : ∀ r < N.closed.length, hi (ps N.closed (r + 1)) ≤
    gamStar m (fun i => N.fat.getD i 1) r * lo (ps N.closed (r + 1) - 1)
  ofat : hi (N.closed.foldr (· + ·) 0) ≤ N.lo * lo N.pos

lemma F_ge (m : ℕ) (hm : 1 ≤ m) : 1 ≤ F m := by
  unfold F
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ this
  linarith

lemma D_ge (m : ℕ) (hm : 1 ≤ m) : 1 ≤ D m := by
  unfold D
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h4 : (1 : ℝ) ≤ Real.sqrt m * (2 * m) := by nlinarith
  nlinarith

lemma nodeLs_ge {m : ℕ} {lo hi : ℕ → ℝ} {N : Node} (hN : Good m lo hi N) (r : ℕ) :
    1 ≤ nodeLs N r := by
  unfold nodeLs
  by_cases hr : r < N.fat.length
  · rw [List.getD_append _ _ _ _ hr]; exact hN.fge r
  · push_neg at hr
    rw [List.getD_append_right _ _ _ _ hr]
    rcases Nat.eq_zero_or_pos (r - N.fat.length) with h | h
    · rw [h]; exact hN.loge
    · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma thr_pos {m : ℕ} (hm : 1 ≤ m) {lo hi : ℕ → ℝ} {N : Node} (hN : Good m lo hi N) :
    0 < thr m N := by
  have := gamStar_pos m (nodeLs_ge hN) N.closed.length
  unfold thr
  have h1 := F_ge m hm; have h2 := D_ge m hm
  exact div_pos (mul_pos (by linarith) (by linarith)) this.1

lemma thr_ge {m : ℕ} (hm : 1 ≤ m) {lo hi : ℕ → ℝ} {N : Node} (hN : Good m lo hi N) :
    F m * D m ≤ thr m N := by
  have hg := gamStar_pos m (nodeLs_ge hN) N.closed.length
  have := F_ge m hm; have := D_ge m hm
  unfold thr
  rw [le_div_iff₀ hg.1]
  exact mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) hg.2

set_option maxHeartbeats 1000000 in
/-- **The cut step.** -/
lemma good_cut {m : ℕ} (hm : 1 ≤ m) {lo hi : ℕ → ℝ} (hlo0 : ∀ i, 0 < lo i) {N : Node}
    (hN : Good m lo hi N) (hpos : N.pos + 1 < m) (hFix : ∀ i, hi i = F m * lo i)
    (hgap : thr m N * hi (N.pos + 1) ≤ D m * F m * lo N.pos) : Good m lo hi (cutN m N) := by
  have hlen := hN.flen
  have hfat' : ∀ i, i ≤ N.closed.length → (N.fat ++ [N.lo]).getD i 1 = nodeLs N i := fun _ _ => rfl
  have hfg : ∀ i < N.fat.length, (N.fat ++ [N.lo]).getD i 1 = N.fat.getD i 1 :=
    fun i hi' => List.getD_append _ _ _ _ hi'
  have hfl : (N.fat ++ [N.lo]).getD N.fat.length 1 = N.lo := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have hgs : ∀ r < N.closed.length,
      gamStar m (fun i => (N.fat ++ [N.lo]).getD i 1) r = gamStar m (fun i => N.fat.getD i 1) r :=
    fun r hr => gamStar_pre m _ _ r fun j hj => hfg j (by omega)
  have hsum := hN.sum
  refine ⟨?_, by simp only [cutN]; omega, ?_, by simp [cutN], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cutN]; rw [foldr_concat]; omega
  · intro x hx
    simp only [cutN, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hN.cpos x hx
    · exact hN.opos
  · simp [cutN, hlen]
  · intro i
    simp only [cutN]
    by_cases hi' : i < N.fat.length
    · rw [hfg i hi']; exact hN.fge i
    · push_neg at hi'
      rw [List.getD_append_right _ _ _ _ hi']
      rcases Nat.eq_zero_or_pos (i - N.fat.length) with h | h
      · rw [h]; exact hN.loge
      · rw [List.getD_eq_default _ _ (by simp; omega)]
  · exact F_ge m hm
  · intro r hr
    simp only [cutN, List.length_append, List.length_singleton] at hr ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [ps_concat _ _ _ hr.le, ps_concat _ _ _ hr, hfg r (by omega)]
      exact hN.cfat r hr
    · rw [ps_concat _ _ _ le_rfl, ps_concat_last, ← hlen, hfl, hlen]
      have e : ps N.closed N.closed.length = N.closed.foldr (· + ·) 0 := ps_len _ _ le_rfl
      rw [e, show N.closed.foldr (· + ·) 0 + N.op - 1 = N.pos by omega]
      exact hN.ofat
  · intro r hr
    simp only [cutN, List.length_append, List.length_singleton] at hr ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · rw [ps_concat _ _ _ hr, hgs r hr]
      exact hN.cgap r hr
    · rw [ps_concat_last, show N.closed.foldr (· + ·) 0 + N.op - 1 = N.pos by omega,
        show N.closed.foldr (· + ·) 0 + N.op = N.pos + 1 by omega]
      have hg := gamStar_pos m (nodeLs_ge hN) N.closed.length
      have hthr : thr m N * gamStar m (nodeLs N) N.closed.length = F m * D m := by
        unfold thr; exact div_mul_cancel₀ _ hg.1.ne'
      have hD := D_ge m hm
      have hF := F_ge m hm
      have e : (fun i => (N.fat ++ [N.lo]).getD i 1) = nodeLs N := rfl
      rw [e]
      -- `A hi ≤ D F lo` and `A Γ = F D` give `hi ≤ Γ lo`
      have h1 : thr m N * hi (N.pos + 1) ≤ thr m N * (gamStar m (nodeLs N) N.closed.length * lo N.pos) := by
        calc thr m N * hi (N.pos + 1) ≤ D m * F m * lo N.pos := hgap
          _ = thr m N * gamStar m (nodeLs N) N.closed.length * lo N.pos := by rw [hthr]; ring
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 (thr_pos hm hN)
  · simp only [cutN]
    rw [foldr_concat, show N.closed.foldr (· + ·) 0 + N.op = N.pos + 1 by omega]
    exact (hFix _).le

/-- **The step without a cut.** -/
lemma good_keep {m : ℕ} (hm : 1 ≤ m) {lo hi : ℕ → ℝ} (hlo0 : ∀ i, 0 < lo i) {lam : ℝ}
    (hlam : 1 ≤ lam) {N : Node} (hN : Good m lo hi N) (hpos : N.pos + 1 < m)
    (hstep : lo N.pos ≤ D m * lam * thr m N * lo (N.pos + 1)) : Good m lo hi (keepN m lam N) := by
  have hsum := hN.sum
  have hthr := thr_ge hm hN
  have hD := D_ge m hm
  have hF := F_ge m hm
  have hA1 : 1 ≤ D m * lam * thr m N := by
    have h1 : 1 ≤ thr m N := le_trans (one_le_mul_of_one_le_of_one_le hF hD) hthr
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hlam) h1
  refine ⟨by simp only [keepN]; omega, by simp only [keepN]; omega, hN.cpos, by simp [keepN],
    hN.flen, hN.fge, ?_, hN.cfat, hN.cgap, ?_⟩
  · simp only [keepN]; exact one_le_mul_of_one_le_of_one_le hN.loge hA1
  · simp only [keepN]
    calc hi (N.closed.foldr (· + ·) 0) ≤ N.lo * lo N.pos := hN.ofat
      _ ≤ N.lo * (D m * lam * thr m N * lo (N.pos + 1)) :=
          mul_le_mul_of_nonneg_left hstep (by linarith [hN.loge])
      _ = N.lo * (D m * lam * thr m N) * lo (N.pos + 1) := by ring

/-- The weight is positive only above the threshold and below one only under `λ` times it. -/
lemma chi_facts {m : ℕ} {lam : ℝ} (hlam : 1 < lam) {N : Node} {K : CompactConvex m}
    (hq : 0 < qr K N.pos) (hA : 0 < thr m N) :
    0 ≤ chi lam N K ∧ chi lam N K ≤ 1 ∧ (0 < chi lam N K → thr m N < qr K N.pos) ∧
      (chi lam N K < 1 → qr K N.pos < lam * thr m N) := by
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have hx : 0 < qr K N.pos / thr m N := div_pos hq hA
  refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), fun h => ?_, fun h => ?_⟩
  · have h1 : 0 < min 1 (Real.log (qr K N.pos / thr m N) / Real.log lam) := by
      unfold chi at h
      rcases le_or_lt (min 1 (Real.log (qr K N.pos / thr m N) / Real.log lam)) 0 with h' | h'
      · rw [max_eq_left h'] at h; exact absurd h (lt_irrefl 0)
      · exact h'
    have h2 : 0 < Real.log (qr K N.pos / thr m N) / Real.log lam := lt_of_lt_of_le h1 (min_le_right _ _)
    have h3 : 0 < Real.log (qr K N.pos / thr m N) := by
      rcases le_or_lt (Real.log (qr K N.pos / thr m N)) 0 with h4 | h4
      · exact absurd h2 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h4 hl.le))
      · exact h4
    have h4 := (Real.log_pos_iff hx.le).mp h3
    rwa [lt_div_iff₀ hA, one_mul] at h4
  · have h1 : min 1 (Real.log (qr K N.pos / thr m N) / Real.log lam) < 1 := by
      unfold chi at h
      exact lt_of_le_of_lt (le_max_right _ _) h
    have h2 : Real.log (qr K N.pos / thr m N) / Real.log lam < 1 := by
      rcases le_or_lt 1 (Real.log (qr K N.pos / thr m N) / Real.log lam) with h' | h'
      · rw [min_eq_left h'] at h1; exact absurd h1 (lt_irrefl 1)
      · exact h'
    rw [div_lt_one hl] at h2
    have h3 := (Real.log_lt_log_iff hx (by linarith)).mp h2
    rwa [div_lt_iff₀ hA] at h3

set_option maxHeartbeats 4000000 in
/-- **Theorem 13.1 (i) for full-dimensional bodies.** The adaptive tree selector with top-down
thresholds selects a point of every full-dimensional compact convex body. -/
theorem tree_mem (m : ℕ) (hm : 1 ≤ m) (lam : ℝ) (hlam : 1 < lam) (K : CompactConvex m)
    (hfull : ∃ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) :
    treeSel m lam K ∈ K.carrier := by
  obtain ⟨A, hA, z, σ, hσ, hanti, hsw, hρlo, hρhi⟩ := sorted_frame K hm hfull
  -- the scales on `ℕ`
  set σN : ℕ → ℝ := fun i => σ ⟨min i (m - 1), by omega⟩ with hσN
  have hσN0 : ∀ i, 0 < σN i := fun i => hσ _
  have hσNa : Antitone σN := fun a b hab => hanti (Fin.mk_le_mk.mpr (by omega))
  have hσNv : ∀ x : Fin m, σN x = σ x := fun x => by
    simp only [hσN]; congr 1; ext; simp; omega
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) ^ 2 := by positivity
  have hm1 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  set lo : ℕ → ℝ := fun i => σN i / (2 * (m : ℝ) ^ 2) with hlo
  set hi : ℕ → ℝ := fun i => 2 * (m : ℝ) * σN i with hhi
  have hlo0 : ∀ i, 0 < lo i := fun i => div_pos (hσN0 i) hm2
  have hloa : Antitone lo := fun a b hab => div_le_div_of_nonneg_right (hσNa hab) hm2.le
  have hhia : Antitone hi := fun a b hab => mul_le_mul_of_nonneg_left (hσNa hab) hm1.le
  have hFix : ∀ i, hi i = F m * lo i := by
    intro i; simp only [hhi, hlo, F]; field_simp; ring
  have hlohi : ∀ i, lo i ≤ hi i := by
    intro i; rw [hFix]
    have := F_ge m hm; have := hlo0 i; nlinarith
  -- the ratio facts
  have hρpos : ∀ j, j + 1 < m → 0 < rhoW K (j + 2) := by
    intro j hj
    have := hρlo ⟨j + 1, hj⟩
    have h0 : 0 < σ ⟨j + 1, hj⟩ / (2 * m ^ 2) := div_pos (hσ _) hm2
    exact lt_of_lt_of_le h0 this
  have hρlo' : ∀ j, j < m → σN j ≤ 2 * (m : ℝ) ^ 2 * rhoW K (j + 1) := by
    intro j hj
    have := hρlo ⟨j, hj⟩
    rw [div_le_iff₀ hm2] at this
    rw [hσNv ⟨j, hj⟩]; linarith
  have hρhi' : ∀ j, j < m → rhoW K (j + 1) ≤ Real.sqrt m * (2 * m) * σN j := by
    intro j hj
    have := hρhi ⟨j, hj⟩
    rw [hσNv ⟨j, hj⟩]; linarith
  have hq0 : ∀ j, j + 1 < m → 0 < qr K j := by
    intro j hj
    have h1 := hρpos j hj
    have h2 : 0 < rhoW K (j + 1) := by
      have := hρlo ⟨j, by omega⟩
      exact lt_of_lt_of_le (div_pos (hσ _) hm2) this
    exact div_pos h2 h1
  have hsq : 0 ≤ Real.sqrt m * (2 * m) := by positivity
  -- keep: `q < B` gives `σ_j ≤ D B σ_{j+1}`
  have hkeep : ∀ j, j + 1 < m → ∀ B, qr K j < B → lo j ≤ D m * B * lo (j + 1) := by
    intro j hj B hB
    have hr2 := hρpos j hj
    have e : rhoW K (j + 1) = qr K j * rhoW K (j + 2) := by unfold qr; field_simp
    have h1 := hρlo' j (by omega)
    have h2 := hρhi' (j + 1) hj
    have h3 : rhoW K (j + 1) ≤ B * rhoW K (j + 2) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hB.le hr2.le
    have h4 : σN j ≤ D m * B * σN (j + 1) := by
      unfold D
      calc σN j ≤ 2 * (m : ℝ) ^ 2 * rhoW K (j + 1) := h1
        _ ≤ 2 * (m : ℝ) ^ 2 * (B * rhoW K (j + 2)) := mul_le_mul_of_nonneg_left h3 hm2.le
        _ ≤ 2 * (m : ℝ) ^ 2 * (B * (Real.sqrt m * (2 * m) * σN (j + 1))) := by
            have hB0 : 0 ≤ B := le_trans (hq0 j hj).le hB.le
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB0) hm2.le
        _ = 2 * (m : ℝ) ^ 2 * (Real.sqrt m * (2 * m)) * B * σN (j + 1) := by ring
    simp only [hlo]
    rw [div_le_iff₀ hm2]
    calc σN j ≤ D m * B * σN (j + 1) := h4
      _ = D m * B * (σN (j + 1) / (2 * (m : ℝ) ^ 2)) * (2 * (m : ℝ) ^ 2) := by field_simp
  -- cut: `q > A` gives `A σ_{j+1} ≤ D σ_j`
  have hcut : ∀ j, j + 1 < m → ∀ Aq, 0 < Aq → Aq < qr K j → Aq * hi (j + 1) ≤ D m * F m * lo j := by
    intro j hj Aq hA0 hAq
    have hr2 := hρpos j hj
    have e : rhoW K (j + 1) = qr K j * rhoW K (j + 2) := by unfold qr; field_simp
    have h1 := hρlo' (j + 1) hj
    have h2 := hρhi' j (by omega)
    have h3 : Aq * rhoW K (j + 2) ≤ rhoW K (j + 1) := by
      rw [e]; exact mul_le_mul_of_nonneg_right hAq.le hr2.le
    have h4 : Aq * σN (j + 1) ≤ D m * σN j := by
      unfold D
      calc Aq * σN (j + 1) ≤ Aq * (2 * (m : ℝ) ^ 2 * rhoW K (j + 2)) :=
            mul_le_mul_of_nonneg_left h1 hA0.le
        _ = 2 * (m : ℝ) ^ 2 * (Aq * rhoW K (j + 2)) := by ring
        _ ≤ 2 * (m : ℝ) ^ 2 * rhoW K (j + 1) := mul_le_mul_of_nonneg_left h3 hm2.le
        _ ≤ 2 * (m : ℝ) ^ 2 * (Real.sqrt m * (2 * m) * σN j) := mul_le_mul_of_nonneg_left h2 hm2.le
        _ = 2 * (m : ℝ) ^ 2 * (Real.sqrt m * (2 * m)) * σN j := by ring
    rw [hFix (j + 1)]
    have : lo (j + 1) * Aq ≤ D m * lo j := by
      simp only [hlo]
      rw [div_mul_eq_mul_div, div_le_iff₀ hm2]
      calc σN (j + 1) * Aq = Aq * σN (j + 1) := by ring
        _ ≤ D m * σN j := h4
        _ = D m * (σN j / (2 * (m : ℝ) ^ 2)) * (2 * (m : ℝ) ^ 2) := by field_simp
    have hF := F_ge m hm
    nlinarith
  -- the leaf
  have hleaf : ∀ N : Node, Good m lo hi N → N.pos + 1 = m → leafSel m N K ∈ K.carrier := by
    intro N hN hNm
    unfold leafSel
    split_ifs with h
    · apply transSel_mem
      obtain ⟨hk, hks, hp, hfge, hsum⟩ := h
      set k := N.closed.headI
      set ks := N.closed.tail
      have hcl : N.closed = k :: ks := by
        cases hc : N.closed with
        | nil => simp [k, hc] at hk
        | cons a l => simp [k, ks, hc]
      set τ := finCongr hsum
      have hspec := Classical.choose_spec ((Classical.choose_spec
        (leaf_sw ks k N.op hk hks hp)).2 (fun i => N.fat.getD i 1) hfge).2.2
      refine (leafChain k ks N.op hk hks hp _ hfge).selector_theorem.2.1 _ ?_
      refine hspec (transportCC τ K) lo hi hloa hhia hlo0 hlohi ?_ ?_ ?_
      · refine ⟨_, _, _, sw_mono (sw_transport τ hsw) (fun x => le_of_eq ?_) (fun x => le_of_eq ?_)⟩
        · simp only [tvec, hlo]; rw [← hσNv]; rfl
        · simp only [tvec, hhi]; rw [← hσNv]; rfl
      · intro b hb
        have := hN.cfat b (by rw [hcl]; simp; omega)
        rwa [hcl] at this
      · intro b hb
        have h1 := hN.cgap b (by rw [hcl]; simp; omega)
        rw [hcl] at h1
        have h2 := gamStar_le m k ks N.op hk hks hp hsum (fun i => N.fat.getD i 1) b
        have h3 : gam k ks N.op (fun i => N.fat.getD i 1) b =
            Classical.choose (leaf_sw ks k N.op hk hks hp) (fun i => N.fat.getD i 1) b := by
          unfold gam; rw [dif_pos ⟨hk, hks, hp⟩]
        rw [h3] at h2
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (hlo0 _).le)
    · exact steinerPoint_mem K
  -- the induction down the tree
  have key : ∀ n (N : Node), Good m lo hi N → N.pos + 1 + n = m → tsel m lam n N K ∈ K.carrier := by
    intro n
    induction n with
    | zero => intro N hN hNm; exact hleaf N hN (by omega)
    | succ n ih =>
      intro N hN hNm
      have hpos : N.pos + 1 < m := by omega
      have hA := thr_pos hm hN
      obtain ⟨hc0, hc1, hcpos, hclt⟩ := chi_facts hlam (hq0 N.pos hpos) hA
      show chi lam N K • tsel m lam n (cutN m N) K +
        (1 - chi lam N K) • tsel m lam n (keepN m lam N) K ∈ K.carrier
      have hcutG : 0 < chi lam N K → tsel m lam n (cutN m N) K ∈ K.carrier := fun h =>
        ih _ (good_cut hm hlo0 hN hpos hFix (hcut N.pos hpos _ hA (hcpos h))) (by simp [cutN]; omega)
      have hkeepG : chi lam N K < 1 → tsel m lam n (keepN m lam N) K ∈ K.carrier := fun h =>
        ih _ (good_keep hm hlo0 hlam.le hN hpos (by
          have := hkeep N.pos hpos _ (hclt h)
          rw [mul_assoc (D m) lam (thr m N)]; exact this))
          (by simp [keepN]; omega)
      rcases eq_or_lt_of_le hc0 with h0 | h0
      · rw [← h0, zero_smul, zero_add, sub_zero, one_smul]
        exact hkeepG (by rw [← h0]; exact zero_lt_one)
      rcases eq_or_lt_of_le hc1 with h1 | h1
      · rw [h1, one_smul, sub_self, zero_smul, add_zero]
        exact hcutG (by rw [h1]; exact zero_lt_one)
      exact K.convex (hcutG h0) (hkeepG h1) hc0 (by linarith) (by ring)
  have hroot : Good m lo hi (root m) := by
    refine ⟨by simp [root], by simp [root]; omega, by simp [root], by simp [root], by simp [root],
      fun i => by simp [root], F_ge m hm, fun r hr => by simp [root] at hr,
      fun r hr => by simp [root] at hr, ?_⟩
    simp only [root, List.foldr_nil]
    exact (hFix 0).le
  exact key (m - 1) (root m) hroot (by simp [root]; omega)

end FlagTree
end DefinableSelector
