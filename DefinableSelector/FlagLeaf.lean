import DefinableSelector.FlagSWExist

/-!
# A leaf of the adaptive tree: membership from block scales

Blocks `k_0 = k, k_1, …, k_L` (the bases) and a thin block `p` sit consecutively in the
coordinates; `ps (k :: ks) b` is the start of block `b`. A body sandwiched in some frame between
the coordinate boxes with half-widths `lo i ≤ hi i` (both nonincreasing in the coordinate `i`)
lies in the class of the chain (`leaf_sw`) as soon as
* fatness: `hi (start of b) ≤ L_b · lo (end of b)` for every base block `b`,
* gaps: `hi (start of b+1) ≤ Γ(L)_b · lo (end of b)` for every base block `b` (the last one
  against the thin block),

where `Γ(L)_b` depends only on `L_0, …, L_b`. Inner and outer scales of a block are read off at its
last and first coordinates; `cw_layout` says where the chain puts each later-base width.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagLeaf

/-- Partial sums: `ps l b = l_0 + ⋯ + l_{b-1}` (the whole sum once `b ≥ length`). -/
def ps : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | x :: l, b + 1 => x + ps l b

@[simp] lemma ps_zero (l : List ℕ) : ps l 0 = 0 := by cases l <;> rfl

@[simp] lemma ps_cons_succ (x : ℕ) (l : List ℕ) (b : ℕ) : ps (x :: l) (b + 1) = x + ps l b := rfl

lemma ps_mono : ∀ l : List ℕ, Monotone (ps l)
  | [] => fun _ _ _ => le_rfl
  | x :: l => by
      intro a b hab
      cases a with
      | zero => simp
      | succ a =>
          cases b with
          | zero => omega
          | succ b => simp only [ps_cons_succ]; have := ps_mono l (by omega : a ≤ b); omega

lemma ps_succ_lt : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → ∀ b < l.length, ps l b < ps l (b + 1)
  | [] => fun _ b hb => by simp at hb
  | x :: l => fun hl b hb => by
      cases b with
      | zero => have := hl x (List.mem_cons_self _ _); simp; omega
      | succ b =>
          simp only [ps_cons_succ]
          have := ps_succ_lt l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) b
            (by simp at hb; omega)
          omega

lemma ps_len : ∀ l : List ℕ, ∀ b, l.length ≤ b → ps l b = l.foldr (· + ·) 0
  | [] => fun _ _ => rfl
  | x :: l => fun b hb => by
      cases b with
      | zero => simp at hb
      | succ b =>
          simp only [ps_cons_succ, List.foldr_cons]
          rw [ps_len l b (by simp at hb; omega)]

end FlagLeaf

namespace FlagChain.Chain

open FlagLeaf

/-- **Where the chain puts the later-base widths:** coordinate `j` of the later bases carries the
width of the block `b` with `ps blocks b ≤ j < ps blocks (b+1)`. -/
lemma cw_layout : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ) (j : Fin q),
    ∃ b < c.blocks.length, ps c.blocks b ≤ j ∧ (j : ℕ) < ps c.blocks (b + 1) ∧ c.cw ρ j = ρ b
  | _, _, _, .last _ => fun _ j => j.elim0
  | _, _, _, @Chain.cons _ k' q' _ _ t => fun ρ j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine ⟨0, by simp [blocks], by simp, ?_, ?_⟩
        · simp only [blocks, ps_cons_succ, ps_zero, Fin.coe_castAdd]; omega
        · show Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.castAdd q' j) = ρ 0
          rw [Fin.append_left]
      · obtain ⟨b, hb, h1, h2, h3⟩ := t.cw_layout (fun i => ρ (i + 1)) j
        refine ⟨b + 1, by simp [blocks]; omega, ?_, ?_, ?_⟩
        · simp only [blocks, ps_cons_succ, Fin.coe_natAdd]; omega
        · simp only [blocks, ps_cons_succ, Fin.coe_natAdd]; omega
        · show Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.natAdd k' j) = ρ (b + 1)
          rw [Fin.append_right]; exact h3

end FlagChain.Chain

namespace FlagLeaf

open EuclideanGeometry RotatedFrame SliceSandwich FlagSW FlagChain FlagChain.Chain

set_option maxHeartbeats 1000000 in
/-- **Leaf membership.** For block sizes `k, ks` and a thin block `p` there is a gap function
`Γ` (with `Γ(L)_b` depending only on `L_0, …, L_b`) such that for any fatness bounds `L ≥ 1` some
chain has, in its class, every body sandwiched between nonincreasing coordinate boxes `lo ≤ hi`
with the block fatness and the block gaps bounded by `L` and `Γ(L)`. -/
theorem leaf_sw (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x) (hp : 1 ≤ p) :
    ∃ Γ : (ℕ → ℝ) → ℕ → ℝ,
      (∀ Ls Ls' : ℕ → ℝ, ∀ i, (∀ j ≤ i, Ls j = Ls' j) → Γ Ls i = Γ Ls' i) ∧
      ∀ Ls : ℕ → ℝ, (∀ i, 1 ≤ Ls i) → (∀ i, 0 < Γ Ls i) ∧ (∀ i, Γ Ls i ≤ 1) ∧
        ∃ c : Chain k (ks.foldr (· + ·) 0) p, ∀ (S : CompactConvex (k + (ks.foldr (· + ·) 0 + p)))
          (lo hi : ℕ → ℝ), Antitone lo → Antitone hi → (∀ i, 0 < lo i) → (∀ i, lo i ≤ hi i) →
          (∃ (A : Matrix (Fin (k + (ks.foldr (· + ·) 0 + p))) (Fin (k + (ks.foldr (· + ·) 0 + p))) ℝ)
            (hA : IsOrthMat A) (z : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ),
            SW A hA S z (fun x => lo x) (fun x => hi x)) →
          (∀ b ≤ ks.length, hi (ps (k :: ks) b) ≤ Ls b * lo (ps (k :: ks) (b + 1) - 1)) →
          (∀ b ≤ ks.length, hi (ps (k :: ks) (b + 1)) ≤ Γ Ls b * lo (ps (k :: ks) (b + 1) - 1)) →
          c.Inv S := by
  obtain ⟨Γ, hpre, hΓ⟩ := FlagSWExist.exists_chain_sw ks k p hk hks hp
  refine ⟨Γ, hpre, fun Ls hLs => ?_⟩
  obtain ⟨h0, h1, c, hcb, hc⟩ := hΓ Ls hLs
  refine ⟨h0, h1, c, fun S lo hi hlo hhi hlo0 hlohi hSW hfat hgap => ?_⟩
  set L := ks.length with hL
  have hst_lt : ∀ b ≤ L, ps (k :: ks) b < ps (k :: ks) (b + 1) := fun b hb =>
    ps_succ_lt (k :: ks) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact hks x hx) b (by simp; omega)
  have hmono := ps_mono (k :: ks)
  have hlast : ps (k :: ks) (L + 1) = k + ks.foldr (· + ·) 0 := by
    rw [ps_cons_succ, ps_len ks L le_rfl]
  have hone : ps (k :: ks) 1 = k := by rw [ps_cons_succ, ps_zero]; rfl
  set ι : ℕ → ℝ := fun b => lo (ps (k :: ks) (min b L + 1) - 1) with hι
  set o : ℕ → ℝ := fun b => hi (ps (k :: ks) (min b L)) with ho
  set t := hi (ps (k :: ks) (L + 1)) with ht
  have hιo : ∀ i, ι i ≤ o i := by
    intro i
    have h := hst_lt (min i L) (min_le_right _ _)
    exact (hlohi _).trans (hhi (by omega))
  have hN := hc ι o t (fun i => hlo0 _) hιo
    (fun i => hlo (by
      have := hmono (show min i L + 1 ≤ min (i + 1) L + 1 by omega)
      have := hst_lt (min i L) (min_le_right _ _)
      omega))
    (fun i => hhi (hmono (show min i L ≤ min (i + 1) L by omega)))
    ((hlo0 _).le.trans (hlohi _))
    (fun i => hhi (hmono (show min i L ≤ L + 1 by omega)))
    (fun i hi' => by
      have e : min i L = i := min_eq_left hi'
      simp only [hι, ho, e]
      exact hfat i hi')
    (fun i hi' => by
      have e1 : min (i + 1) L = i + 1 := min_eq_left (by omega)
      have e0 : min i L = i := min_eq_left (by omega)
      simp only [hι, ho, e0, e1]
      exact hgap i hi'.le)
    (by
      have e : min L L = L := min_self L
      simp only [hι, ht, e]
      exact hgap L le_rfl)
  refine c.inv_of_sw S (ι 0) (fun i => ι (i + 1)) (fun i => o (i + 1)) (o 0) t ?_ hN
  obtain ⟨A, hA, z, hsw⟩ := hSW
  refine ⟨A, hA, z, sw_mono hsw (fun x => ?_) (fun x => ?_)⟩
  · refine Fin.addCases (fun i => ?_) (fun y => ?_) x
    · show (Fin.append (fun _ : Fin k => ι 0) (Fin.append (c.cw fun i => ι (i + 1))
          (fun _ : Fin p => (0 : ℝ))) (Fin.castAdd _ i)) ≤ lo (Fin.castAdd _ i : Fin _)
      rw [Fin.append_left, Fin.coe_castAdd]
      simp only [hι, Nat.zero_min, zero_add, hone]
      exact hlo (by omega)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) y
      · show (Fin.append (fun _ : Fin k => ι 0) (Fin.append (c.cw fun i => ι (i + 1))
            (fun _ : Fin p => (0 : ℝ))) (Fin.natAdd k (Fin.castAdd p j))) ≤
            lo (Fin.natAdd k (Fin.castAdd p j) : Fin _)
        rw [Fin.append_right, Fin.append_left, Fin.coe_natAdd, Fin.coe_castAdd]
        obtain ⟨b, hb, -, h2, h3⟩ := c.cw_layout (fun i => ι (i + 1)) j
        rw [hcb] at hb h2
        rw [h3]
        have e : min (b + 1) L = b + 1 := min_eq_left (by omega)
        simp only [hι, e, ps_cons_succ]
        exact hlo (by omega)
      · show (Fin.append (fun _ : Fin k => ι 0) (Fin.append (c.cw fun i => ι (i + 1))
            (fun _ : Fin p => (0 : ℝ))) (Fin.natAdd k (Fin.natAdd _ j))) ≤
            lo (Fin.natAdd k (Fin.natAdd _ j) : Fin _)
        rw [Fin.append_right, Fin.append_right]
        exact (hlo0 _).le
  · refine Fin.addCases (fun i => ?_) (fun y => ?_) x
    · show hi (Fin.castAdd _ i : Fin _) ≤ (Fin.append (fun _ : Fin k => o 0)
          (Fin.append (c.cw fun i => o (i + 1)) (fun _ : Fin p => t)) (Fin.castAdd _ i))
      rw [Fin.append_left]
      simp only [ho, Nat.zero_min, ps_zero]
      exact hhi (Nat.zero_le _)
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) y
      · show hi (Fin.natAdd k (Fin.castAdd p j) : Fin _) ≤ (Fin.append (fun _ : Fin k => o 0)
            (Fin.append (c.cw fun i => o (i + 1)) (fun _ : Fin p => t))
            (Fin.natAdd k (Fin.castAdd p j)))
        rw [Fin.append_right, Fin.append_left, Fin.coe_natAdd, Fin.coe_castAdd]
        obtain ⟨b, hb, h1, -, h3⟩ := c.cw_layout (fun i => o (i + 1)) j
        rw [hcb] at hb h1
        rw [h3]
        have e : min (b + 1) L = b + 1 := min_eq_left (by omega)
        simp only [ho, e, ps_cons_succ]
        exact hhi (by omega)
      · show hi (Fin.natAdd k (Fin.natAdd _ j) : Fin _) ≤ (Fin.append (fun _ : Fin k => o 0)
            (Fin.append (c.cw fun i => o (i + 1)) (fun _ : Fin p => t))
            (Fin.natAdd k (Fin.natAdd _ j)))
        rw [Fin.append_right, Fin.append_right, Fin.coe_natAdd, Fin.coe_natAdd, ht, hlast]
        exact hhi (by omega)

end FlagLeaf
end DefinableSelector
