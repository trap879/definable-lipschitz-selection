import DefinableSelector.SliceSandwich
import DefinableSelector.FlagChainNonvacuity

/-!
# Lemma 12.2 for flags, intrinsic form: the sandwich state propagates down the chain

The state of a body at a level of a chain is a coordinate sandwich `SWc` in some frame: inner
widths `r` on the base, `ρ` blockwise on the later bases and `0` on the rest; outer widths `R_e`
on the base, `R` blockwise on the later bases and `t` on the rest. `sw_slice` shows that every
admissible slice, re-framed in its own plane and relabelled by `rotBlocks`, is again in this state
for the rest of the chain, with
`r' = μ₀ ρ₀/4`, `ρ' = μ₀ ρ_{i+1}/4`, `R_e' = C R₀`, `R' = C R_{i+1}`, `t' = C t`,
`C = 5/2 + 2s`, `μ₀ = βr/(2B + βr)`.

`NumSW` collects the numerical level conditions. Unlike `Chain.Num` it has no tilt sum, so the gap
needed at a level involves only the widths of that level and of the next block's outer width:
the thresholds of the adaptive tree can be chosen top-down.

* `inv_of_sw`: a body in the sandwich state satisfying `NumSW` lies in the geometric class
  `Chain.Inv`, so the chain selector picks a point of it and is Lipschitz there.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagSW

open EuclideanGeometry RotatedFrame SpectralGraph GSFrame BackSub FlagSlices ConeFrame
  SingleGapSelector SubspaceSteiner SliceSandwich FlagChain FlagChain.Chain GapRecursion

/-! ### Monotonicity and relabelling of the sandwich -/

lemma sw_mono {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {hA : IsOrthMat A} {S : CompactConvex m}
    {z Win Wout Win' Wout' : Fin m → ℝ} (h : SW A hA S z Win Wout)
    (hin : ∀ i, Win' i ≤ Win i) (hout : ∀ i, Wout i ≤ Wout' i) : SW A hA S z Win' Wout' :=
  ⟨fun y hy => h.1 y fun i => (hy i).trans (hin i),
    fun x hx i => (h.2 x hx i).trans (hout i)⟩

lemma sw_transport {m m' : ℕ} (τ : Fin m' ≃ Fin m) {A : Matrix (Fin m) (Fin m) ℝ}
    {hA : IsOrthMat A} {S : CompactConvex m} {z Win Wout : Fin m → ℝ}
    (h : SW A hA S z Win Wout) :
    SW (frameT τ A) (isOrthMat_frameT τ hA) (transportCC τ S) (tvec τ z) (tvec τ Win)
      (tvec τ Wout) := by
  constructor
  · intro y hy
    set y₀ : Fin m → ℝ := fun j => y (τ.symm j) with hy₀
    have hb : ∀ j, |y₀ j| ≤ Win j := by
      intro j
      have := hy (τ.symm j)
      simp only [tvec, Equiv.apply_symm_apply] at this
      exact this
    obtain ⟨x, hx, hxe⟩ := h.1 y₀ hb
    refine ⟨tvec τ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [orthEquiv_apply, frameT_tvec]
    rw [orthEquiv_apply] at hxe
    rw [hxe]
    funext i
    simp [tvec, hy₀]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ i
    rw [orthEquiv_apply, frameT_tvec]
    exact h.2 (A *ᵥ x) ⟨x, hx, rfl⟩ (τ i)

end FlagSW

namespace FlagChain.Chain

open EuclideanGeometry RotatedFrame SpectralGraph GSFrame BackSub FlagSlices ConeFrame
  SingleGapSelector SubspaceSteiner SliceSandwich GapRecursion FlagSW

/-! ### Block widths -/

lemma cw_smul : {k q p : ℕ} → (c : Chain k q p) → ∀ (a : ℝ) (ρ : ℕ → ℝ) (j : Fin q),
    c.cw (fun i => a * ρ i) j = a * c.cw ρ j
  | _, _, _, .last _ => fun _ _ j => j.elim0
  | _, _, _, @Chain.cons _ k' q' _ _ t => fun a ρ j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · show Fin.append (fun _ => a * ρ 0) (t.cw fun i => a * ρ (i + 1)) (Fin.castAdd q' j) =
          a * Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.castAdd q' j)
        rw [Fin.append_left, Fin.append_left]
      · show Fin.append (fun _ => a * ρ 0) (t.cw fun i => a * ρ (i + 1)) (Fin.natAdd k' j) =
          a * Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.natAdd k' j)
        rw [Fin.append_right, Fin.append_right]
        exact t.cw_smul a (fun i => ρ (i + 1)) j

lemma cw_le_zero : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ), (∀ i, ρ (i + 1) ≤ ρ i) →
    ∀ j, c.cw ρ j ≤ ρ 0
  | _, _, _, .last _ => fun _ _ j => j.elim0
  | _, _, _, @Chain.cons _ k' q' _ _ t => fun ρ hρ j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · show Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.castAdd q' j) ≤ ρ 0
        rw [Fin.append_left]
      · show Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.natAdd k' j) ≤ ρ 0
        rw [Fin.append_right]
        exact (t.cw_le_zero _ (fun i => hρ (i + 1)) j).trans (hρ 0)

lemma cw_ge : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ) (a : ℝ), (∀ i, a ≤ ρ i) →
    ∀ j, a ≤ c.cw ρ j
  | _, _, _, .last _ => fun _ _ _ j => j.elim0
  | _, _, _, @Chain.cons _ k' q' _ _ t => fun ρ a hρ j => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · show a ≤ Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.castAdd q' j)
        rw [Fin.append_left]; exact hρ 0
      · show a ≤ Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.natAdd k' j)
        rw [Fin.append_right]; exact t.cw_ge _ a (fun i => hρ (i + 1)) j

lemma cw_anti : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ), (∀ i, ρ (i + 1) ≤ ρ i) →
    ∀ j l, j ≤ l → c.cw ρ l ≤ c.cw ρ j
  | _, _, _, .last _ => fun _ _ j => j.elim0
  | _, _, _, @Chain.cons _ k' q' _ V t => fun ρ hρ j l hjl => by
      have e : ∀ x, (Chain.cons V t).cw ρ x =
          Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) x := fun x => rfl
      rw [e, e]
      revert hjl
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> intro hjl
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_left, Fin.append_right]
        exact (t.cw_le_zero _ (fun i => hρ (i + 1)) l).trans (hρ 0)
      · exfalso
        rw [Fin.le_iff_val_le_val] at hjl; simp at hjl; omega
      · rw [Fin.append_right, Fin.append_right]
        refine t.cw_anti _ (fun i => hρ (i + 1)) j l ?_
        rw [Fin.le_iff_val_le_val] at hjl ⊢; simpa using hjl

/-! ### The canonical widths and the sandwich state of a chain -/

/-- Inner widths: `r` on the base, `ρ` blockwise on the later bases, `0` on the rest. -/
def winC {k q p : ℕ} (c : Chain k q p) (r : ℝ) (ρ : ℕ → ℝ) : Fin (k + (q + p)) → ℝ :=
  Fin.append (fun _ : Fin k => r) (Fin.append (c.cw ρ) (fun _ : Fin p => (0 : ℝ)))

/-- Outer widths: `R_e` on the base, `R` blockwise on the later bases, `t` on the rest. -/
def woutC {k q p : ℕ} (c : Chain k q p) (Re : ℝ) (R : ℕ → ℝ) (t : ℝ) : Fin (k + (q + p)) → ℝ :=
  Fin.append (fun _ : Fin k => Re) (Fin.append (c.cw R) (fun _ : Fin p => t))

/-- **The sandwich state** of a body at the top level of a chain. -/
def SWc {k q p : ℕ} (c : Chain k q p) (S : CompactConvex (k + (q + p))) (r : ℝ) (ρ R : ℕ → ℝ)
    (Re t : ℝ) : Prop :=
  ∃ (A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ) (hA : IsOrthMat A)
    (z : Fin (k + (q + p)) → ℝ), SW A hA S z (c.winC r ρ) (c.woutC Re R t)

/-- The sum of the outer widths along the plane. -/
noncomputable def psum {k q p : ℕ} (c : Chain k q p) (R : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, c.cw R j + p * t

lemma sum_wout_plane {k q p : ℕ} (c : Chain k q p) (Re : ℝ) (R : ℕ → ℝ) (t : ℝ) :
    ∑ i : Fin (q + p), c.woutC Re R t (Fin.natAdd k i) = c.psum R t := by
  unfold woutC psum
  simp only [Fin.append_right]
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma sum_wout {k q p : ℕ} (c : Chain k q p) (Re : ℝ) (R : ℕ → ℝ) (t : ℝ) :
    ∑ i, c.woutC Re R t i = k * Re + c.psum R t := by
  rw [Fin.sum_univ_add, ← sum_wout_plane c Re R t]
  simp [woutC, Fin.append_left]

/-- The thin radius and the outer radius from the sandwich. -/
lemma thin_outer_of_sw {k q p : ℕ} (c : Chain k q p) {A : Matrix (Fin (k + (q + p)))
    (Fin (k + (q + p))) ℝ} {hA : IsOrthMat A} {S : CompactConvex (k + (q + p))}
    {z Win : Fin (k + (q + p)) → ℝ} {Re t : ℝ} {R : ℕ → ℝ}
    (h : SW A hA S z Win (c.woutC Re R t)) {z₀ : Fin (k + (q + p)) → ℝ}
    (hz₀ : z₀ ∈ (rotCC A hA S).carrier) :
    ThinF (rotCC A hA S) (fP z₀) (2 * c.psum R t) ∧
      ∀ x ∈ S.carrier, ∀ x₀ ∈ S.carrier, eucNorm (x - x₀) ≤ 2 * (k * Re + c.psum R t) := by
  have hd : ∀ w ∈ (rotCC A hA S).carrier, ∀ w' ∈ (rotCC A hA S).carrier, ∀ i,
      |(w - w') i| ≤ 2 * c.woutC Re R t i := by
    intro w hw w' hw' i
    have h1 := h.2 w hw i
    have h2 := h.2 w' hw' i
    have e : (w - w') i = (w - z) i - (w' - z) i := by simp
    rw [e]
    have := abs_sub ((w - z) i) ((w' - z) i)
    linarith
  constructor
  · intro w hw
    refine (eucNorm_le_sum_abs _).trans ?_
    rw [← sum_wout_plane c Re R t, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hd w hw z₀ hz₀ (Fin.natAdd k i)
    simpa [fP] using this
  · intro x hx x₀ hx₀
    rw [← hA.eucNorm_mulVec, mulVec_sub]
    refine (eucNorm_le_sum_abs _).trans ?_
    rw [← sum_wout c Re R t, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hd _ ⟨x, hx, rfl⟩ _ ⟨x₀, hx₀, rfl⟩ i

/-- The tilted disc (with no tilt) from the inner box. -/
lemma tdisc_of_sw {k q p : ℕ} (c : Chain k q p) {A : Matrix (Fin (k + (q + p)))
    (Fin (k + (q + p))) ℝ} {hA : IsOrthMat A} {S : CompactConvex (k + (q + p))}
    {z Wout : Fin (k + (q + p)) → ℝ} {r : ℝ} {ρ : ℕ → ℝ}
    (h : SW A hA S z (c.winC r ρ) Wout) :
    TDisc A hA S z (0 : Matrix (Fin p) (Fin k) ℝ) (0 : Matrix (Fin p) (Fin q) ℝ) r (c.box ρ) := by
  intro u w hu hw
  rw [zero_mulVec, zero_mulVec, add_zero]
  refine h.1 _ fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · rw [winC, Fin.append_left, Fin.append_left]
    exact (abs_apply_le_eucNorm u j).trans hu
  · rw [winC, Fin.append_right, Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact c.coord_of_box ρ w hw j
    · rw [Fin.append_right, Fin.append_right]; simp

/-! ### The numerical conditions -/

/-- **The numerical flag conditions for the sandwich state**, level by level. -/
def NumSW : {k q p : ℕ} → Chain k q p → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → Prop
  | k, _, p, last V => fun r _ R Re t =>
      0 < r ∧ 0 ≤ Re ∧ 0 ≤ t ∧ 2 * (last V).psum R t ≤ V.κ * r ∧
      2 * (k * Re + (last V).psum R t) ≤ V.Θ * V.c * r ∧
      2 * (k * Re + (last V).psum R t) ≤ V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r
  | k, _, p, @cons _ k' q' _ V t => fun r ρ R Re tt =>
      0 < r ∧ (∀ i, 0 ≤ ρ i) ∧ (∀ i, ρ (i + 1) ≤ ρ i) ∧ (∀ i, R (i + 1) ≤ R i) ∧
      (∀ i, tt ≤ R i) ∧ 0 ≤ Re ∧ 0 ≤ tt ∧ (((k' + q') + p : ℕ) : ℝ) * V.s ^ 2 ≤ 1 / 4 ∧
      V.s * ∑ j, (cons V t).cw ρ j ≤ r ∧
      2 * (cons V t).psum R tt ≤ V.κ * r ∧
      2 * (k * Re + (cons V t).psum R tt) ≤ V.Θ * V.c * r ∧
      2 * (k * Re + (cons V t).psum R tt) ≤
        V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r ∧
      t.NumSW (V.β * r / (2 * (2 * (k * Re + (cons V t).psum R tt)) + V.β * r) / 4 * ρ 0)
        (fun i => V.β * r / (2 * (2 * (k * Re + (cons V t).psum R tt)) + V.β * r) / 4 *
          ρ (i + 1))
        (fun i => (5 / 2 + 2 * V.s) * R (i + 1)) ((5 / 2 + 2 * V.s) * R 0)
        ((5 / 2 + 2 * V.s) * tt)

lemma NumSW_r_pos {k q p : ℕ} (c : Chain k q p) {r : ℝ} {ρ R : ℕ → ℝ} {Re t : ℝ}
    (h : c.NumSW r ρ R Re t) : 0 < r := by
  cases c with
  | last V => exact h.1
  | cons V t => exact h.1

set_option maxHeartbeats 4000000 in
/-- **Lemma 12.2 for any number of blocks, intrinsic form.** A body in the sandwich state that
satisfies the numerical conditions lies in the geometric class of the chain. -/
theorem inv_of_sw : {k q p : ℕ} → (c : Chain k q p) → ∀ (S : CompactConvex (k + (q + p)))
    (r : ℝ) (ρ R : ℕ → ℝ) (Re t : ℝ), c.SWc S r ρ R Re t → c.NumSW r ρ R Re t → c.Inv S
  | _, _, _, last V => fun S r ρ R Re t hS hN => by
      obtain ⟨A, hA, z, hSW⟩ := hS
      obtain ⟨hr, hRe, ht, hRF, hBΘ, hBΛ⟩ := hN
      obtain ⟨x, hx⟩ := S.nonempty
      have hz₀ : A *ᵥ x ∈ (rotCC A hA S).carrier := ⟨x, hx, rfl⟩
      obtain ⟨hthin, hB⟩ := (last V).thin_outer_of_sw hSW hz₀
      have hps : 0 ≤ (last V).psum R t := by
        unfold psum; simp; positivity
      exact levelGeo_of (last V) V ((last V).tdisc_of_sw hSW) (mem_univ _) hthin (hB · · x hx) hr
        (by positivity) hRF hBΘ hBΛ (Tail := fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  | _, _, _, @cons k k' q' p V t => fun S r ρ R Re tt hS hN => by
      obtain ⟨A, hA, z, hSW⟩ := hS
      obtain ⟨hr, hρ0, hρ, hR, htR, hRe, htt, hns, hbase, hRF, hBΘ, hBΛ, hNext⟩ := hN
      obtain ⟨x, hx⟩ := S.nonempty
      have hz₀ : A *ᵥ x ∈ (rotCC A hA S).carrier := ⟨x, hx, rfl⟩
      obtain ⟨hthin, hB⟩ := (cons V t).thin_outer_of_sw hSW hz₀
      have hR0 : ∀ i, 0 ≤ R i := fun i => htt.trans (htR i)
      have hps : 0 ≤ (cons V t).psum R tt := by
        unfold psum
        have := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin (k' + q')))) =>
          (cons V t).cw_nonneg R hR0 j
        positivity
      have hs : 0 ≤ V.s := GapSelectorTheorem.s_nonneg V.L.gap
      have h0 := (cons V t).zero_mem_box ρ hρ0
      show LevelGeo V S (fun S' => t.Inv (transportCC rotBlocks S'))
      refine levelGeo_of (cons V t) V ((cons V t).tdisc_of_sw hSW) h0 hthin (hB · · x hx) hr
        (by positivity) hRF hBΘ hBΛ (Tail := fun S' => t.Inv (transportCC rotBlocks S')) ?_
      intro T b hne hT hb hd hDv
      -- the centre is a point of the body
      have hzK : Aᵀ *ᵥ z ∈ S.carrier := by
        obtain ⟨y, hyS, hye⟩ := hSW.1 0 fun i => by
          rw [Pi.zero_apply, abs_zero]
          refine Fin.addCases (fun j => ?_) (fun i => ?_) i
          · rw [winC, Fin.append_left]; exact hr.le
          · rw [winC, Fin.append_right]
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · rw [Fin.append_left]; exact (cons V t).cw_nonneg ρ hρ0 j
            · rw [Fin.append_right]
        rw [orthEquiv_apply, add_zero] at hye
        rw [← hye, hA.transpose_mulVec_mulVec]; exact hyS
      -- the plane widths
      have hWin : ∀ i : Fin ((k' + q') + p), (cons V t).winC r ρ (Fin.natAdd k i) =
          Fin.append ((cons V t).cw ρ) (fun _ : Fin p => (0 : ℝ)) i := by
        intro i; rw [winC, Fin.append_right]
      have hWout : ∀ i : Fin ((k' + q') + p), (cons V t).woutC Re R tt (Fin.natAdd k i) =
          Fin.append ((cons V t).cw R) (fun _ : Fin p => tt) i := by
        intro i; rw [woutC, Fin.append_right]
      have ha0 : ∀ i, 0 ≤ (cons V t).winC r ρ (Fin.natAdd k i) := by
        intro i; rw [hWin]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [Fin.append_left]; exact (cons V t).cw_nonneg ρ hρ0 j
        · rw [Fin.append_right]
      have hanti : ∀ i l, i ≤ l →
          (cons V t).winC r ρ (Fin.natAdd k l) ≤ (cons V t).winC r ρ (Fin.natAdd k i) := by
        intro i l hil
        rw [hWin, hWin]
        revert hil
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> intro hil
        · rw [Fin.append_left, Fin.append_left]
          exact (cons V t).cw_anti ρ hρ i l (by
            rw [Fin.le_iff_val_le_val] at hil ⊢; simpa using hil)
        · rw [Fin.append_left, Fin.append_right]; exact (cons V t).cw_nonneg ρ hρ0 i
        · exfalso; rw [Fin.le_iff_val_le_val] at hil; simp at hil; omega
        · rw [Fin.append_right, Fin.append_right]
      have houta : ∀ i l, i ≤ l →
          (cons V t).woutC Re R tt (Fin.natAdd k l) ≤ (cons V t).woutC Re R tt (Fin.natAdd k i) := by
        intro i l hil
        rw [hWout, hWout]
        revert hil
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> intro hil
        · rw [Fin.append_left, Fin.append_left]
          exact (cons V t).cw_anti R hR i l (by
            rw [Fin.le_iff_val_le_val] at hil ⊢; simpa using hil)
        · rw [Fin.append_left, Fin.append_right]; exact (cons V t).cw_ge R tt htR i
        · exfalso; rw [Fin.le_iff_val_le_val] at hil; simp at hil; omega
        · rw [Fin.append_right, Fin.append_right]
      have hbase' : ∀ j, V.s * ∑ i, (cons V t).winC r ρ (Fin.natAdd k i) ≤
          (cons V t).winC r ρ (Fin.castAdd ((k' + q') + p) j) := by
        intro j
        have hsum : ∑ i, (cons V t).winC r ρ (Fin.natAdd k i) = ∑ j, (cons V t).cw ρ j := by
          simp only [hWin]; rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
        have hr' : (cons V t).winC r ρ (Fin.castAdd ((k' + q') + p) j) = r := by
          rw [winC, Fin.append_left]
        rw [hsum, hr']; exact hbase
      have hβr : 0 < V.β * r := mul_pos V.L.gap.hβ₀ hr
      obtain ⟨μ, c', hμ0, hμ, hμ1, hSW'⟩ := sw_slice hA hSW hs hT hns ha0 hanti hbase' houta hb
        hβr hd (hDv _ hzK) hne
      have hSW'' := sw_transport rotBlocks hSW'
      set B := 2 * (k * Re + (cons V t).psum R tt) with hBdef
      set μ₀ := V.β * r / (2 * B + V.β * r) with hμ₀
      have hμ₀0 : 0 ≤ μ₀ := by
        rw [hμ₀]; exact div_nonneg hβr.le (by positivity)
      refine t.inv_of_sw _ (μ₀ / 4 * ρ 0) (fun i => μ₀ / 4 * ρ (i + 1))
        (fun i => (5 / 2 + 2 * V.s) * R (i + 1)) ((5 / 2 + 2 * V.s) * R 0)
        ((5 / 2 + 2 * V.s) * tt) ⟨_, _, _, sw_mono hSW'' ?_ ?_⟩ hNext
      · -- inner widths
        intro i
        refine Fin.addCases (fun j => ?_) (fun i => ?_) i
        · simp [winC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
          show μ₀ / 4 * ρ 0 ≤ μ / 4 * Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1))
            (Fin.castAdd q' j)
          rw [Fin.append_left]
          exact mul_le_mul_of_nonneg_right (by linarith) (hρ0 0)
        · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
          · simp [winC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
            show t.cw (fun i => μ₀ / 4 * ρ (i + 1)) l ≤ μ / 4 *
              Fin.append (fun _ => ρ 0) (t.cw fun i => ρ (i + 1)) (Fin.natAdd k' l)
            rw [Fin.append_right, t.cw_smul]
            exact mul_le_mul_of_nonneg_right (by linarith)
              (t.cw_nonneg _ (fun i => hρ0 (i + 1)) l)
          · refine Fin.addCases (fun e => ?_) (fun e => ?_) i <;>
              simp [winC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
      · -- outer widths
        intro i
        refine Fin.addCases (fun j => ?_) (fun i => ?_) i
        · simp [woutC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
          show (5 / 2 + 2 * V.s) * Fin.append (fun _ => R 0) (t.cw fun i => R (i + 1))
            (Fin.castAdd q' j) ≤ (5 / 2 + 2 * V.s) * R 0
          rw [Fin.append_left]
        · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
          · simp [woutC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
            show (5 / 2 + 2 * V.s) * Fin.append (fun _ => R 0) (t.cw fun i => R (i + 1))
              (Fin.natAdd k' l) ≤ t.cw (fun i => (5 / 2 + 2 * V.s) * R (i + 1)) l
            rw [Fin.append_right, t.cw_smul]
          · refine Fin.addCases (fun e => ?_) (fun e => ?_) i <;>
              simp [woutC, tvec, rotBlocks, Fin.append_left, Fin.append_right]
            positivity

end FlagChain.Chain
end DefinableSelector
