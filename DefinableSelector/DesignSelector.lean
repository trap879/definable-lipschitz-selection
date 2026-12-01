import DefinableSelector.FlatFrame
import Mathlib.Data.Complex.ExponentialBounds

/-!
# A Steiner-free selector on all bodies

`LevelSelector.Tsel` uses the exact Steiner point twice: as the reference point of the cut
weights and at the last level. The Steiner point is a Gaussian integral of the support function,
so it is not definable in an o-minimal structure. This module replaces both uses by the point
`q(K) = ∑ⱼ wⱼ h_K(uⱼ) uⱼ` of a finite rational design (`RationalDesigns.RationalDesign.eval`),
which is computed from finitely many support-function values.

The design point need not lie in `K`, so the reference point may only carry positive weight on
bodies where `q(K) ∈ K` is guaranteed. `Qsel` arranges this by cutting at one more position than
`Tsel`: on `Sand m (e+1) Λ` it uses the positions `j < min (e+1) (m-1)`.

* If `e + 1 < m`, the position `e` is the cut between `ρ_e` and `ρ_{e+1} = 0`. A body with no
  cut at any position then has `ρ_0 = 0`, so it is a point, and `q` of a point is that point.
* If `e + 1 = m`, a body with no cut is full-dimensional with aspect at most `√m P_{m-1}`, and a
  design of precision `etaRef m Λ` puts `q(K)` inside it (`eval_mem_and_depth`).

`ref_mem` proves this; `qsel_lip` is the induction of `LevelSelector.tsel_lip` with `q` as the
reference point; `steinerFree_selector` is the theorem on all compact convex bodies of `ℝ^m`.

The step selectors (`GapRecursion.stepSel`) already use only design frames, design points and the
tail, and their off-class fallback is the design point. `VerifySteinerFree` checks by a
traversal of the definitions that `Qsel` does not refer to `steinerPoint`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace DesignSelector

open EuclideanGeometry RotatedFrame SliceSandwich LevelClass LevelSelector GapRecursion
  GaussianSteiner RationalDesigns GlueLipschitz LevelTail GapSelectorTheorem

/-! ### The reference design -/

/-- The aspect bound for the reference point of a body without cuts. -/
noncomputable def LamRef (m : ℕ) (Λ : ℝ) : ℝ := max 1 (Real.sqrt m * Pseq m Λ (m - 1))

lemma LamRef_ge (m : ℕ) (Λ : ℝ) : 1 ≤ LamRef m Λ := le_max_left _ _

/-- The precision of the reference design: `4 m η Λ_ref = f_m(Λ_ref)`. -/
noncomputable def etaRef (m : ℕ) (Λ : ℝ) : ℝ :=
  fDepth m (LamRef m Λ) / (4 * m * LamRef m Λ)

lemma etaRef_pos {m : ℕ} (hm : 1 ≤ m) (Λ : ℝ) : 0 < etaRef m Λ := by
  unfold etaRef
  have := fDepth_pos hm (LamRef_ge m Λ)
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have := LamRef_ge m Λ
  positivity

lemma etaRef_spec {m : ℕ} (hm : 1 ≤ m) (Λ : ℝ) :
    4 * (m : ℝ) * etaRef m Λ * LamRef m Λ ≤ fDepth m (LamRef m Λ) := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  have := LamRef_ge m Λ
  unfold etaRef
  apply le_of_eq
  field_simp
  ring

/-- Reference designs exist for every aspect bound. -/
theorem exists_refDesigns {m : ℕ} (hm : 1 ≤ m) :
    Nonempty (∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) :=
  ⟨fun Λ => Classical.choice (exists_Bk_invariant_rational_design hm (etaRef_pos hm Λ))⟩

/-! ### The selector -/

open Classical in
/-- The step of position `j`, with fallback `r` past the last position. -/
noncomputable def stepQ (m : ℕ) (Λ : ℝ) (j : ℕ) (r σ : CompactConvex m → Fin m → ℝ)
    (Reg : CompactConvex m → Prop) : CompactConvex m → Fin m → ℝ :=
  if h : j + 1 < m then stepAt m Λ j h σ Reg else r

/-- **The Steiner-free level-recursive selector.** `Qsel m Q 0 Λ` is the design point of `Q Λ`;
`Qsel m Q (e+1) Λ` is `q(K) + Σ_{j < min(e+1, m-1)} w_j(K) (x_j(K) - q(K))`, where `x_j` is the
step of position `j` with tail `Qsel m Q (e-j) Λ` on the class `Sand m (e-j) Λ`. Every level uses
the same aspect `Λ`: a slice is re-framed in its own frame (`sand_shrink`), so its aspect does not
grow along the recursion. -/
noncomputable def Qsel (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) :
    ℕ → ℝ → CompactConvex m → Fin m → ℝ
  | 0, Λ => (Q Λ).eval
  | e + 1, Λ => fun S => (Q Λ).eval S + ∑ j ∈ range (min (e + 1) (m - 1)),
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (stepQ m Λ j (Q Λ).eval (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) S - (Q Λ).eval S)
termination_by e => e
decreasing_by omega

lemma Qsel_zero (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) (Λ : ℝ) :
    Qsel m Q 0 Λ = (Q Λ).eval := by rw [Qsel]

lemma Qsel_succ (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) (e : ℕ) (Λ : ℝ)
    (S : CompactConvex m) :
    Qsel m Q (e + 1) Λ S = (Q Λ).eval S + ∑ j ∈ range (min (e + 1) (m - 1)),
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (stepQ m Λ j (Q Λ).eval (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) S - (Q Λ).eval S) := by
  rw [Qsel]

/-! ### Sandwich facts -/

section Frame

variable {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {hA : IsOrthMat A} {S : CompactConvex N}
  {c : Fin N → ℝ} {lo hi : ℕ → ℝ}

/-- A body sandwiched with outer widths `0` is the point `Aᵀ c`. -/
lemma sw_point (h : SW A hA S c (fun x => lo x) (fun x => hi x)) (h0 : ∀ i, hi i = 0) :
    ∀ x ∈ S.carrier, x = Aᵀ *ᵥ c := by
  intro x hx
  have hz : A *ᵥ (x - Aᵀ *ᵥ c) = 0 := by
    funext i
    have := sw_out h x hx i
    rw [h0] at this
    exact abs_nonpos_iff.mp this
  have : x - Aᵀ *ᵥ c = 0 := by
    rw [← hA.transpose_mulVec_mulVec (x - Aᵀ *ᵥ c), hz, mulVec_zero]
  exact sub_eq_zero.mp this

/-- A body sandwiched with inner widths at least `r` contains the ball of radius `r` at `Aᵀ c`. -/
lemma sw_ball (h : SW A hA S c (fun x => lo x) (fun x => hi x)) {r : ℝ}
    (hr : ∀ i : Fin N, r ≤ lo i) : closedEucBall (Aᵀ *ᵥ c) r ⊆ S.carrier := by
  intro x hx
  have hx' : eucNorm (x - Aᵀ *ᵥ c) ≤ r := hx
  set y := A *ᵥ (x - Aᵀ *ᵥ c) with hy
  have hyi : ∀ i, |y i| ≤ lo i := fun i =>
    (abs_apply_le_eucNorm y i).trans (by rw [hy, hA.eucNorm_mulVec]; exact hx'.trans (hr i))
  have := sw_in h y hyi
  rwa [hy, hA.transpose_mulVec_mulVec, add_sub_cancel] at this

/-- A sandwiched body has diameter at most `√N · 2 hi_0`. -/
lemma sw_diam (h : SW A hA S c (fun x => lo x) (fun x => hi x)) (hhi : Antitone hi)
    (hhi0 : 0 ≤ hi 0) : EucDiamLe S (Real.sqrt N * (2 * hi 0)) := by
  intro x hx y hy
  rw [← hA.eucNorm_mulVec]
  have e : A *ᵥ (x - y) = A *ᵥ (x - Aᵀ *ᵥ c) - A *ᵥ (y - Aᵀ *ᵥ c) := by
    rw [← mulVec_sub]; abel_nf
  rw [e]
  refine eucNorm_le_sqrt_card_mul (by linarith) fun i => ?_
  have h1 := sw_out h x hx i
  have h2 := sw_out h y hy i
  have h3 : hi i ≤ hi 0 := hhi (Nat.zero_le _)
  calc |(A *ᵥ (x - Aᵀ *ᵥ c) - A *ᵥ (y - Aᵀ *ᵥ c)) i|
      ≤ |(A *ᵥ (x - Aᵀ *ᵥ c)) i| + |(A *ᵥ (y - Aᵀ *ᵥ c)) i| := by
        rw [Pi.sub_apply]; exact abs_sub _ _
    _ ≤ hi i + hi i := add_le_add h1 h2
    _ ≤ 2 * hi 0 := by linarith

end Frame

/-- The design point of a one-point body lies in it. -/
lemma eval_mem_point {m : ℕ} {η : ℝ} (Qd : RationalDesign m η) {K : CompactConvex m}
    {p : Fin m → ℝ} (hp : ∀ x ∈ K.carrier, x = p) : Qd.eval K ∈ K.carrier := by
  rw [Qd.eval_singleton K p hp]
  obtain ⟨x, hx⟩ := K.nonempty
  rwa [← hp x hx]

/-- A body of `Sand m 0 Λ` is a point. -/
lemma sand_zero_point {m : ℕ} {Λ : ℝ} {K : CompactConvex m} (hK : Sand m 0 Λ K) :
    ∃ p, ∀ x ∈ K.carrier, x = p := by
  obtain ⟨A, hA, c, lo, hi, -, -, -, -, -, hzero, hSW⟩ := hK
  exact ⟨_, sw_point hSW fun i => hzero i (Nat.zero_le _)⟩

/-! ### The weights without cuts -/

/-- With no cut before `N` and `ρ_N = 0`, every `ρ_{N-d}` vanishes. -/
lemma back_zero {A : ℕ → ℝ} {ρ : ℕ → ℝ} (hA : ∀ i, 0 < A i) (hρ0 : ∀ i, 0 ≤ ρ i) {N : ℕ}
    (hN : ρ N = 0) (hlt : ∀ i < N, chiSeq A lamC ρ i < 1) : ∀ d ≤ N, ρ (N - d) = 0
  | 0, _ => by simpa using hN
  | d + 1, hd => by
      have ih := back_zero hA hρ0 hN hlt d (by omega)
      have hi : N - (d + 1) + 1 = N - d := by omega
      have h := hlt (N - (d + 1)) (by omega)
      unfold chiSeq at h
      rcases cutW_lt_one (hA (N - (d + 1))) lamC_gt (hρ0 _) h with ⟨-, ha⟩ | ⟨hb, -⟩
      · exact ha
      · rw [hi, ih] at hb; exact absurd hb (lt_irrefl 0)

/-- With no cut before `N` and `ρ_N > 0`: `P_0 ρ_0 ≤ P_N ρ_N`. -/
lemma fwd_bound {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ0 : 0 < Λ) {ρ : ℕ → ℝ} (hρa : Antitone ρ)
    (hρ0 : ∀ i, 0 ≤ ρ i) {N : ℕ} (hN : 0 < ρ N)
    (hlt : ∀ i < N, chiSeq (Aseq m Λ) lamC ρ i < 1) :
    Pseq m Λ 0 * ρ 0 ≤ Pseq m Λ N * ρ N := by
  have hstep : ∀ i < N, ρ i ≤ lamC * Aseq m Λ i * ρ (i + 1) := fun i hi => by
    have hb : 0 < ρ (i + 1) := lt_of_lt_of_le hN (hρa (show i + 1 ≤ N by omega))
    have h := hlt i hi
    unfold chiSeq at h
    rcases cutW_lt_one (Aseq_pos hm hΛ0 i) lamC_gt (hρ0 (i + 1)) h with ⟨hb0, -⟩ | ⟨-, hab⟩
    · exact absurd hb0 hb.ne'
    · rw [div_lt_iff₀ hb] at hab; exact hab.le
  have key : ∀ i, i ≤ N → Pseq m Λ 0 * ρ 0 ≤ Pseq m Λ i * ρ i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := mul_le_mul_of_nonneg_left (hstep i (by omega)) (Pseq_nonneg hm hΛ0 i)
        have e : Pseq m Λ (i + 1) = Pseq m Λ i * (lamC * Aseq m Λ i) := Pseq_succ m Λ i
        rw [e]
        calc Pseq m Λ 0 * ρ 0 ≤ Pseq m Λ i * ρ i := h1
          _ ≤ Pseq m Λ i * (lamC * Aseq m Λ i * ρ (i + 1)) := h2
          _ = Pseq m Λ i * (lamC * Aseq m Λ i) * ρ (i + 1) := by ring
  exact key N le_rfl

/-- A positive rest weight means no cut before `N`. -/
lemma lt_one_of_rest {χ : ℕ → ℝ} (hχ : ∀ i, 0 ≤ χ i ∧ χ i ≤ 1) {N : ℕ} (h : 0 < rest χ N) :
    ∀ i < N, χ i < 1 := fun i hi => by
  have hP : ∏ i ∈ range N, (1 - χ i) ≠ 0 := h.ne'
  have := Finset.prod_ne_zero_iff.mp hP i (mem_range.mpr hi)
  exact lt_of_le_of_ne (hχ i).2 (fun h1 => this (by rw [h1, sub_self]))

set_option maxHeartbeats 1000000 in
/-- **The reference point lies in every body that keeps a positive rest weight.** -/
theorem ref_mem {m e : ℕ} (hm : 1 ≤ m) (hem : e + 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (Qd : RationalDesign m (etaRef m Λ)) {K : CompactConvex m} (hK : Sand m (e + 1) Λ K)
    (hr : 0 < rest (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) (min (e + 1) (m - 1))) :
    Qd.eval K ∈ K.carrier := by
  obtain ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi, hfat, hzero, hSW⟩ := hK
  have hΛ0 : 0 < Λ := by linarith
  have hsq : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  set N := min (e + 1) (m - 1) with hNdef
  set ρ := rhoSeq m K with hρdef
  have hρ0 : ∀ i, 0 ≤ ρ i := rhoSeq_nonneg hm K
  have hρa : Antitone ρ := rhoSeq_anti hm K
  have hρlo : ∀ i, i + 1 ≤ m → lo i ≤ ρ i := fun i hi1 => by
    rw [hρdef, rhoSeq_eq K hi1]; exact sw_rho_lo hlo hlo0 hSW (by omega)
  have hρhi : ∀ i, i + 1 ≤ m → ρ i ≤ Real.sqrt m * hi i := fun i hi1 => by
    rw [hρdef, rhoSeq_eq K hi1]; exact sw_rho_hi hhi hSW (by omega)
  have hlt := lt_one_of_rest (chiSeq_mem (Aseq m Λ) lamC ρ) hr
  have hNm : N + 1 ≤ m := by omega
  rcases (hρ0 N).lt_or_eq with hρN | hρN
  · -- full-dimensional and fat
    have hNe : N = m - 1 := by
      by_contra hne
      have he1 : e + 1 < m := by omega
      have hN' : N = e + 1 := by omega
      have := hρhi (e + 1) (by omega)
      rw [hzero (e + 1) le_rfl, mul_zero, ← hN'] at this
      linarith
    have hfwd := fwd_bound hm hΛ0 hρa hρ0 hρN hlt
    have hρNhi : ρ N ≤ Real.sqrt m * Λ * lo N := by
      calc ρ N ≤ Real.sqrt m * hi N := hρhi N hNm
        _ ≤ Real.sqrt m * (Λ * lo N) := mul_le_mul_of_nonneg_left (hfat N) hsq.le
        _ = Real.sqrt m * Λ * lo N := by ring
    have hD : 0 < Real.sqrt m * Λ := mul_pos hsq hΛ0
    have hloN : 0 < lo N := by
      by_contra hneg
      push_neg at hneg
      have : Real.sqrt m * Λ * lo N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hneg
      linarith
    have hPN := Pseq_nonneg hm hΛ0 N
    have hfat0 : hi 0 ≤ Pseq m Λ N * lo N := by
      have h0 : Pseq m Λ 0 = Λ * (Real.sqrt m * Λ) := Pseq_zero m Λ
      have h1 : Λ * (Real.sqrt m * Λ) * ρ 0 ≤ Pseq m Λ N * (Real.sqrt m * Λ * lo N) := by
        rw [← h0]; exact hfwd.trans (mul_le_mul_of_nonneg_left hρNhi hPN)
      have h2 : Λ * ρ 0 ≤ Pseq m Λ N * lo N := by
        have : (Real.sqrt m * Λ) * (Λ * ρ 0) ≤ (Real.sqrt m * Λ) * (Pseq m Λ N * lo N) := by
          linarith [h1]
        exact le_of_mul_le_mul_left this hD
      calc hi 0 ≤ Λ * lo 0 := hfat 0
        _ ≤ Λ * ρ 0 := mul_le_mul_of_nonneg_left (hρlo 0 (by omega)) hΛ0.le
        _ ≤ Pseq m Λ N * lo N := h2
    have hball : closedEucBall (Aᵀ *ᵥ c) (lo N) ⊆ K.carrier :=
      sw_ball hSW fun i => hlo (show (i : ℕ) ≤ N by omega)
    have hhi0 : 0 ≤ hi 0 := (hlo0 0).trans (hlohi 0)
    have hdiam : EucDiamLe K (2 * LamRef m Λ * lo N) := by
      intro x hx y hy
      refine (sw_diam hSW hhi hhi0 x hx y hy).trans ?_
      have hL : Real.sqrt m * Pseq m Λ N ≤ LamRef m Λ := by
        rw [hNe]; exact le_max_right _ _
      calc Real.sqrt m * (2 * hi 0) ≤ Real.sqrt m * (2 * (Pseq m Λ N * lo N)) :=
            mul_le_mul_of_nonneg_left (by linarith) hsq.le
        _ = 2 * (Real.sqrt m * Pseq m Λ N) * lo N := by ring
        _ ≤ 2 * LamRef m Λ * lo N := by
            apply mul_le_mul_of_nonneg_right _ hloN.le; linarith
    exact (Qd.eval_mem_and_depth hm K hloN (LamRef_ge m Λ) hball hdiam (etaRef_spec hm Λ)).2
  · -- a point
    have h0 := back_zero (Aseq_pos hm hΛ0) hρ0 hρN.symm hlt N le_rfl
    rw [Nat.sub_self] at h0
    have hlo00 : lo 0 = 0 := le_antisymm (h0 ▸ hρlo 0 (by omega)) (hlo0 0)
    have hhi00 : ∀ i, hi i = 0 := fun i => by
      have := hfat i
      have : lo i ≤ lo 0 := hlo (Nat.zero_le i)
      have := hlohi i
      have := hlo0 i
      nlinarith
    exact eval_mem_point Qd (sw_point hSW hhi00)

/-- **The reference point is near the Steiner point** on a body with a positive weight at
position `j`: `|st(K) - q(K)| ≤ 2 m η √m 2 P_j ρ_j`. -/
theorem ref_near {m e : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (Qd : RationalDesign m (etaRef m Λ)) {K : CompactConvex m} (hK : Sand m (e + 1) Λ K)
    {j : ℕ} (hjm : j + 1 < m) (hw : 0 < wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j) :
    eucNorm (steinerPoint K - Qd.eval K) ≤
      2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j)) * rhoSeq m K j := by
  obtain ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi, hfat, hzero, hSW⟩ := hK
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨-, hRe, -⟩ := weight_facts hm hΛ hlo hhi hlo0 hfat hSW hjm hw
  have hlj : lo j ≤ rhoSeq m K j := by
    rw [rhoSeq_eq K (by omega)]; exact sw_rho_lo hlo hlo0 hSW (by omega)
  have hhi0 : 0 ≤ hi 0 := (hlo0 0).trans (hlohi 0)
  have hPj := Pseq_nonneg hm hΛ0 j
  have hρj := rhoSeq_nonneg hm K j
  have hsq := Real.sqrt_nonneg (m : ℝ)
  set D := Real.sqrt m * (2 * Pseq m Λ j) * rhoSeq m K j with hD
  have hdiam : EucDiamLe K D := by
    intro x hx y hy
    refine (sw_diam hSW hhi hhi0 x hx y hy).trans ?_
    have : hi 0 ≤ Pseq m Λ j * rhoSeq m K j :=
      hRe.trans (mul_le_mul_of_nonneg_left hlj hPj)
    rw [hD]
    calc Real.sqrt m * (2 * hi 0) ≤ Real.sqrt m * (2 * (Pseq m Λ j * rhoSeq m K j)) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq
      _ = Real.sqrt m * (2 * Pseq m Λ j) * rhoSeq m K j := by ring
  have h := Qd.eval_sub_steinerPoint_le K (by rw [hD]; positivity) hdiam
  rw [← eucNorm_neg, neg_sub] at h
  calc eucNorm (steinerPoint K - Qd.eval K) ≤ 2 * (m : ℝ) * etaRef m Λ * D := h
    _ = _ := by rw [hD]; ring

/-! ### Convex combinations -/

/-- `comb_mem` with the reference point needed only when it keeps a positive weight. -/
lemma comb_mem' {m : ℕ} {s : Set (Fin m → ℝ)} (hs : Convex ℝ s) (hne : s.Nonempty)
    {st : Fin m → ℝ} (N : ℕ) (w : ℕ → ℝ) (x : ℕ → Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∑ j ∈ range N, w j ≤ 1) (hst : 0 < 1 - ∑ j ∈ range N, w j → st ∈ s)
    (hx : ∀ j < N, 0 < w j → x j ∈ s) : st + ∑ j ∈ range N, w j • (x j - st) ∈ s := by
  by_cases h : 0 < 1 - ∑ j ∈ range N, w j
  · exact comb_mem hs (hst h) N w x hw0 hw1 hx
  · obtain ⟨p, hp⟩ := hne
    have h1 : ∑ j ∈ range N, w j = 1 := by linarith
    have e : st + ∑ j ∈ range N, w j • (x j - st) = p + ∑ j ∈ range N, w j • (x j - p) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
      abel
    rw [e]; exact comb_mem hs hp N w x hw0 hw1 hx

/-! ### The induction -/

/-- The design point is a Lipschitz tail on the one-point class `Sand m 0 Λ`. -/
lemma lipTail_ref {m : ℕ} (hm : 1 ≤ m) (Λ : ℝ) (Qd : RationalDesign m (etaRef m Λ)) :
    LipTail m Qd.eval (Sand m 0 Λ) (steinerConst m + m * etaRef m Λ) where
  hC := add_nonneg (steinerConst_nonneg m)
    (mul_nonneg (Nat.cast_nonneg m) (etaRef_pos hm Λ).le)
  reg := fun S a hS => sand_translate hS a
  trans := Qd.eval_translate
  lip := fun _ _ _ _ _ hd hH => Qd.eval_lipschitz hd (etaRef_pos hm Λ).le hH
  mem := fun S hS => by
    obtain ⟨p, hp⟩ := sand_zero_point hS
    exact eval_mem_point Qd hp

/-! ### One aspect for every level -/

open PolyBounds LevelPoly GapSelectorDesign

lemma LipTail_mono {m : ℕ} {σ : CompactConvex m → Fin m → ℝ} {Reg : CompactConvex m → Prop}
    {C C' : ℝ} (h : LipTail m σ Reg C) (hCC : C ≤ C') : LipTail m σ Reg C' where
  hC := h.hC.trans hCC
  reg := h.reg
  trans := h.trans
  lip := fun S S' d hS hS' hd hH =>
    (h.lip S S' d hS hS' hd hH).trans (mul_le_mul_of_nonneg_right hCC hd)
  mem := h.mem

lemma sand_mono {m d : ℕ} {Λ₁ Λ₂ : ℝ} (h12 : Λ₁ ≤ Λ₂) {K : CompactConvex m}
    (hK : Sand m d Λ₁ K) : Sand m d Λ₂ K := by
  obtain ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi, hfat, hzero, hSW⟩ := hK
  exact ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi,
    fun i => (hfat i).trans (mul_le_mul_of_nonneg_right h12 (hlo0 i)), hzero, hSW⟩

/-- **The aspect of a sandwich is not intrinsic.** A body sandwiched with any aspect and no outer
width from position `d` on is also sandwiched, in its own frame (`FlatFrame.all_sand`), with
aspect `4 m³` and no outer width from position `d` on: `ρ_{d+1}` vanishes, so the inner widths of
the new frame vanish from position `d` on. -/
theorem sand_shrink {m d : ℕ} {Λ' : ℝ} {K : CompactConvex m} (hK : Sand m d Λ' K) :
    Sand m d (4 * (m : ℝ) ^ 3) K := by
  obtain ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi, hfat, hzero, hSW⟩ := hK
  obtain ⟨A', hA', c', lo', hi', hlo', hhi', hlo0', hlohi', hfat', hzero', hSW'⟩ :=
    FlatFrame.all_sand m K
  refine ⟨A', hA', c', lo', hi', hlo', hhi', hlo0', hlohi', hfat', fun i hdi => ?_, hSW'⟩
  by_cases hdm : d < m
  · have h1 : MinMaxWidth.rhoW K (d + 1) ≤ Real.sqrt m * hi d := sw_rho_hi hhi hSW hdm
    rw [hzero d le_rfl, mul_zero] at h1
    have h2 : lo' d ≤ MinMaxWidth.rhoW K (d + 1) := sw_rho_lo hlo' hlo0' hSW' hdm
    have h3 : lo' i ≤ lo' d := hlo' hdi
    have h0 : lo' i = 0 := le_antisymm (by linarith) (hlo0' i)
    have h4 := hfat' i
    rw [h0, mul_zero] at h4
    exact le_antisymm h4 ((hlo0' i).trans (hlohi' i))
  · exact hzero' i (by omega)

/-- The step class is monotone in the tail class. -/
lemma stepCls_mono {m : ℕ} {Λ : ℝ} {j : ℕ} {hj : j + 1 < m} {Reg Reg' : CompactConvex m → Prop}
    (hR : ∀ S, Reg S → Reg' S) {K : CompactConvex m} (hK : stepCls m Λ j hj Reg K) :
    stepCls m Λ j hj Reg' K := by
  unfold stepCls StepReg regT at *
  exact ⟨hK.1, fun h => hR _ (hK.2 h)⟩

lemma one_le_four_m3 {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ 4 * (m : ℝ) ^ 3 := by
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have := one_le_pow₀ (n := 3) this
  linarith

/-- **A body with a positive weight lies in the step class of its position, with the same
aspect for the tail** when `Λ ≥ 4 m³`. -/
theorem weight_cls_fix {m e : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 4 * (m : ℝ) ^ 3 ≤ Λ)
    {K : CompactConvex m} (hK : Sand m (e + 1) Λ K) {j : ℕ} (hj : j ≤ e) (hjm : j + 1 < m)
    (hw : 0 < wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j) :
    stepCls m Λ j hjm (Sand m (e - j) Λ) K :=
  stepCls_mono (fun _ hS => sand_mono hΛ (sand_shrink hS))
    (weight_cls hm ((one_le_four_m3 hm).trans hΛ) hK hj hjm hw)

/-! ### The level parameters along the positions -/

/-- The thin-gap factors are nonincreasing. -/
lemma gam_anti (m : ℕ) (Λ : ℝ) (i : ℕ) :
    ∀ d (h : i + d + 1 < m), gamV (lev m Λ (i + d) h) ≤ gamV (lev m Λ i (by omega))
  | 0, _ => le_rfl
  | d + 1, h => (gam_succ_le m Λ (i + d) h).trans (gam_anti m Λ i d (by omega))

lemma gam_le_of_le (m : ℕ) (Λ : ℝ) {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < m) :
    gamV (lev m Λ j hj) ≤ gamV (lev m Λ i (by omega)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact gam_anti m Λ i d hj

lemma gam_le_eighth (m : ℕ) (Λ : ℝ) {j : ℕ} (hj : j + 1 < m) : gamV (lev m Λ j hj) ≤ 1 / 8 := by
  have hκ := (lev_ok m Λ j hj).κh
  have hκ0 := (lev_ok m Λ j hj).κpos
  unfold gamV
  have h1 : (1 : ℝ) ≤ (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (((0 + (m - (j + 1)) : ℕ) : ℝ)) := Nat.cast_nonneg _
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma sqrt_m_ge_one {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ Real.sqrt m := by
  rw [Real.one_le_sqrt]; exact_mod_cast hm

lemma sqrt_m_le {m : ℕ} (hm : 1 ≤ m) : Real.sqrt m ≤ (m : ℝ) := by
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

lemma Aseq_mono {m : ℕ} {Λ : ℝ} (hΛ : 0 < Λ) {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < m) :
    Aseq m Λ i ≤ Aseq m Λ j := by
  rw [Aseq_eq m Λ i (by omega), Aseq_eq m Λ j hj]
  have hγ := gamV_pos (lev_ok m Λ j hj)
  exact div_le_div_of_nonneg_left (by positivity) hγ (gam_le_of_le m Λ hij hj)

lemma Aseq_ge {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) {j : ℕ} (hj : j + 1 < m) :
    8 ≤ Aseq m Λ j := by
  rw [Aseq_eq m Λ j hj]
  have hγ := gamV_pos (lev_ok m Λ j hj)
  have hγ8 := gam_le_eighth m Λ hj
  have hs := sqrt_m_ge_one hm
  rw [le_div_iff₀ hγ]
  have : 1 ≤ Λ * (Real.sqrt m * Λ) :=
    one_le_mul_of_one_le_of_one_le hΛ (one_le_mul_of_one_le_of_one_le hs hΛ)
  nlinarith

lemma Aseq_half {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (j : ℕ) : 1 / 2 ≤ Aseq m Λ j := by
  by_cases hj : j + 1 < m
  · linarith [Aseq_ge hm hΛ hj]
  · unfold Aseq thrA; rw [dif_neg hj]; norm_num

lemma Pseq_pos {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) : ∀ j, 0 < Pseq m Λ j
  | 0 => by
      rw [Pseq_zero]; have := sqrt_m_ge_one hm; positivity
  | j + 1 => by
      rw [Pseq_succ]
      have := Pseq_pos hm hΛ j
      have := Aseq_half hm hΛ j
      have : (0 : ℝ) < lamC := by unfold lamC; norm_num
      positivity

lemma Pseq_le_succ {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) (j : ℕ) :
    Pseq m Λ j ≤ Pseq m Λ (j + 1) := by
  rw [Pseq_succ]
  have h1 := Pseq_pos hm hΛ j
  have h2 := Aseq_half hm hΛ j
  have : 1 ≤ lamC * Aseq m Λ j := by unfold lamC; linarith
  nlinarith

lemma Pseq_mono {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) {i j : ℕ} (hij : i ≤ j) :
    Pseq m Λ i ≤ Pseq m Λ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (Pseq_le_succ hm hΛ (i + d))

/-! ### The polynomial constants -/

/-- The bound on one product `C_χ(A_i) E_j` of the cross term. -/
noncomputable def Wpoly (m : ℕ) (Λ : ℝ) : ℝ := 1312 * Λ ^ 2 * (m : ℝ) ^ 2 * Gof m ^ 2 + 2

/-- The additive constant of one level. -/
noncomputable def Bpoly (m : ℕ) (Λ : ℝ) : ℝ :=
  2 * Gof m + 10 * Gof m ^ 2 + (m : ℝ) ^ 2 * Wpoly m Λ

/-- The Lipschitz bound of `Qsel m Q e Λ`: `(1 + 1/m)^e (G + e B)`. -/
noncomputable def Cpoly (m : ℕ) (Λ : ℝ) (e : ℕ) : ℝ :=
  (1 + 1 / (m : ℝ)) ^ e * (Gof m + e * Bpoly m Λ)

lemma Wpoly_nonneg (m : ℕ) (Λ : ℝ) : 0 ≤ Wpoly m Λ := by unfold Wpoly Gof; positivity

lemma Bpoly_nonneg (m : ℕ) (Λ : ℝ) : 0 ≤ Bpoly m Λ := by
  have := Wpoly_nonneg m Λ; unfold Bpoly Gof; positivity

lemma Cpoly_nonneg (m : ℕ) (Λ : ℝ) (e : ℕ) : 0 ≤ Cpoly m Λ e := by
  have := Bpoly_nonneg m Λ; unfold Cpoly Gof; positivity

lemma Cpoly_mono (m : ℕ) (Λ : ℝ) {e e' : ℕ} (h : e ≤ e') : Cpoly m Λ e ≤ Cpoly m Λ e' := by
  unfold Cpoly
  have hB := Bpoly_nonneg m Λ
  have h1 : (1 : ℝ) ≤ 1 + 1 / (m : ℝ) := by have : 0 ≤ 1 / (m : ℝ) := by positivity
                                            linarith
  have h2 : (1 + 1 / (m : ℝ)) ^ e ≤ (1 + 1 / (m : ℝ)) ^ e' := pow_le_pow_right₀ h1 h
  have h3 : Gof m + e * Bpoly m Λ ≤ Gof m + e' * Bpoly m Λ := by
    have : (e : ℝ) ≤ e' := by exact_mod_cast h
    nlinarith
  have h4 : 0 ≤ Gof m + e * Bpoly m Λ := by unfold Gof; positivity
  exact mul_le_mul h2 h3 h4 (by positivity)

lemma Cpoly_step (m : ℕ) (Λ : ℝ) (e : ℕ) :
    (1 + 1 / (m : ℝ)) * Cpoly m Λ e + Bpoly m Λ ≤ Cpoly m Λ (e + 1) := by
  unfold Cpoly
  have hB := Bpoly_nonneg m Λ
  have h1 : (1 : ℝ) ≤ 1 + 1 / (m : ℝ) := by have : 0 ≤ 1 / (m : ℝ) := by positivity
                                            linarith
  have h2 : (1 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ (e + 1) := one_le_pow₀ h1
  have e1 : (1 + 1 / (m : ℝ)) ^ (e + 1) * (Gof m + ((e + 1 : ℕ) : ℝ) * Bpoly m Λ) =
      (1 + 1 / (m : ℝ)) * ((1 + 1 / (m : ℝ)) ^ e * (Gof m + e * Bpoly m Λ)) +
        (1 + 1 / (m : ℝ)) ^ (e + 1) * Bpoly m Λ := by
    push_cast; ring
  rw [e1]
  nlinarith

/-- The reference constant `c_m + m η_ref` is at most `G`. -/
lemma cref_le {m : ℕ} (hm : 1 ≤ m) (Λ : ℝ) :
    steinerConst m + m * etaRef m Λ ≤ Gof m := by
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : steinerConst m ≤ (m : ℝ) := (steinerConst_le_sqrt m).trans (sqrt_m_le hm)
  have h2 : (m : ℝ) * etaRef m Λ ≤ 1 := by
    unfold etaRef
    have hL := LamRef_ge m Λ
    have hf := fDepth_le_quarter hm hL
    have hf0 := fDepth_pos hm hL
    rw [mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  have hG := Gof_ge (M := m) hm 1 (by norm_num)
  simp only [pow_one] at hG
  linarith

set_option maxHeartbeats 1000000 in
/-- **The cross-term products are polynomial.** For `i ≤ j` and position `j` in range, the weight
constant of position `i` times the proximity constant of position `j` is at most `W(m, Λ)`. -/
theorem cross_le {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 < m) :
    Cchi (Aseq m Λ i) lamC *
      (2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1))) (lev m Λ j hj).η 1
          (lev m Λ j hj).s (lev m Λ j hj).κ (lev m Λ j hj).κd
          ((lev m Λ j hj).Θ * ((lev m Λ j hj).c * (1 + (lev m Λ j hj).κ))) +
        2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j))) ≤ Wpoly m Λ := by
  have hm' : (j + 1) + (0 + (m - (j + 1))) = m := by omega
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hΛ0 : 0 < Λ := by linarith
  have hsq := sqrt_m_ge_one hm
  have hsqm := sqrt_m_le hm
  set V := lev m Λ j hj with hV
  set γi := gamV (lev m Λ i (by omega)) with hγi
  set γj := gamV V with hγj
  have hγi0 : 0 < γi := gamV_pos (lev_ok m Λ i (by omega))
  have hγj0 : 0 < γj := gamV_pos (lev_ok m Λ j hj)
  have hγji : γj ≤ γi := gam_le_of_le m Λ hij hj
  have hγj8 : γj ≤ 1 / 8 := gam_le_eighth m Λ hj
  set G := Gof m with hG
  have hG1 : 1 ≤ G := Gof_one_le hm
  -- the threshold of position `i`
  set Ai := Aseq m Λ i with hAi
  have hAi_eq : Ai = Λ * (Real.sqrt m * Λ) / γi := Aseq_eq m Λ i (by omega)
  have hCchi : Cchi Ai lamC = 16 + 80 * Ai := by unfold Cchi lamC; ring
  have hAi8 : 8 ≤ Ai := Aseq_ge hm hΛ (by omega)
  -- the proximity part: `2 proxAT_j ≤ 16 G² m γ_j`
  have hpx := proxAT_le_poly (lev_ok m Λ j hj) (lev_poly m Λ j hj)
  rw [hm'] at hpx
  have hκ : V.κ = 4 * ((((0 + (m - (j + 1)) : ℕ) : ℝ) + 1)) * γj := by
    rw [hγj]; unfold gamV; field_simp
  have hn1 : (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by
    have : (0 + (m - (j + 1)) : ℕ) + 1 ≤ m := by omega
    exact_mod_cast this
  have hP1 : 2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1))) V.η 1 V.s V.κ
      V.κd (V.Θ * (V.c * (1 + V.κ))) ≤ 16 * G ^ 2 * (m : ℝ) * γj := by
    have h1 : V.κ ≤ 4 * (m : ℝ) * γj := by
      rw [hκ]; exact mul_le_mul_of_nonneg_right (by linarith) hγj0.le
    have h2 : 2 * G ^ 2 * V.κ ≤ 2 * G ^ 2 * (4 * (m : ℝ) * γj) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hm']
    linarith
  have hP0 : 0 ≤ 2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1))) V.η 1
      V.s V.κ V.κd (V.Θ * (V.c * (1 + V.κ))) := by
    have hP := V.L.gap
    have := proxAT_nonneg (m := (j + 1) + (0 + (m - (j + 1)))) (k := j + 1)
      (n := 0 + (m - (j + 1))) hP.hη zero_le_one (s_nonneg hP) hP.hκ hP.hκd
      (Λ := V.Θ * (V.c * (1 + V.κ)))
      (by have := hP.hΘ; have := hP.hc; have := hP.hκ; positivity)
    linarith
  -- (16 + 80 A_i) · 16 G² m γ_j ≤ 1312 Λ² m² G²
  have hX1 : (16 + 80 * Ai) * (16 * G ^ 2 * (m : ℝ) * γj) ≤ 1312 * Λ ^ 2 * (m : ℝ) ^ 2 * G ^ 2 := by
    have hAγ : Ai * γj ≤ Λ * (Real.sqrt m * Λ) := by
      rw [hAi_eq, div_mul_eq_mul_div, div_le_iff₀ hγi0]
      exact mul_le_mul_of_nonneg_left hγji (by positivity)
    have hΛ2 : Λ * (Real.sqrt m * Λ) ≤ Λ ^ 2 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqm (show 0 ≤ Λ ^ 2 by positivity)
      nlinarith
    have hγG' : 256 * G ^ 2 * (m : ℝ) * γj ≤ 256 * G ^ 2 * (m : ℝ) * (1 / 8) :=
      mul_le_mul_of_nonneg_left hγj8 (by positivity)
    have hAG2 : 1280 * G ^ 2 * (m : ℝ) * (Ai * γj) ≤ 1280 * G ^ 2 * (m : ℝ) * (Λ ^ 2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (hAγ.trans hΛ2) (by positivity)
    have hm2 : (m : ℝ) ≤ Λ ^ 2 * (m : ℝ) ^ 2 := by
      have hΛ1 : (1 : ℝ) ≤ Λ ^ 2 := one_le_pow₀ hΛ
      have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hM
      calc (m : ℝ) ≤ (m : ℝ) ^ 2 := hmm
        _ = 1 * (m : ℝ) ^ 2 := by ring
        _ ≤ Λ ^ 2 * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hΛ1 (by positivity)
    have hmG : 32 * G ^ 2 * (m : ℝ) ≤ 32 * G ^ 2 * (Λ ^ 2 * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    have e : (16 + 80 * Ai) * (16 * G ^ 2 * (m : ℝ) * γj) =
        256 * G ^ 2 * (m : ℝ) * γj + 1280 * G ^ 2 * (m : ℝ) * (Ai * γj) := by ring
    have e2 : 256 * G ^ 2 * (m : ℝ) * (1 / 8) = 32 * G ^ 2 * (m : ℝ) := by ring
    have e3 : 1280 * G ^ 2 * (m : ℝ) * (Λ ^ 2 * (m : ℝ)) = 1280 * Λ ^ 2 * (m : ℝ) ^ 2 * G ^ 2 := by
      ring
    have e4 : 32 * G ^ 2 * (Λ ^ 2 * (m : ℝ) ^ 2) = 32 * Λ ^ 2 * (m : ℝ) ^ 2 * G ^ 2 := by ring
    rw [e]
    linarith
  -- the reference part: `E_r (80 A_j) ≤ 1` and `A_i ≤ A_j`
  have hAij : Ai ≤ Aseq m Λ j := Aseq_mono hΛ0 hij hj
  have hPj := Pseq_pos hm hΛ j
  have hEr0 : 0 ≤ 2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j)) := by
    have := etaRef_pos hm Λ; positivity
  have hEr : 2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j)) * (80 * Aseq m Λ j) ≤ 1 := by
    have hL := LamRef_ge m Λ
    have hf := fDepth_le_quarter hm hL
    have hPm : Pseq m Λ (j + 1) ≤ Pseq m Λ (m - 1) := Pseq_mono hm hΛ (by omega)
    have hLR : Real.sqrt m * Pseq m Λ (m - 1) ≤ LamRef m Λ := le_max_right _ _
    have e1 : 2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j)) * (80 * Aseq m Λ j) =
        160 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * Pseq m Λ (j + 1)) := by
      rw [Pseq_succ]; unfold lamC; ring
    rw [e1]
    have h1 : Real.sqrt m * Pseq m Λ (j + 1) ≤ LamRef m Λ :=
      (mul_le_mul_of_nonneg_left hPm (by positivity)).trans hLR
    have h2 : 160 * (m : ℝ) * etaRef m Λ * LamRef m Λ ≤ 1 := by
      unfold etaRef
      have : 0 < LamRef m Λ := by linarith
      rw [show 160 * (m : ℝ) * (fDepth m (LamRef m Λ) / (4 * m * LamRef m Λ)) * LamRef m Λ =
        40 * fDepth m (LamRef m Λ) by field_simp; ring]
      linarith
    have h3 : 0 ≤ 160 * (m : ℝ) * etaRef m Λ := by have := etaRef_pos hm Λ; positivity
    nlinarith
  have hX2 : (16 + 80 * Ai) * (2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j))) ≤ 2 := by
    set Er := 2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j))
    have hAj8 : 8 ≤ Aseq m Λ j := Aseq_ge hm hΛ hj
    have h1 : 80 * Ai * Er ≤ 80 * Aseq m Λ j * Er := by nlinarith
    have h2 : Er ≤ 1 / 640 := by
      have : Er * 640 ≤ Er * (80 * Aseq m Λ j) := by nlinarith
      linarith
    nlinarith
  rw [hCchi]
  unfold Wpoly
  nlinarith

/-! ### The induction -/

set_option maxHeartbeats 4000000 in
/-- **Theorem 13.1 (ii) without the Steiner point, with a polynomial constant.** For `Λ ≥ 4 m³`,
`Qsel m Q e Λ` is a translation-equivariant selector on `Sand m e Λ` that is Lipschitz with
constant `Cpoly m Λ e = (1 + 1/m)^e (G + e B)`, for any reference designs `Q`. -/
theorem qsel_lip (m : ℕ) (hm : 1 ≤ m) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) {Λ : ℝ}
    (hΛ : 4 * (m : ℝ) ^ 3 ≤ Λ) :
    ∀ e, e ≤ m → LipTail m (Qsel m Q e Λ) (Sand m e Λ) (Cpoly m Λ e) := by
  have hΛ1 : 1 ≤ Λ := (one_le_four_m3 hm).trans hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  intro e
  induction e using Nat.strong_induction_on with
  | _ e IH =>
  intro he
  cases e with
  | zero =>
      rw [Qsel_zero]
      refine LipTail_mono (lipTail_ref hm Λ (Q Λ)) ?_
      have := cref_le hm Λ
      unfold Cpoly; simpa using this
  | succ e =>
  set N := min (e + 1) (m - 1) with hNdef
  have hj : ∀ j, j < N → j + 1 < m := fun j hj => by omega
  have hje : ∀ j, j < N → j ≤ e := fun j hj => by omega
  set r : CompactConvex m → Fin m → ℝ := (Q Λ).eval with hr
  set G := Gof m with hGdef
  set Cmax := (1 + 1 / (m : ℝ)) * Cpoly m Λ e + 10 * G ^ 2 with hCmax
  have hCe0 := Cpoly_nonneg m Λ e
  have hCmax0 : 0 ≤ Cmax := by rw [hCmax]; positivity
  -- the tails
  have hIH : ∀ j, j < N → LipTail m (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) (Cpoly m Λ e) :=
    fun j hj' => LipTail_mono (IH (e - j) (by omega) (by omega)) (Cpoly_mono m Λ (by omega))
  -- the proximity constants
  set Es : ℕ → ℝ := fun j => if h : j + 1 < m then
      2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1))) (lev m Λ j h).η 1
        (lev m Λ j h).s (lev m Λ j h).κ (lev m Λ j h).κd
        ((lev m Λ j h).Θ * ((lev m Λ j h).c * (1 + (lev m Λ j h).κ)))
    else 0 with hEsdef
  set Er : ℕ → ℝ := fun j => 2 * (m : ℝ) * etaRef m Λ * (Real.sqrt m * (2 * Pseq m Λ j))
    with hErdef
  set E : ℕ → ℝ := fun j => Es j + Er j with hEdef
  have hEs0 : ∀ j, 0 ≤ Es j := fun j => by
    simp only [hEsdef]
    split_ifs with h
    · have hP := (lev m Λ j h).L.gap
      have := proxAT_nonneg (m := (j + 1) + (0 + (m - (j + 1)))) (k := j + 1)
        (n := 0 + (m - (j + 1))) hP.hη zero_le_one (s_nonneg hP) hP.hκ hP.hκd
        (Λ := (lev m Λ j h).Θ * ((lev m Λ j h).c * (1 + (lev m Λ j h).κ)))
        (by have := hP.hΘ; have := hP.hc; have := hP.hκ; positivity)
      linarith
    · exact le_rfl
  have hEr0 : ∀ j, 0 ≤ Er j := fun j => by
    have := etaRef_pos hm Λ
    have := Pseq_pos hm hΛ1 j
    simp only [hErdef]; positivity
  have hE0 : ∀ j, 0 ≤ E j := fun j => add_nonneg (hEs0 j) (hEr0 j)
  have hpair : ∀ i j, i ≤ j → j < N → Cchi (Aseq m Λ i) lamC * E j ≤ Wpoly m Λ := by
    intro i j hij hjN
    have h := cross_le hm hΛ1 hij (hj j hjN)
    simp only [hEdef, hEsdef, hErdef, dif_pos (hj j hjN)]
    exact h
  -- the steps
  have hX : ∀ j (hjl : j < N),
      LipTail m (stepQ m Λ j r (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ))
        (stepCls m Λ j (hj j hjl) (Sand m (e - j) Λ)) Cmax ∧
      ∀ K, stepCls m Λ j (hj j hjl) (Sand m (e - j) Λ) K →
        eucNorm (stepQ m Λ j r (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) K - steinerPoint K) ≤
          Es j * rhoSeq m K j := by
    intro j hjl
    have hjm := hj j hjl
    have hstep : stepQ m Λ j r (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) =
        stepAt m Λ j hjm (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) := by
      unfold stepQ; rw [dif_pos hjm]
    rw [hstep]
    have hcm : (j + 1) + (0 + (m - (j + 1))) = m := by omega
    refine ⟨LipTail_mono (step_lip hjm (hIH j hjl)) ?_, fun K hK => ?_⟩
    · have h := stepConst_le_poly (lev_ok m Λ j hjm) (lev_poly m Λ j hjm) hCe0
      rw [hcm] at h
      exact h
    · have h := step_near hjm (hIH j hjl) hK
      have e1 : Es j = 2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1)))
          (lev m Λ j hjm).η 1 (lev m Λ j hjm).s (lev m Λ j hjm).κ (lev m Λ j hjm).κd
          ((lev m Λ j hjm).Θ * ((lev m Λ j hjm).c * (1 + (lev m Λ j hjm).κ))) := by
        simp only [hEsdef, dif_pos hjm]
      rw [e1]; exact h
  set x : ℕ → CompactConvex m → Fin m → ℝ := fun j =>
    stepQ m Λ j r (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ) with hxdef
  have hT : ∀ K, Qsel m Q (e + 1) Λ K = r K + ∑ j ∈ range N,
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j • (x j K - r K) :=
    fun K => Qsel_succ m Q e Λ K
  set cr := steinerConst m + m * etaRef m Λ with hcr
  have hc0 : 0 ≤ cr :=
    add_nonneg (steinerConst_nonneg m) (mul_nonneg (Nat.cast_nonneg m) (etaRef_pos hm Λ).le)
  -- the proximity of the steps to the reference point
  have hprox : ∀ K, Sand m (e + 1) Λ K → ∀ j < N,
      0 < wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j →
        eucNorm (x j K - r K) ≤ E j * rhoSeq m K j := by
    intro K hK j hjl hwK
    have h1 := (hX j hjl).2 K (weight_cls_fix hm hΛ hK (hje j hjl) (hj j hjl) hwK)
    have h2 := ref_near hm hΛ1 (Q Λ) hK (hj j hjl) hwK
    calc eucNorm (x j K - r K) ≤ eucNorm (x j K - steinerPoint K) + eucNorm (steinerPoint K - r K) :=
          eucNorm_sub_le_trans _ _ _
      _ ≤ Es j * rhoSeq m K j + Er j * rhoSeq m K j := add_le_add h1 h2
      _ = E j * rhoSeq m K j := by simp only [hEdef]; ring
  -- the constant
  have hconst : cr + (Cmax + cr) + (N : ℝ) * ((N : ℝ) * Wpoly m Λ) ≤ Cpoly m Λ (e + 1) := by
    have h1 := cref_le hm Λ
    have hN : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
    have hW := Wpoly_nonneg m Λ
    have hNN : (N : ℝ) * ((N : ℝ) * Wpoly m Λ) ≤ (m : ℝ) ^ 2 * Wpoly m Λ := by
      have : (N : ℝ) * (N : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul hN hN (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    have h2 := Cpoly_step m Λ e
    unfold Bpoly at h2
    rw [hCmax]
    linarith
  refine LipTail_mono ?_ hconst
  constructor
  · have := Wpoly_nonneg m Λ; positivity
  · exact fun S a hS => sand_translate hS a
  · intro S a
    rw [hT, hT, rhoSeq_translate]
    have hra : r (translateCC S a) = r S + a := (Q Λ).eval_translate S a
    rw [hra]
    have hsum : ∑ j ∈ range N, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (x j (translateCC S a) - (r S + a)) =
        ∑ j ∈ range N, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j • (x j S - r S) := by
      refine Finset.sum_congr rfl fun j hj' => ?_
      have htr := ((hX j (mem_range.mp hj')).1).trans S a
      simp only [hxdef]
      rw [htr, add_sub_add_right_eq_sub]
    rw [hsum]; abel
  · intro K L δ hK hL hδ hH
    rw [hT, hT]
    refine level_glue_pair N (Aseq_pos hm hΛ0) lamC_gt (rhoSeq_anti hm K) (rhoSeq_anti hm L)
      (rhoSeq_nonneg hm K) (rhoSeq_nonneg hm L) hδ (rhoSeq_lip hm hH) E hE0 (Wpoly_nonneg m Λ)
      hpair (r K) (r L) (fun j => x j K) (fun j => x j L) hc0 hCmax0
      ((Q Λ).eval_lipschitz hδ (etaRef_pos hm Λ).le hH) (fun j hjl hwK hwL => ?_)
      (fun j hjl hwK => hprox K hK j hjl hwK) (fun j hjl hwL => hprox L hL j hjl hwL)
    exact (hX j hjl).1.lip K L δ
      (weight_cls_fix hm hΛ hK (hje j hjl) (hj j hjl) hwK)
      (weight_cls_fix hm hΛ hL (hje j hjl) (hj j hjl) hwL) hδ hH
  · intro S hS
    rw [hT]
    have hχ := chiSeq_mem (Aseq m Λ) lamC (rhoSeq m S)
    have hsr := sum_wt_add_rest (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) N
    have hsum : ∑ j ∈ range N, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j ≤ 1 := by
      have := rest_nonneg (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) hχ N
      linarith
    refine comb_mem' S.convex S.nonempty N _ _ (wt_nonneg _ hχ) hsum (fun hpos => ?_)
      (fun j hjl hw => (hX j hjl).1.mem S (weight_cls_fix hm hΛ hS (hje j hjl) (hj j hjl) hw))
    exact ref_mem hm (by omega) hΛ1 (Q Λ) hS (by linarith)

/-! ### The explicit bound -/

lemma one_add_inv_pow_le {m : ℕ} (hm : 1 ≤ m) : (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
  have hM : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h3 : Real.exp (1 / (m : ℝ)) ^ m = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h4 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

/-- **`Cpoly m (4 m³) m ≤ 10¹⁹ m²¹`.** -/
theorem Cpoly_le {m : ℕ} (hm : 1 ≤ m) :
    Cpoly m (4 * (m : ℝ) ^ 3) m ≤ 10 ^ 19 * (m : ℝ) ^ 21 := by
  have hM : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp := one_add_inv_pow_le hm
  have hB : Gof m + (m : ℝ) * Bpoly m (4 * (m : ℝ) ^ 3) ≤ 21007 * 10 ^ 14 * (m : ℝ) ^ 21 := by
    unfold Bpoly Wpoly Gof
    generalize (m : ℝ) = x at hM ⊢
    have e : 10 ^ 7 * x ^ 5 + x * (2 * (10 ^ 7 * x ^ 5) + 10 * (10 ^ 7 * x ^ 5) ^ 2 +
        x ^ 2 * (1312 * (4 * x ^ 3) ^ 2 * x ^ 2 * (10 ^ 7 * x ^ 5) ^ 2 + 2)) =
        10 ^ 7 * x ^ 5 + 2 * 10 ^ 7 * x ^ 6 + 10 ^ 15 * x ^ 11 + 20992 * 10 ^ 14 * x ^ 21 +
          2 * x ^ 3 := by ring
    rw [e]
    have p3 : x ^ 3 ≤ x ^ 21 := pow_le_pow_right₀ hM (by norm_num)
    have p5 : x ^ 5 ≤ x ^ 21 := pow_le_pow_right₀ hM (by norm_num)
    have p6 : x ^ 6 ≤ x ^ 21 := pow_le_pow_right₀ hM (by norm_num)
    have p11 : x ^ 11 ≤ x ^ 21 := pow_le_pow_right₀ hM (by norm_num)
    have p0 : (0 : ℝ) ≤ x ^ 21 := by positivity
    linarith
  have h0 : 0 ≤ Gof m + (m : ℝ) * Bpoly m (4 * (m : ℝ) ^ 3) := by
    have := Bpoly_nonneg m (4 * (m : ℝ) ^ 3); unfold Gof; positivity
  have h21 : (0 : ℝ) ≤ (m : ℝ) ^ 21 := by positivity
  unfold Cpoly
  calc (1 + 1 / (m : ℝ)) ^ m * (Gof m + (m : ℝ) * Bpoly m (4 * (m : ℝ) ^ 3))
      ≤ 3 * (21007 * 10 ^ 14 * (m : ℝ) ^ 21) := mul_le_mul hp hB h0 (by norm_num)
    _ ≤ 10 ^ 19 * (m : ℝ) ^ 21 := by linarith

/-! ### All bodies -/

/-- **A Steiner-free Lipschitz selector on all compact convex bodies of `ℝ^m`, with a polynomial
constant.** For any reference designs `Q`, the selector `Qsel m Q m (4m³)` is
translation-equivariant, selects a point of every compact convex body, and is Lipschitz for the
Hausdorff distance with a constant `C ≤ 10¹⁹ m²¹`. It is built from the min–max widths, design
frames, design points and slices only. -/
theorem steinerFree_selector (m : ℕ) (hm : 1 ≤ m) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 10 ^ 19 * (m : ℝ) ^ 21 ∧
      (∀ (K : CompactConvex m) (a : Fin m → ℝ),
        Qsel m Q m (4 * (m : ℝ) ^ 3) (translateCC K a) = Qsel m Q m (4 * (m : ℝ) ^ 3) K + a) ∧
      (∀ K : CompactConvex m, Qsel m Q m (4 * (m : ℝ) ^ 3) K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex m) (δ : ℝ), 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (Qsel m Q m (4 * (m : ℝ) ^ 3) K - Qsel m Q m (4 * (m : ℝ) ^ 3) L) ≤ C * δ) := by
  have hC := qsel_lip m hm Q le_rfl m le_rfl
  exact ⟨Cpoly m (4 * (m : ℝ) ^ 3) m, hC.hC, Cpoly_le hm, hC.trans,
    fun K => hC.mem K (FlatFrame.all_sand m K),
    fun K L δ hδ hH => hC.lip K L δ (FlatFrame.all_sand m K) (FlatFrame.all_sand m L) hδ hH⟩

/-- The same with the reference designs chosen. -/
theorem exists_steinerFree_selector (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) (C : ℝ), 0 ≤ C ∧
      C ≤ 10 ^ 19 * (m : ℝ) ^ 21 ∧
      (∀ (K : CompactConvex m) (a : Fin m → ℝ),
        Qsel m Q m (4 * (m : ℝ) ^ 3) (translateCC K a) = Qsel m Q m (4 * (m : ℝ) ^ 3) K + a) ∧
      (∀ K : CompactConvex m, Qsel m Q m (4 * (m : ℝ) ^ 3) K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex m) (δ : ℝ), 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (Qsel m Q m (4 * (m : ℝ) ^ 3) K - Qsel m Q m (4 * (m : ℝ) ^ 3) L) ≤ C * δ) := by
  obtain ⟨Q⟩ := exists_refDesigns hm
  exact ⟨Q, steinerFree_selector m hm Q⟩

end DesignSelector
end DefinableSelector
