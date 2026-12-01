import DefinableSelector.LevelClass
import DefinableSelector.GlueLipschitz
import DefinableSelector.LevelPoly

/-!
# The level-recursive selector: Theorem 13.1 (ii)

`Tsel m e Λ` is a selector on `ℝ^m` for bodies of effective dimension at most `e` whose frame has
aspect at most `Λ` (the class `Sand m e Λ`). It is the Steiner point for `e ≤ 1`. Otherwise it is

  `s(K) + Σ_{j<e-1} w_j(K) (x_j(K) - s(K))`,

where `s` is the Steiner point and the `w_j` are the cut weights of `GlueLipschitz` at the
thresholds `A_j`, computed from the min–max widths `ρ_1 ≥ ρ_2 ≥ …`. Here `x_j` is the
one-level step of base `j+1` whose tail is `Tsel m (e-1-j) Λ'_j` on the slices. The thresholds,
the fatness bounds `P_j` and the slice aspects `Λ'_j` are computed from `m`, `Λ` and `j` alone,
top-down along the positions.

* `weight_facts`: a positive weight `w_j(K)` gives the base fatness `hi_0 ≤ P_j lo_j` and the thin
  gap `hi_{j+1} ≤ γ_j lo_j` of level `j`;
* so a body with `w_j > 0` lies in the step class of level `j` (`LevelClass.step_class`);
* `tsel_lip`: by strong induction on `e`, `Tsel m e Λ` is translation-equivariant, selects a
  point of `K` and is Lipschitz on `Sand m e Λ` (all bodies: `FlatFrame.lipschitz_selector`).

The step selectors still use the exact Steiner point at the last level and as fallback, so this
formalizes the gluing and the Lipschitz bound, not definability.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace LevelSelector

open EuclideanGeometry RotatedFrame MinMaxWidth SliceSandwich FlagSlices FlagSW FlagChain
  GapRecursion GaussianSteiner SubspaceSteiner FlagSWExist LevelTail LevelClass GlueLipschitz
  GapSelectorTheorem GapSelectorDesign LevelPoly

/-! ### Parameters -/

/-- The ratio of the cut ramps. -/
noncomputable def lamC : ℝ := 2

lemma lamC_gt : (1 : ℝ) < lamC := by unfold lamC; norm_num

/-- A level of base `j+1` for the fatness bound `P` and the cap `B` on its `κ`. -/
noncomputable def levelV (m j : ℕ) (P B : ℝ) (h : j + 1 < m) :
    LevelData (j + 1) (0 + (m - (j + 1))) :=
  Classical.choose (level_exists_poly (j + 1) (0 + (m - (j + 1))) (by omega) (by omega)
    (Lof (j + 1) P) (Lof_nonneg _ _) B)

lemma levelV_spec (m j : ℕ) (P B : ℝ) (h : j + 1 < m) :
    LevelOK (levelV m j P B h) (Lof (j + 1) P) ∧ LevelPolyOK (levelV m j P B h) B :=
  Classical.choose_spec (level_exists_poly (j + 1) (0 + (m - (j + 1))) (by omega) (by omega)
    (Lof (j + 1) P) (Lof_nonneg _ _) B)

lemma levelV_ok (m j : ℕ) (P B : ℝ) (h : j + 1 < m) :
    LevelOK (levelV m j P B h) (Lof (j + 1) P) := (levelV_spec m j P B h).1

/-- The thin-gap factor `γ = κ/(4(n+1))` of a level. -/
noncomputable def gamV {m j : ℕ} (V : LevelData (j + 1) (0 + (m - (j + 1)))) : ℝ :=
  V.κ / (4 * (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1))

lemma gamV_pos {m j : ℕ} {V : LevelData (j + 1) (0 + (m - (j + 1)))} {L : ℝ} (hV : LevelOK V L) :
    0 < gamV V := by
  unfold gamV; have := hV.κpos; positivity

/-- The threshold at position `j` for the fatness bound `P` and the cap `B`. -/
noncomputable def thrA (m : ℕ) (Λ : ℝ) (j : ℕ) (P B : ℝ) : ℝ :=
  if h : j + 1 < m then Λ * (Real.sqrt m * Λ) / gamV (levelV m j P B h) else 1

/-- The cap on `κ` at the next position, which keeps `γ` nonincreasing. -/
noncomputable def capN (m j : ℕ) (P B : ℝ) : ℝ :=
  if h : j + 1 < m then
    (levelV m j P B h).κ * ((((0 + (m - (j + 1 + 1)) : ℕ) : ℝ) + 1) /
      (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1))
  else B

/-- The fatness bounds and caps along the positions: `P_0 = Λ √m Λ`, `P_{j+1} = P_j λ A_j`,
`B_0 = 1`, `B_{j+1} = κ_j (n_{j+1}+1)/(n_j+1)`. -/
noncomputable def parSeq (m : ℕ) (Λ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Λ * (Real.sqrt m * Λ), 1)
  | j + 1 => ((parSeq m Λ j).1 * (lamC * thrA m Λ j (parSeq m Λ j).1 (parSeq m Λ j).2),
      capN m j (parSeq m Λ j).1 (parSeq m Λ j).2)

/-- The fatness bounds `P_j`. -/
noncomputable def Pseq (m : ℕ) (Λ : ℝ) (j : ℕ) : ℝ := (parSeq m Λ j).1

/-- The caps `B_j` on `κ_j`. -/
noncomputable def Bseq (m : ℕ) (Λ : ℝ) (j : ℕ) : ℝ := (parSeq m Λ j).2

/-- The thresholds `A_j`. -/
noncomputable def Aseq (m : ℕ) (Λ : ℝ) (j : ℕ) : ℝ := thrA m Λ j (Pseq m Λ j) (Bseq m Λ j)

lemma Pseq_zero (m : ℕ) (Λ : ℝ) : Pseq m Λ 0 = Λ * (Real.sqrt m * Λ) := rfl

lemma Pseq_succ (m : ℕ) (Λ : ℝ) (j : ℕ) :
    Pseq m Λ (j + 1) = Pseq m Λ j * (lamC * Aseq m Λ j) := rfl

/-- The level at position `j`. -/
noncomputable def lev (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    LevelData (j + 1) (0 + (m - (j + 1))) :=
  levelV m j (Pseq m Λ j) (Bseq m Λ j) h

lemma lev_ok (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    LevelOK (lev m Λ j h) (Lof (j + 1) (Pseq m Λ j)) := levelV_ok _ _ _ _ h

lemma lev_poly (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    LevelPolyOK (lev m Λ j h) (Bseq m Λ j) := (levelV_spec _ _ _ _ h).2

lemma Aseq_eq (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    Aseq m Λ j = Λ * (Real.sqrt m * Λ) / gamV (lev m Λ j h) := by
  unfold Aseq thrA; rw [dif_pos h]; rfl

lemma Bseq_succ (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    Bseq m Λ (j + 1) = (lev m Λ j h).κ * ((((0 + (m - (j + 1 + 1)) : ℕ) : ℝ) + 1) /
      (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1)) := by
  show capN m j (Pseq m Λ j) (Bseq m Λ j) = _
  unfold capN; rw [dif_pos h]; rfl

/-- **The thin-gap factors are nonincreasing** along the positions. -/
lemma gam_succ_le (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 + 1 < m) :
    gamV (lev m Λ (j + 1) h) ≤ gamV (lev m Λ j (by omega)) := by
  have hj : j + 1 < m := by omega
  have hκ := (lev_ok m Λ j hj).κpos
  set a : ℝ := (((0 + (m - (j + 1 + 1)) : ℕ) : ℝ) + 1) with ha
  set b : ℝ := (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hcap : (lev m Λ (j + 1) h).κ ≤ (lev m Λ j hj).κ * (a / b) := by
    have := (lev_poly m Λ (j + 1) h).cap
    rw [Bseq_succ m Λ j hj] at this
    exact this (by positivity)
  show (lev m Λ (j + 1) h).κ / (4 * a) ≤ (lev m Λ j hj).κ / (4 * b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hcap (show 0 ≤ 4 * b by positivity)
  calc (lev m Λ (j + 1) h).κ * (4 * b) ≤ (lev m Λ j hj).κ * (a / b) * (4 * b) := this
    _ = (lev m Λ j hj).κ * (4 * a) := by field_simp; ring

/-- The lower slice-depth ratio `μ_low = β/(2(L+1) + β)` of position `j`. -/
noncomputable def muLow (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) : ℝ :=
  (lev m Λ j h).β / (2 * (Lof (j + 1) (Pseq m Λ j) + 1) + (lev m Λ j h).β)

lemma muLow_pos (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) : 0 < muLow m Λ j h := by
  unfold muLow
  have := (lev_ok m Λ j h).β
  have := Lof_nonneg (j + 1) (Pseq m Λ j)
  positivity

/-- The aspect bound of the slices at position `j`. -/
noncomputable def LamN (m : ℕ) (Λ : ℝ) (j : ℕ) : ℝ :=
  if h : j + 1 < m then
    max 1 (4 * (5 / 2 + 2 * (lev m Λ j h).s) * Λ / muLow m Λ j h)
  else 1

lemma LamN_ge (m : ℕ) (Λ : ℝ) (j : ℕ) : 1 ≤ LamN m Λ j := by
  unfold LamN; split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma LamN_bound (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) :
    4 * (5 / 2 + 2 * (lev m Λ j h).s) * Λ ≤ LamN m Λ j * muLow m Λ j h := by
  have hμ := muLow_pos m Λ j h
  unfold LamN; rw [dif_pos h]
  have := le_max_right 1 (4 * (5 / 2 + 2 * (lev m Λ j h).s) * Λ / muLow m Λ j h)
  rwa [div_le_iff₀ hμ] at this

lemma thrA_pos {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 0 < Λ) (j : ℕ) (P B : ℝ) :
    0 < thrA m Λ j P B := by
  unfold thrA; split_ifs with h
  · have := gamV_pos (levelV_ok m j P B h)
    have : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    positivity
  · exact one_pos

lemma Aseq_pos {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 0 < Λ) (j : ℕ) : 0 < Aseq m Λ j :=
  thrA_pos hm hΛ j _ _

lemma Pseq_nonneg {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 0 < Λ) : ∀ j, 0 ≤ Pseq m Λ j
  | 0 => by rw [Pseq_zero]; positivity
  | j + 1 => by
      rw [Pseq_succ]
      have := Pseq_nonneg hm hΛ j
      have := Aseq_pos hm hΛ j
      have := lamC_gt
      positivity

/-! ### The selector -/

/-- The tail of position `j`: `σ` re-framed by `flipE`. -/
noncomputable def tailT (m j : ℕ) (h : j + 1 ≤ m) (σ : CompactConvex m → Fin m → ℝ) :
    CompactConvex ((j + 1) + (0 + (m - (j + 1)))) → Fin ((j + 1) + (0 + (m - (j + 1)))) → ℝ :=
  fun S => tvec (flipE m j h).symm (σ (transportCC (flipE m j h) S))

/-- The tail class of position `j`: `Reg` re-framed by `flipE`. -/
def regT (m j : ℕ) (h : j + 1 ≤ m) (Reg : CompactConvex m → Prop) :
    CompactConvex ((j + 1) + (0 + (m - (j + 1)))) → Prop :=
  fun S => Reg (transportCC (flipE m j h) S)

/-- The step of position `j` in the coordinates of `ℝ^m`. -/
noncomputable def stepAt (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m)
    (σ : CompactConvex m → Fin m → ℝ) (Reg : CompactConvex m → Prop) :
    CompactConvex m → Fin m → ℝ :=
  fun S => tvec (castE m j h.le).symm
    (stepSel (lev m Λ j h).D (lev m Λ j h).Q (tailT m j h.le σ) (lev m Λ j h).c (lev m Λ j h).κ
      (lev m Λ j h).Θ (lev m Λ j h).β (regT m j h.le Reg) (transportCC (castE m j h.le) S))

/-- The step class of position `j` in the coordinates of `ℝ^m`. -/
def stepCls (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) (Reg : CompactConvex m → Prop)
    (S : CompactConvex m) : Prop :=
  StepReg (lev m Λ j h).D (lev m Λ j h).Q (lev m Λ j h).c (lev m Λ j h).κ (lev m Λ j h).Θ
    (lev m Λ j h).β (regT m j h.le Reg) (transportCC (castE m j h.le) S)

open Classical in
/-- The step of position `j` (the Steiner point past the last position). -/
noncomputable def stepM (m : ℕ) (Λ : ℝ) (j : ℕ) (σ : CompactConvex m → Fin m → ℝ)
    (Reg : CompactConvex m → Prop) : CompactConvex m → Fin m → ℝ :=
  if h : j + 1 < m then stepAt m Λ j h σ Reg else steinerPoint

/-- **The level-recursive selector.** -/
noncomputable def Tsel (m : ℕ) : ℕ → ℝ → CompactConvex m → Fin m → ℝ
  | 0, _ => steinerPoint
  | e + 1, Λ => fun S => steinerPoint S + ∑ j ∈ range e,
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) S -
          steinerPoint S)
termination_by e => e
decreasing_by omega

lemma Tsel_succ (m e : ℕ) (Λ : ℝ) (S : CompactConvex m) :
    Tsel m (e + 1) Λ S = steinerPoint S + ∑ j ∈ range e,
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) S -
          steinerPoint S) := by
  rw [Tsel]

/-! ### The steps -/

/-- The step of position `j` is a Lipschitz tail on its class. -/
theorem step_lip {m : ℕ} {Λ : ℝ} {j : ℕ} (h : j + 1 < m) {σ : CompactConvex m → Fin m → ℝ}
    {Reg : CompactConvex m → Prop} {C : ℝ} (hσ : LipTail m σ Reg C) :
    LipTail m (stepAt m Λ j h σ Reg) (stepCls m Λ j h Reg)
      (stepConst (j + 1) (0 + (m - (j + 1))) (lev m Λ j h).η C (lev m Λ j h).c (lev m Λ j h).κ
        (lev m Λ j h).κd (lev m Λ j h).Θ (lev m Λ j h).β (lev m Λ j h).s) :=
  LipTail.transport (castE m j h.le)
    (LipTail.step (LipTail.transport (flipE m j h.le) hσ) (lev m Λ j h).L.gap)

/-- The step of position `j` lies within `E_j ρ_{j+1}` of the Steiner point on its class. -/
theorem step_near {m : ℕ} {Λ : ℝ} {j : ℕ} (h : j + 1 < m) {σ : CompactConvex m → Fin m → ℝ}
    {Reg : CompactConvex m → Prop} {C : ℝ} (hσ : LipTail m σ Reg C) {K : CompactConvex m}
    (hK : stepCls m Λ j h Reg K) :
    eucNorm (stepAt m Λ j h σ Reg K - steinerPoint K) ≤
      2 * proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1))) (lev m Λ j h).η 1
        (lev m Λ j h).s (lev m Λ j h).κ (lev m Λ j h).κd
        ((lev m Λ j h).Θ * ((lev m Λ j h).c * (1 + (lev m Λ j h).κ))) * rhoSeq m K j := by
  have hP := (lev m Λ j h).L.gap
  have hpa : 0 ≤ proxAT ((j + 1) + (0 + (m - (j + 1)))) (j + 1) (0 + (m - (j + 1)))
      (lev m Λ j h).η 1 (lev m Λ j h).s (lev m Λ j h).κ (lev m Λ j h).κd
      ((lev m Λ j h).Θ * ((lev m Λ j h).c * (1 + (lev m Λ j h).κ))) :=
    proxAT_nonneg hP.hη zero_le_one (s_nonneg hP) hP.hκ hP.hκd
      (by have := hP.hΘ; have := hP.hc; have := hP.hκ; positivity)
  have hnear := step_prox (LipTail.transport (flipE m j h.le) hσ) hP hK
  have hrho := rho_le_rhoW (transportCC (castE m j h.le) K) (j := j + 1) (by omega) (by omega)
  have hcast : rhoW (transportCC (castE m j h.le) K) (j + 1) = rhoSeq m K j := by
    rw [rhoSeq_eq K (by omega)]; exact rhoW_cast _ K _
  unfold stepAt castE
  rw [← steiner_cast (show (j + 1) + (0 + (m - (j + 1))) = m by omega) K]
  rw [← tvec_sub, eucNorm_tvec]
  refine hnear.trans ?_
  rw [← hcast]
  exact mul_le_mul_of_nonneg_left hrho (by positivity)

/-! ### Positive weights -/

set_option maxHeartbeats 1000000 in
/-- **A positive weight gives the conditions of its level.** -/
theorem weight_facts {m : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K : CompactConvex m} {A : Matrix (Fin m) (Fin m) ℝ} {hA : IsOrthMat A} {c : Fin m → ℝ}
    {lo hi : ℕ → ℝ} (hlo : Antitone lo) (hhi : Antitone hi) (hlo0 : ∀ i, 0 ≤ lo i)
    (hfat : ∀ i, hi i ≤ Λ * lo i) (hSW : SW A hA K c (fun x => lo x) (fun x => hi x)) {j : ℕ}
    (hjm : j + 1 < m) (hw : 0 < wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j) :
    0 < lo j ∧ hi 0 ≤ Pseq m Λ j * lo j ∧
      hi (j + 1) ≤ gamV (lev m Λ j hjm) * lo j := by
  have hΛ0 : 0 < Λ := by linarith
  have hsq : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hD : 0 < Real.sqrt m * Λ := mul_pos hsq hΛ0
  set ρ := rhoSeq m K with hρdef
  have hρ0 : ∀ i, 0 ≤ ρ i := rhoSeq_nonneg hm K
  have hρa : Antitone ρ := rhoSeq_anti hm K
  have hρlo : ∀ i, i + 1 ≤ m → lo i ≤ ρ i := fun i hi1 => by
    rw [hρdef, rhoSeq_eq K hi1]; exact sw_rho_lo hlo hlo0 hSW (by omega)
  have hρhi : ∀ i, i + 1 ≤ m → ρ i ≤ Real.sqrt m * Λ * lo i := fun i hi1 => by
    rw [hρdef, rhoSeq_eq K hi1]
    calc rhoW K (i + 1) ≤ Real.sqrt m * hi i := sw_rho_hi hhi hSW (by omega)
      _ ≤ Real.sqrt m * (Λ * lo i) := mul_le_mul_of_nonneg_left (hfat i) hsq.le
      _ = Real.sqrt m * Λ * lo i := by ring
  have hχ := chiSeq_mem (Aseq m Λ) lamC ρ
  have hApos := Aseq_pos hm hΛ0
  -- the weight splits into a cut and the non-cuts before it
  unfold wt at hw
  have hχj : 0 < chiSeq (Aseq m Λ) lamC ρ j := by
    rcases (hχ j).1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hw; exact absurd hw (lt_irrefl 0)
  have hP : ∏ i ∈ range j, (1 - chiSeq (Aseq m Λ) lamC ρ i) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hw; exact lt_irrefl 0 hw
  have hlt : ∀ i < j, chiSeq (Aseq m Λ) lamC ρ i < 1 := fun i hi => by
    have := Finset.prod_ne_zero_iff.mp hP i (mem_range.mpr hi)
    exact lt_of_le_of_ne (hχ i).2 (fun h1 => this (by rw [h1, sub_self]))
  -- the cut at `j`
  have hcut := cutW_pos (hApos j) lamC_gt (hρ0 (j + 1)) hχj
  have hρj : 0 < ρ j ∧ Aseq m Λ j * ρ (j + 1) ≤ ρ j := by
    rcases hcut with ⟨hb0, ha0⟩ | ⟨hb, hab⟩
    · exact ⟨lt_of_le_of_ne (hρ0 j) (Ne.symm ha0), by rw [hb0, mul_zero]; exact hρ0 j⟩
    · rw [lt_div_iff₀ hb] at hab
      exact ⟨lt_of_lt_of_le (mul_pos (hApos j) hb) hab.le, hab.le⟩
  obtain ⟨hρjpos, hgap⟩ := hρj
  -- the non-cuts before `j`
  have hstep : ∀ i < j, ρ i ≤ lamC * Aseq m Λ i * ρ (i + 1) := fun i hi => by
    have hb : 0 < ρ (i + 1) := lt_of_lt_of_le hρjpos (hρa (show i + 1 ≤ j by omega))
    rcases cutW_lt_one (hApos i) lamC_gt (hρ0 (i + 1)) (hlt i hi) with ⟨hb0, -⟩ | ⟨-, hab⟩
    · exact absurd hb0 hb.ne'
    · rw [div_lt_iff₀ hb] at hab; exact hab.le
  have key : ∀ i, i ≤ j → Pseq m Λ 0 * ρ 0 ≤ Pseq m Λ i * ρ i := by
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
  have hj1 := key j le_rfl
  have hρjhi := hρhi j (by omega)
  have hPj := Pseq_nonneg hm hΛ0 j
  have hlojpos : 0 < lo j := by
    by_contra hneg
    push_neg at hneg
    have : Real.sqrt m * Λ * lo j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hneg
    linarith
  refine ⟨hlojpos, ?_, ?_⟩
  · -- the base fatness
    have h0 : Pseq m Λ 0 = Λ * (Real.sqrt m * Λ) := Pseq_zero m Λ
    have hlo0ρ := hρlo 0 (by omega)
    have h1 : Λ * (Real.sqrt m * Λ) * ρ 0 ≤ Pseq m Λ j * (Real.sqrt m * Λ * lo j) := by
      rw [← h0]; exact hj1.trans (mul_le_mul_of_nonneg_left hρjhi hPj)
    have h2 : Λ * ρ 0 ≤ Pseq m Λ j * lo j := by
      have : (Real.sqrt m * Λ) * (Λ * ρ 0) ≤ (Real.sqrt m * Λ) * (Pseq m Λ j * lo j) := by
        linarith [h1]
      exact le_of_mul_le_mul_left this hD
    calc hi 0 ≤ Λ * lo 0 := hfat 0
      _ ≤ Λ * ρ 0 := mul_le_mul_of_nonneg_left hlo0ρ hΛ0.le
      _ ≤ Pseq m Λ j * lo j := h2
  · -- the thin gap
    have hγ := gamV_pos (lev_ok m Λ j hjm)
    have hAe : Aseq m Λ j = Λ * (Real.sqrt m * Λ) / gamV (lev m Λ j hjm) := Aseq_eq m Λ j hjm
    have h1 : Aseq m Λ j * ρ (j + 1) ≤ Real.sqrt m * Λ * lo j := hgap.trans hρjhi
    rw [hAe, div_mul_eq_mul_div, div_le_iff₀ hγ] at h1
    have h2 : Λ * ρ (j + 1) ≤ gamV (lev m Λ j hjm) * lo j := by
      have : (Real.sqrt m * Λ) * (Λ * ρ (j + 1)) ≤
          (Real.sqrt m * Λ) * (gamV (lev m Λ j hjm) * lo j) := by linarith [h1]
      exact le_of_mul_le_mul_left this hD
    calc hi (j + 1) ≤ Λ * lo (j + 1) := hfat _
      _ ≤ Λ * ρ (j + 1) := mul_le_mul_of_nonneg_left (hρlo (j + 1) (by omega)) hΛ0.le
      _ ≤ gamV (lev m Λ j hjm) * lo j := h2

/-- **A body with a positive weight lies in the step class of its position.** -/
theorem weight_cls {m e : ℕ} (hm : 1 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {K : CompactConvex m} (hK : Sand m (e + 1) Λ K) {j : ℕ} (hj : j ≤ e) (hjm : j + 1 < m)
    (hw : 0 < wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j) :
    stepCls m Λ j hjm (Sand m (e - j) (LamN m Λ j)) K := by
  obtain ⟨A, hA, c, lo, hi, hlo, hhi, hlo0, hlohi, hfat, hzero, hSW⟩ := hK
  obtain ⟨hr, hRe, ht⟩ := weight_facts hm hΛ hlo hhi hlo0 hfat hSW hjm hw
  exact step_class hjm (d := e - j) (E := e + 1) (by omega) (lev m Λ j hjm) (lev_ok m Λ j hjm)
    hlo hhi hlo0 hlohi hfat hzero hSW hr hRe ht (LamN_bound m Λ j hjm)

/-! ### Convex combinations -/

lemma comb_mem {s : Set (Fin m → ℝ)} (hs : Convex ℝ s) {st : Fin m → ℝ} (hst : st ∈ s) (N : ℕ)
    (w : ℕ → ℝ) (x : ℕ → Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j ∈ range N, w j ≤ 1)
    (hx : ∀ j < N, 0 < w j → x j ∈ s) : st + ∑ j ∈ range N, w j • (x j - st) ∈ s := by
  classical
  set y : ℕ → Fin m → ℝ := fun j => if 0 < w j then x j else st with hy
  have hyx : ∀ j, w j • (x j - st) = w j • (y j - st) := fun j => by
    simp only [hy]; split_ifs with h
    · rfl
    · have : w j = 0 := le_antisymm (not_lt.mp h) (hw0 j)
      rw [this, zero_smul, zero_smul]
  set w' : ℕ → ℝ := fun i => if i = 0 then 1 - ∑ j ∈ range N, w j else w (i - 1) with hw'
  set z : ℕ → Fin m → ℝ := fun i => if i = 0 then st else y (i - 1) with hz
  have hmem := hs.sum_mem (t := range (N + 1)) (w := w') (z := z)
    (fun i _ => by simp only [hw']; split_ifs
                   · linarith
                   · exact hw0 _)
    (by rw [sum_range_succ']; simp only [hw', if_pos rfl, Nat.add_sub_cancel,
          Nat.succ_ne_zero, if_false]; ring)
    (fun i hi => by
      simp only [hz]; split_ifs with h
      · exact hst
      · simp only [hy]; split_ifs with h'
        · exact hx _ (by have := mem_range.mp hi; omega) h'
        · exact hst)
  have e : ∑ i ∈ range (N + 1), w' i • z i = st + ∑ j ∈ range N, w j • (x j - st) := by
    rw [sum_range_succ']
    simp only [hw', hz, if_pos rfl, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    rw [Finset.sum_congr rfl (fun j _ => hyx j)]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, ← Finset.sum_smul]
    abel
  rw [← e]; exact hmem

/-! ### The induction -/

/-- The Steiner point on a translation-invariant class. -/
lemma lipTail_steiner_on (m : ℕ) {Reg : CompactConvex m → Prop}
    (hReg : ∀ (S : CompactConvex m) (a : Fin m → ℝ), Reg S → Reg (translateCC S a)) :
    LipTail m steinerPoint Reg (steinerConst m) where
  hC := steinerConst_nonneg m
  reg := hReg
  trans := steinerPoint_translate
  lip := fun _ _ _ _ _ hd hH => steinerPoint_lipschitz hd hH
  mem := fun S _ => steinerPoint_mem S

set_option maxHeartbeats 4000000 in
/-- **Theorem 13.1 (ii) for the classes `Sand`.** `Tsel m e Λ` is a translation-equivariant
Lipschitz selector on `Sand m e Λ`. -/
theorem tsel_lip (m : ℕ) (hm : 1 ≤ m) :
    ∀ e, e ≤ m → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C, LipTail m (Tsel m e Λ) (Sand m e Λ) C := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e IH =>
  intro he Λ hΛ
  have hΛ0 : 0 < Λ := by linarith
  cases e with
  | zero =>
      refine ⟨steinerConst m, ?_⟩
      have e0 : Tsel m 0 Λ = steinerPoint := by rw [Tsel]
      rw [e0]
      exact lipTail_steiner_on m (fun S a hS => sand_translate hS a)
  | succ e =>
  have hj : ∀ j, j < e → j + 1 < m := fun j hj => by omega
  -- the tails
  have hIH : ∀ j, j < e → ∃ C, LipTail m (Tsel m (e - j) (LamN m Λ j))
      (Sand m (e - j) (LamN m Λ j)) C :=
    fun j hj => IH (e - j) (by omega) (by omega) _ (LamN_ge m Λ j)
  choose! Ct hCt using hIH
  -- the steps
  have hX : ∀ j (hjl : j < e), ∃ Cs Es : ℝ, 0 ≤ Es ∧
      LipTail m (stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)))
        (stepCls m Λ j (hj j hjl) (Sand m (e - j) (LamN m Λ j))) Cs ∧
      ∀ K, stepCls m Λ j (hj j hjl) (Sand m (e - j) (LamN m Λ j)) K →
        eucNorm (stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) K -
          steinerPoint K) ≤ Es * rhoSeq m K j := by
    intro j hjl
    have hjm := hj j hjl
    have hP := (lev m Λ j hjm).L.gap
    have hstep : stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) =
        stepAt m Λ j hjm (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) := by
      unfold stepM; rw [dif_pos hjm]
    rw [hstep]
    refine ⟨_, _, ?_, step_lip hjm (hCt j hjl), fun K hK => step_near hjm (hCt j hjl) hK⟩
    have := proxAT_nonneg (m := (j + 1) + (0 + (m - (j + 1)))) (k := j + 1)
      (n := 0 + (m - (j + 1))) hP.hη zero_le_one (s_nonneg hP) hP.hκ hP.hκd
      (Λ := (lev m Λ j hjm).Θ * ((lev m Λ j hjm).c * (1 + (lev m Λ j hjm).κ)))
      (by have := hP.hΘ; have := hP.hc; have := hP.hκ; positivity)
    positivity
  choose! Cs Es hEs hXl hXn using hX
  set x : ℕ → CompactConvex m → Fin m → ℝ := fun j =>
    stepM m Λ j (Tsel m (e - j) (LamN m Λ j)) (Sand m (e - j) (LamN m Λ j)) with hxdef
  have hT : ∀ K, Tsel m (e + 1) Λ K = steinerPoint K + ∑ j ∈ range e,
      wt (chiSeq (Aseq m Λ) lamC (rhoSeq m K)) j • (x j K - steinerPoint K) :=
    fun K => Tsel_succ m e Λ K
  -- the constants
  have hCs0 : ∀ j ∈ range e, 0 ≤ Cs j := fun j hj' => (hXl j (mem_range.mp hj')).hC
  have hEs0 : ∀ j ∈ range e, 0 ≤ Es j := fun j hj' => hEs j (mem_range.mp hj')
  have hCm0 : ∀ i ∈ range e, 0 ≤ Cchi (Aseq m Λ i) lamC := fun i _ =>
    Cchi_nonneg (Aseq_pos hm hΛ0 i) lamC_gt
  set CC := ∑ j ∈ range e, Cs j with hCC
  set EE := ∑ j ∈ range e, Es j with hEE
  set CM := ∑ i ∈ range e, Cchi (Aseq m Λ i) lamC with hCM
  have hCC0 : 0 ≤ CC := Finset.sum_nonneg hCs0
  have hEE0 : 0 ≤ EE := Finset.sum_nonneg hEs0
  have hCM0 : 0 ≤ CM := Finset.sum_nonneg hCm0
  have hc0 := steinerConst_nonneg m
  refine ⟨steinerConst m + (CC + steinerConst m) + (e : ℝ) * (EE * ((e : ℝ) * CM)), ?_⟩
  constructor
  · positivity
  · exact fun S a hS => sand_translate hS a
  · intro S a
    rw [hT, hT, rhoSeq_translate, steinerPoint_translate]
    have hsum : ∑ j ∈ range e, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j •
        (x j (translateCC S a) - (steinerPoint S + a)) =
        ∑ j ∈ range e, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j • (x j S - steinerPoint S) := by
      refine Finset.sum_congr rfl fun j hj' => ?_
      have htr := (hXl j (mem_range.mp hj')).trans S a
      simp only [hxdef]
      rw [htr, add_sub_add_right_eq_sub]
    rw [hsum]; abel
  · intro K L δ hK hL hδ hH
    rw [hT, hT]
    refine level_glue e (Aseq_pos hm hΛ0) lamC_gt (rhoSeq_anti hm K) (rhoSeq_anti hm L)
      (rhoSeq_nonneg hm K) (rhoSeq_nonneg hm L) hδ (rhoSeq_lip hm hH)
      (fun i hi => Finset.single_le_sum hCm0 (mem_range.mpr hi)) hCM0
      (steinerPoint K) (steinerPoint L) (fun j => x j K) (fun j => x j L) hc0 hCC0 hEE0
      (steinerPoint_lipschitz hδ hH) (fun j hjl hwK hwL => ?_) (fun j hjl hwK => ?_)
      (fun j hjl hwL => ?_)
    · have h1 := (hXl j hjl).lip K L δ (weight_cls hm hΛ hK hjl.le (hj j hjl) hwK)
        (weight_cls hm hΛ hL hjl.le (hj j hjl) hwL) hδ hH
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum hCs0 (mem_range.mpr hjl)) hδ)
    · exact (hXn j hjl K (weight_cls hm hΛ hK hjl.le (hj j hjl) hwK)).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum hEs0 (mem_range.mpr hjl)) (rhoSeq_nonneg hm K j))
    · exact (hXn j hjl L (weight_cls hm hΛ hL hjl.le (hj j hjl) hwL)).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum hEs0 (mem_range.mpr hjl)) (rhoSeq_nonneg hm L j))
  · intro S hS
    rw [hT]
    have hχ := chiSeq_mem (Aseq m Λ) lamC (rhoSeq m S)
    have hsum : ∑ j ∈ range e, wt (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) j ≤ 1 := by
      have := sum_wt_add_rest (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) e
      have := rest_nonneg (chiSeq (Aseq m Λ) lamC (rhoSeq m S)) hχ e
      linarith
    exact comb_mem S.convex (steinerPoint_mem S) e _ _ (wt_nonneg _ hχ) hsum
      (fun j hjl hw => (hXl j hjl).mem S (weight_cls hm hΛ hS hjl.le (hj j hjl) hw))

end LevelSelector
end DefinableSelector
