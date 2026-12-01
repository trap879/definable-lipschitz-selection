import DefinableSelector.GSFrame
import DefinableSelector.BackSub

/-!
# A slice of a sandwiched body is sandwiched (Lemma 12.2, intrinsic form)

`SW A S c Win Wout`: in the frame `A`, the rotated body contains the box `c + [-Win, Win]` and
lies in the box `c + [-Wout, Wout]` (coordinatewise).

`sw_slice`: slice a sandwiched body `K ⊂ ℝ^{k+n}` by a plane through a deep base point whose
direction is the graph of a tilt `T` with `|T| ≤ s` and `n s² ≤ 1/4`. In the slice frame
`sliceFrame T * A` the slice is again sandwiched, with
* inner widths `0` on the `k` normal directions and `μ/4 · Win` along the plane,
* outer widths `0` on the normal directions and `(5/2 + 2s) · Wout` along the plane,

where `μ ≥ β/(D_v + β)` is the deep-point scaling. The inner widths along the plane must be
nonincreasing and `s ∑ Win ≤ Win` on the base, and the outer widths along the plane must be
nonincreasing. The tilt never reappears as thin spread, and no width of a later block enters the
constants, so the gap needed at a cut depends only on the blocks up to that cut.
-/

open Matrix

namespace DefinableSelector
namespace SliceSandwich

open EuclideanGeometry RotatedFrame SpectralGraph GSFrame BackSub FlagSlices ConeFrame
  SingleGapSelector SubspaceSteiner

variable {k n : ℕ}

lemma gv_add (T : Matrix (Fin k) (Fin n) ℝ) (g g' : Fin n → ℝ) :
    gv T (g + g') = gv T g + gv T g' := (gvLin T).map_add g g'

lemma gv_smul (T : Matrix (Fin k) (Fin n) ℝ) (a : ℝ) (g : Fin n → ℝ) :
    gv T (a • g) = a • gv T g := (gvLin T).map_smul a g

lemma gv_zero (T : Matrix (Fin k) (Fin n) ℝ) : gv T 0 = 0 := (gvLin T).map_zero

/-- The slice-frame coordinates of the plane vector `(T g, g)`. -/
noncomputable def Lmap (T : Matrix (Fin k) (Fin n) ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun g i := (sliceFrame T *ᵥ gv T g) (Fin.natAdd k i)
  map_add' g g' := by funext i; simp [gv_add, mulVec_add]
  map_smul' a g := by funext i; simp [gv_smul, mulVec_smul]

lemma Lmap_apply (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n) :
    Lmap T g i = (sliceFrame T *ᵥ gv T g) (Fin.natAdd k i) := rfl

lemma sliceFrame_gv (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) :
    sliceFrame T *ᵥ gv T g = Fin.append (0 : Fin k → ℝ) (Lmap T g) := by
  funext r
  refine Fin.addCases (fun j => ?_) (fun i => ?_) r
  · rw [Fin.append_left, slice_frame_normal]; rfl
  · rw [Fin.append_right]; rfl

lemma eucNormSq_Lmap (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) :
    eucNormSq (Lmap T g) = eucNormSq (gv T g) := by
  have h := (isOrthMat_sliceFrame T).eucNormSq_mulVec (gv T g)
  rw [sliceFrame_gv, SpectralGraph.eucNormSq_append] at h
  have h0 : eucNormSq (0 : Fin k → ℝ) = 0 := by simp [eucNormSq]
  linarith

lemma eucNorm_gv_le (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ}
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin n → ℝ) :
    eucNorm (gv T g) ≤ (1 + s) * eucNorm g := by
  have := ConeFrame.eucNorm_append_le (T *ᵥ g) g
  have h := hT g
  unfold gv; linarith

lemma eucNorm_Lmap (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) :
    eucNorm (Lmap T g) = eucNorm (gv T g) := by
  unfold eucNorm; rw [eucNormSq_Lmap]

lemma eucNorm_ev (i : Fin n) : eucNorm (BackSub.ev i) = 1 := by
  unfold eucNorm eucNormSq BackSub.ev
  have : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp [ite_pow, Finset.sum_ite_eq]
  rw [this, Real.sqrt_one]

lemma sum_abs_ev (i : Fin n) : ∑ l, |BackSub.ev i l| = 1 := by
  simp [BackSub.ev, apply_ite, Finset.sum_ite_eq]

lemma Lmap_tri (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) (i : Fin n)
    (hg : ∀ l, i ≤ l → g l = 0) : Lmap T g i = 0 := slice_frame_flag T g i hg

lemma Lmap_off (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin n → ℝ) (i : Fin n)
    (hg : ∀ l, l ≤ i → g l = 0) : |Lmap T g i| ≤ s ^ 2 * ∑ l, |g l| :=
  (slice_frame_off T hs hT g i hg).trans
    (mul_le_mul_of_nonneg_left (eucNorm_le_sum_abs g) (sq_nonneg s))

lemma abs_Lmap_le (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ}
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin n → ℝ) (i : Fin n) :
    |Lmap T g i| ≤ (1 + s) * eucNorm g :=
  (abs_apply_le_eucNorm _ i).trans ((eucNorm_Lmap T g).le.trans (eucNorm_gv_le T hT g))

/-- **The diagonal is at least `1/2`.** -/
lemma Lmap_diag (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (hns : n * s ^ 4 ≤ 3 / 4) (i : Fin n) :
    1 / 2 ≤ |Lmap T (BackSub.ev i) i| := by
  set L := Lmap T (BackSub.ev i) with hL
  have h1 : 1 ≤ eucNormSq L := by
    rw [hL, eucNormSq_Lmap, gv, SpectralGraph.eucNormSq_append]
    have : eucNormSq (BackSub.ev i) = 1 := by
      rw [← eucNorm_sq, eucNorm_ev, one_pow]
    linarith [eucNormSq_nonneg (T *ᵥ BackSub.ev i)]
  have hterm : ∀ l, L l ^ 2 ≤ (if l = i then L i ^ 2 else 0) + s ^ 4 := by
    intro l
    rcases lt_trichotomy l i with h | h | h
    · have hoff := Lmap_off T hs hT (BackSub.ev i) l fun l' hl' => by
        simp only [BackSub.ev]; rw [if_neg]; intro he; subst he; exact absurd hl' (not_le.mpr h)
      rw [sum_abs_ev, mul_one] at hoff
      have : L l ^ 2 ≤ (s ^ 2) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (sq_nonneg s)]; exact hoff
      rw [if_neg h.ne]; nlinarith
    · subst h; simp; positivity
    · have htri := Lmap_tri T (BackSub.ev i) l fun l' hl' => by
        simp only [BackSub.ev]; rw [if_neg]; intro he; subst he; exact absurd hl' (not_le.mpr h)
      rw [← hL] at htri
      rw [htri, if_neg h.ne']; simp; positivity
  have hsum : eucNormSq L ≤ L i ^ 2 + n * s ^ 4 := by
    unfold eucNormSq
    calc ∑ l, L l ^ 2 ≤ ∑ l, ((if l = i then L i ^ 2 else 0) + s ^ 4) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = L i ^ 2 + n * s ^ 4 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
  have h2 : (1 / 2 : ℝ) ^ 2 ≤ L i ^ 2 := by nlinarith
  rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  exact h2

/-- **The forward bound**: `|(L g) i| ≤ (1+s)|g i| + s² ∑_{l > i} |g l|`. -/
lemma Lmap_fwd (T : Matrix (Fin k) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin n → ℝ) (i : Fin n) :
    |Lmap T g i| ≤ (1 + s) * |g i| + s ^ 2 * ∑ l, (if i < l then |g l| else 0) := by
  have hsplit := split3 g i
  set glt : Fin n → ℝ := fun l => if l < i then g l else 0 with hglt
  set ggt : Fin n → ℝ := fun l => if i < l then g l else 0 with hggt
  have hLg : Lmap T g i = Lmap T glt i + g i * Lmap T (BackSub.ev i) i + Lmap T ggt i := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, _root_.map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : Lmap T glt i = 0 := Lmap_tri T glt i fun l hl => by
    simp only [hglt]; rw [if_neg (not_lt.mpr hl)]
  have h2 : |Lmap T ggt i| ≤ s ^ 2 * ∑ l, (if i < l then |g l| else 0) := by
    refine (Lmap_off T hs hT ggt i fun l hl => by
      simp only [hggt]; rw [if_neg (not_lt.mpr hl)]).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg s)
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hggt]; split_ifs <;> simp
  have h3 : |Lmap T (BackSub.ev i) i| ≤ 1 + s := by
    have := abs_Lmap_le T hT (BackSub.ev i) i
    rwa [eucNorm_ev, mul_one] at this
  rw [hLg, h1, zero_add]
  calc |g i * Lmap T (BackSub.ev i) i + Lmap T ggt i|
      ≤ |g i * Lmap T (BackSub.ev i) i| + |Lmap T ggt i| := abs_add _ _
    _ ≤ (1 + s) * |g i| + s ^ 2 * ∑ l, (if i < l then |g l| else 0) := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (g i))
        linarith

/-- **The sandwich state** of a body in a frame. -/
def SW {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsOrthMat A) (S : CompactConvex m)
    (c Win Wout : Fin m → ℝ) : Prop :=
  (∀ y : Fin m → ℝ, (∀ i, |y i| ≤ Win i) → c + y ∈ (rotCC A hA S).carrier) ∧
  (∀ z ∈ (rotCC A hA S).carrier, ∀ i, |(z - c) i| ≤ Wout i)

lemma isOrthMat_mul {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    (hB : IsOrthMat B) : IsOrthMat (A * B) := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hA.1, Matrix.one_mul, hB.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2, Matrix.one_mul, hA.2]

set_option maxHeartbeats 1000000 in
/-- **A slice of a sandwiched body is sandwiched in its slice frame.** -/
theorem sw_slice {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {K : CompactConvex (k + n)} {c Win Wout : Fin (k + n) → ℝ} (hK : SW A hA K c Win Wout)
    {T : Matrix (Fin k) (Fin n) ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (hns : n * s ^ 2 ≤ 1 / 4)
    (ha0 : ∀ i, 0 ≤ Win (Fin.natAdd k i))
    (hanti : ∀ i l, i ≤ l → Win (Fin.natAdd k l) ≤ Win (Fin.natAdd k i))
    (hbase : ∀ j, s * ∑ i, Win (Fin.natAdd k i) ≤ Win (Fin.castAdd n j))
    (houta : ∀ i l, i ≤ l → Wout (Fin.natAdd k l) ≤ Wout (Fin.natAdd k i))
    {b : Fin (k + n) → ℝ} (hb : (1 - Aᵀ * graphProj T * A) *ᵥ b = b) {β Dv : ℝ} (hβ : 0 < β)
    (hdepth : ∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier)
    (hDv : eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ (Aᵀ *ᵥ c)) ≤ Dv)
    (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty) :
    ∃ (μ : ℝ) (c' : Fin (k + n) → ℝ), β / (Dv + β) ≤ μ ∧ 0 < μ ∧ μ ≤ 1 ∧
      SW (sliceFrame T * A) (isOrthMat_mul (isOrthMat_sliceFrame T) hA)
        (sliceCCP (Aᵀ * graphProj T * A) b K hne) c'
        (Fin.append (0 : Fin k → ℝ) fun i => μ / 4 * Win (Fin.natAdd k i))
        (Fin.append (0 : Fin k → ℝ) fun i => (5 / 2 + 2 * s) * Wout (Fin.natAdd k i)) := by
  obtain ⟨μ, x'', hμβ, hμ, hμ1, hS⟩ := slice_deep_hull (T := T) hA hb hβ hdepth (a' := c) hDv
  set R := sliceFrame T with hR
  have hRo := isOrthMat_sliceFrame T
  have hsum0 : 0 ≤ ∑ i, Win (Fin.natAdd k i) := Finset.sum_nonneg fun i _ => ha0 i
  have hWin0 : ∀ r, 0 ≤ Win r := by
    intro r
    refine Fin.addCases (fun j => ?_) (fun i => ha0 i) r
    exact (mul_nonneg hs hsum0).trans (hbase j)
  have hgraph : ∀ g : Fin n → ℝ, graphVec T g = gv T g := fun g => rfl
  -- the inner box condition for plane vectors
  have hin : ∀ g : Fin n → ℝ, (∀ i, |g i| ≤ Win (Fin.natAdd k i)) →
      c + graphVec T g ∈ (rotCC A hA K).carrier := by
    intro g hg
    refine hK.1 _ fun r => ?_
    refine Fin.addCases (fun j => ?_) (fun i => ?_) r
    · rw [graphVec, Fin.append_left]
      calc |(T *ᵥ g) j| ≤ eucNorm (T *ᵥ g) := abs_apply_le_eucNorm _ j
        _ ≤ s * eucNorm g := hT g
        _ ≤ s * ∑ i, |g i| := mul_le_mul_of_nonneg_left (eucNorm_le_sum_abs g) hs
        _ ≤ s * ∑ i, Win (Fin.natAdd k i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hg i) hs
        _ ≤ Win (Fin.castAdd n j) := hbase j
    · rw [graphVec, Fin.append_right]; exact hg i
  have hc0 : c + graphVec T 0 ∈ (rotCC A hA K).carrier :=
    hin 0 fun i => by simp only [Pi.zero_apply, abs_zero]; exact ha0 i
  set xc := μ • (Aᵀ *ᵥ (c + graphVec T 0)) + (1 - μ) • x'' with hxc
  have hxcS : xc ∈ sliceSet (Aᵀ * graphProj T * A) b K := hS 0 hc0
  have hgv0 : graphVec T (0 : Fin n → ℝ) = 0 := gv_zero T
  have hRA : ∀ v, (R * A) *ᵥ v = R *ᵥ (A *ᵥ v) := fun v => (mulVec_mulVec v R A).symm
  have hc' : (R * A) *ᵥ xc = μ • (R *ᵥ c) + (1 - μ) • ((R * A) *ᵥ x'') := by
    rw [hxc, hgv0, add_zero, mulVec_add, mulVec_smul, mulVec_smul, hRA (Aᵀ *ᵥ c),
      hA.mulVec_transpose_mulVec]
  refine ⟨μ, (R * A) *ᵥ xc, hμβ, hμ, hμ1, ?_, ?_⟩
  · -- inner box
    intro y hy
    have hy0 : ∀ j, y (Fin.castAdd n j) = 0 := by
      intro j
      have := hy (Fin.castAdd n j)
      rw [Fin.append_left] at this
      exact abs_nonpos_iff.mp this
    set yp : Fin n → ℝ := fun i => y (Fin.natAdd k i) with hyp
    have hyp_b : ∀ i, |μ⁻¹ * yp i| ≤ 1 / 4 * Win (Fin.natAdd k i) := by
      intro i
      have := hy (Fin.natAdd k i)
      rw [Fin.append_right] at this
      rw [abs_mul, abs_of_pos (inv_pos.mpr hμ)]
      calc μ⁻¹ * |yp i| ≤ μ⁻¹ * (μ / 4 * Win (Fin.natAdd k i)) :=
            mul_le_mul_of_nonneg_left this (inv_pos.mpr hμ).le
        _ = 1 / 4 * Win (Fin.natAdd k i) := by field_simp
    have hns4 : (n : ℝ) * s ^ 4 ≤ 3 / 4 := by
      by_cases hn : n = 0
      · subst hn; norm_num
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg s]
        have e : (n : ℝ) * s ^ 4 = (n * s ^ 2) * s ^ 2 := by ring
        rw [e]
        nlinarith [sq_nonneg s]
    obtain ⟨g, hLg, hg⟩ := backsub (Lmap T) (d := 1 / 2) (ε := s ^ 2) (c := 1 / 4)
      (by norm_num) (sq_nonneg s) (fun g i h => Lmap_tri T g i h)
      (fun g i h => Lmap_off T hs hT g i h) (Lmap_diag T hs hT hns4) ha0 hanti (by norm_num)
      (by nlinarith) (fun i => μ⁻¹ * yp i) hyp_b
    have hmem := hS g (hin g hg)
    refine ⟨_, hmem, ?_⟩
    rw [orthEquiv_apply, mulVec_add, mulVec_smul, mulVec_smul, hRA (Aᵀ *ᵥ (c + graphVec T g)),
      hA.mulVec_transpose_mulVec, mulVec_add, hgraph, sliceFrame_gv, hLg, hc']
    have hye : y = Fin.append (0 : Fin k → ℝ) yp := by
      funext r
      refine Fin.addCases (fun j => ?_) (fun i => ?_) r
      · rw [Fin.append_left, hy0]; rfl
      · rw [Fin.append_right]
    rw [hye]
    have : μ • Fin.append (0 : Fin k → ℝ) (fun i => μ⁻¹ * yp i) = Fin.append (0 : Fin k → ℝ) yp := by
      funext r
      refine Fin.addCases (fun j => ?_) (fun i => ?_) r
      · simp
      · simp only [Pi.smul_apply, Fin.append_right, smul_eq_mul]; field_simp
    rw [smul_add, this]
    abel
  · -- outer box
    rintro _ ⟨x, hx, rfl⟩ r
    rw [orthEquiv_apply, ← mulVec_sub, hRA, slice_diff_graph hA hx hxcS, hgraph, sliceFrame_gv]
    set g := fP (A *ᵥ (x - xc)) with hgdef
    have hgl : ∀ l, |g l| ≤ 2 * Wout (Fin.natAdd k l) := by
      intro l
      have hx1 := hK.2 (A *ᵥ x) ⟨x, hx.1, rfl⟩ (Fin.natAdd k l)
      have hx2 := hK.2 (A *ᵥ xc) ⟨xc, hxcS.1, rfl⟩ (Fin.natAdd k l)
      have e : g l = (A *ᵥ x - c) (Fin.natAdd k l) - (A *ᵥ xc - c) (Fin.natAdd k l) := by
        rw [hgdef, mulVec_sub]; simp [fP]
      rw [e]
      have := abs_sub ((A *ᵥ x - c) (Fin.natAdd k l)) ((A *ᵥ xc - c) (Fin.natAdd k l))
      linarith
    refine Fin.addCases (fun j => ?_) (fun i => ?_) r
    · rw [Fin.append_left, Fin.append_left]; simp
    · rw [Fin.append_right, Fin.append_right]
      have hW0 : 0 ≤ Wout (Fin.natAdd k i) :=
        (abs_nonneg _).trans (hK.2 (A *ᵥ xc) ⟨xc, hxcS.1, rfl⟩ (Fin.natAdd k i))
      have hfwd := Lmap_fwd T hs hT g i
      have hsum : ∑ l, (if i < l then |g l| else 0) ≤ n * (2 * Wout (Fin.natAdd k i)) := by
        calc ∑ l, (if i < l then |g l| else 0) ≤ ∑ _l : Fin n, 2 * Wout (Fin.natAdd k i) :=
              Finset.sum_le_sum fun l _ => by
                split_ifs with h
                · exact (hgl l).trans (by linarith [houta i l h.le])
                · linarith
          _ = n * (2 * Wout (Fin.natAdd k i)) := by simp
      have h1 := mul_le_mul_of_nonneg_left (hgl i) (by linarith : (0 : ℝ) ≤ 1 + s)
      have h2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
      have h3 : s ^ 2 * (n * (2 * Wout (Fin.natAdd k i))) ≤ 1 / 4 * (2 * Wout (Fin.natAdd k i)) := by
        have := mul_le_mul_of_nonneg_right hns (by linarith : (0 : ℝ) ≤ 2 * Wout (Fin.natAdd k i))
        nlinarith
      calc |Lmap T g i| ≤ (1 + s) * |g i| + s ^ 2 * ∑ l, (if i < l then |g l| else 0) := hfwd
        _ ≤ (5 / 2 + 2 * s) * Wout (Fin.natAdd k i) := by nlinarith

end SliceSandwich
end DefinableSelector
