import DefinableSelector.GapSelectorLipschitz
import DefinableSelector.GapSelectorFrame

/-!
# DefinableSelector.GapFrameBounds

Frame inputs for Theorem 10.4(ii). For an orthogonal `A` taking `K`'s splitting to coordinates
and graph maps `T₁, T₂` with `‖T_i f‖ ≤ s‖f‖`, the projectors `P_i = Aᵀ graphProj(T_i) A`
satisfy:

* `proj_diff_aniso`: on `K - K`, `|(P₂ - P₁)(x - y)| ≤ (1+s) x_w + (1 + 2s(1+s)) (x_w/2ρ)(2R_F + r)`,
  where `x_w` bounds `w_P((T₂ - T₁) f)` and `r` bounds `w_P(T₁ f)` (anisotropic: no `diam K`);
* `proj_diff_op`: `‖P₂ - P₁‖ ≤ θ` with `θ = O(x_w / ρ)`;
* `extent_bound`: `|P(x - y)| ≤ 2R_F + accA` on `K - K`;
* `prox_frame`: Steiner proximity `|s(K) - st(K)|` from the frame data (Case A input).

The gauge of `π_E(K - K)` (`diffGauge`) is what makes the first bound anisotropic.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapFrameBounds

open EuclideanGeometry GaussianSteiner RationalDesigns SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector ConeFrame GapSelectorFrame GapSelectorLipschitz

variable {k n : ℕ}

section Gauge

open Classical in
/-- `1` on `π_E(K - K)`, and `|a|/(2ρ)` elsewhere. -/
noncomputable def diffGauge (K : CompactConvex (k + n)) (ρ : ℝ) (a : Fin k → ℝ) : ℝ :=
  if ∃ x ∈ K.carrier, ∃ y ∈ K.carrier, eP (x - y) = a then 1 else eucNorm a / (2 * ρ)

lemma abs_dot_le_ewid {K : CompactConvex (k + n)} {x y : Fin (k + n) → ℝ} (hx : x ∈ K.carrier)
    (hy : y ∈ K.carrier) (v : Fin k → ℝ) : |dot (eP (x - y)) v| ≤ ewid K v := by
  have e : dot (eP (x - y)) v = dot (x - y) (Fin.append v 0) := by
    have h := ConeFrame.dot_append v (0 : Fin n → ℝ) (x - y)
    rw [dot_comm (x - y), h]; simp [dot, mul_comm]
  rw [e]
  unfold ewid cw
  have h1 := dot_le_supp K (Fin.append v 0) hx
  have h2 := dot_le_supp K (-(Fin.append v 0)) hy
  have h3 := dot_le_supp K (Fin.append v 0) hy
  have h4 := dot_le_supp K (-(Fin.append v 0)) hx
  rw [dot_neg_right] at h2 h4
  rw [dot_sub_left, abs_le]; constructor <;> linarith

lemma diffGauge_nonneg {K : CompactConvex (k + n)} {ρ : ℝ} (hρ : 0 < ρ) (a : Fin k → ℝ) :
    0 ≤ diffGauge K ρ a := by
  unfold diffGauge; split_ifs
  · exact zero_le_one
  · exact div_nonneg (eucNorm_nonneg a) (by linarith)

lemma diffGauge_spec {K : CompactConvex (k + n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) (a : Fin k → ℝ) (v : Fin k → ℝ) :
    |dot a v| ≤ diffGauge K ρ a * ewid K v := by
  unfold diffGauge; split_ifs with h
  · obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [one_mul]; exact abs_dot_le_ewid hx hy v
  · have h1 := abs_dot_le_eucNorm_mul a v
    have h2 := hbase v
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [eucNorm_nonneg a]

lemma diffGauge_eq_one {K : CompactConvex (k + n)} {ρ : ℝ} {x y : Fin (k + n) → ℝ}
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) : diffGauge K ρ (eP (x - y)) = 1 := by
  unfold diffGauge; rw [if_pos ⟨x, hx, y, hy, rfl⟩]

lemma normGauge_spec {K : CompactConvex (k + n)} {ρ : ℝ} (hρ : 0 < ρ)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) (a v : Fin k → ℝ) :
    |dot a v| ≤ eucNorm a / (2 * ρ) * ewid K v := by
  have h1 := abs_dot_le_eucNorm_mul a v
  have h2 := hbase v
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [eucNorm_nonneg a]

end Gauge

section ProjDiff

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

lemma conj_symm_idem (hA : IsOrthMat A) {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hMs : Mᵀ = M) (hMM : M * M = M) :
    (Aᵀ * M * A)ᵀ = Aᵀ * M * A ∧ (Aᵀ * M * A) * (Aᵀ * M * A) = Aᵀ * M * A := by
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hMs, Matrix.mul_assoc], ?_⟩
  calc Aᵀ * M * A * (Aᵀ * M * A) = Aᵀ * M * (A * Aᵀ) * M * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * M * A := by rw [hA.2, Matrix.mul_one, Matrix.mul_assoc Aᵀ M M, hMM]

lemma conj_diff_norm (hA : IsOrthMat A) (M₁ M₂ : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (v : Fin (k + n) → ℝ) :
    eucNorm ((Aᵀ * M₂ * A - Aᵀ * M₁ * A) *ᵥ v) = eucNorm (M₂ *ᵥ (A *ᵥ v) - M₁ *ᵥ (A *ᵥ v)) := by
  rw [sub_mulVec, ← hA.eucNorm_mulVec, mulVec_sub, conj_apply hA, conj_apply hA]

lemma op_of_ewid {K : CompactConvex (k + n)} {ρ c : ℝ} (hρ : 0 < ρ)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) {X : Matrix (Fin k) (Fin n) ℝ}
    (hX : ∀ f, ewid K (X *ᵥ f) ≤ c * eucNorm f) (f : Fin n → ℝ) :
    eucNorm (X *ᵥ f) ≤ c / (2 * ρ) * eucNorm f := by
  have h := le_trans (hbase (X *ᵥ f)) (hX f)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- **Anisotropic projector difference** on `K - K`. -/
theorem proj_diff_aniso (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ}
    {RF ρ s r xw : ℝ} (hρ : 0 < ρ) (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) (hs : 0 ≤ s) (hr : 0 ≤ r) (hxw : 0 ≤ xw)
    {T₁ T₂ : Matrix (Fin k) (Fin n) ℝ}
    (hT1s : ∀ f, eucNorm (T₁ *ᵥ f) ≤ s * eucNorm f) (hT2s : ∀ f, eucNorm (T₂ *ᵥ f) ≤ s * eucNorm f)
    (hT1r : ∀ f, ewid (rotCC A hA K) (T₁ *ᵥ f) ≤ r * eucNorm f)
    (hX : ∀ f, ewid (rotCC A hA K) ((T₂ - T₁) *ᵥ f) ≤ xw * eucNorm f)
    {x y : Fin (k + n) → ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ (x - y)) ≤
      (1 + s) * xw + (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) * (2 * RF + r) := by
  rw [conj_diff_norm hA]
  set z := A *ᵥ (x - y) with hz
  have hzx : z = A *ᵥ x - A *ᵥ y := by rw [hz, mulVec_sub]
  have hXo := op_of_ewid hρ hbase hX
  have hb := graphProj_diff_bound (ewid (rotCC A hA K)) (diffGauge (rotCC A hA K) ρ)
    (diffGauge_spec hρ hbase) (diffGauge_nonneg hρ) T₁ T₂ hs hr hxw (by positivity)
    hT1s hT2s hT1r hX hXo (eP z) (fP z)
  rw [ConeFrame.append_eP_fP] at hb
  have hg : diffGauge (rotCC A hA K) ρ (eP z) = 1 := by
    rw [hzx]; exact diffGauge_eq_one ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hf : eucNorm (fP z) ≤ 2 * RF := by
    have h1 := hthin _ ⟨x, hx, rfl⟩
    have h2 := hthin _ ⟨y, hy, rfl⟩
    change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h1
    change eucNorm (fP (A *ᵥ y) - aF) ≤ RF at h2
    have e : fP z = (fP (A *ᵥ x) - aF) - (fP (A *ᵥ y) - aF) := by
      rw [hzx, fP_sub]; abel
    rw [e]; linarith [eucNorm_sub_le (fP (A *ᵥ x) - aF) (fP (A *ᵥ y) - aF)]
  rw [hg, mul_one, mul_one] at hb
  refine le_trans hb ?_
  have hc : 0 ≤ (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) := by positivity
  nlinarith

/-- **Operator bound** on the projector difference. -/
theorem proj_diff_op (hA : IsOrthMat A) {K : CompactConvex (k + n)} {ρ s r xw : ℝ} (hρ : 0 < ρ)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hxw : 0 ≤ xw) {T₁ T₂ : Matrix (Fin k) (Fin n) ℝ}
    (hT1s : ∀ f, eucNorm (T₁ *ᵥ f) ≤ s * eucNorm f) (hT2s : ∀ f, eucNorm (T₂ *ᵥ f) ≤ s * eucNorm f)
    (hT1r : ∀ f, ewid (rotCC A hA K) (T₁ *ᵥ f) ≤ r * eucNorm f)
    (hX : ∀ f, ewid (rotCC A hA K) ((T₂ - T₁) *ᵥ f) ≤ xw * eucNorm f) (v : Fin (k + n) → ℝ) :
    eucNorm ((Aᵀ * graphProj T₂ * A - Aᵀ * graphProj T₁ * A) *ᵥ v) ≤
      ((1 + s) * (xw / (2 * ρ)) + (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) * (1 + r / (2 * ρ))) *
        eucNorm v := by
  rw [conj_diff_norm hA]
  set z := A *ᵥ v with hz
  have hXo := op_of_ewid hρ hbase hX
  have hb := graphProj_diff_bound (ewid (rotCC A hA K)) (fun a => eucNorm a / (2 * ρ))
    (normGauge_spec hρ hbase) (fun a => div_nonneg (eucNorm_nonneg a) (by linarith))
    T₁ T₂ hs hr hxw (by positivity) hT1s hT2s hT1r hX hXo (eP z) (fP z)
  rw [ConeFrame.append_eP_fP] at hb
  refine le_trans hb ?_
  have hzv : eucNorm z = eucNorm v := hA.eucNorm_mulVec v
  have hE := FrameHyp.eucNorm_eP_le z
  have hF := FrameHyp.eucNorm_fP_le z
  rw [hzv] at hE hF
  have h2ρ : 0 < 2 * ρ := by linarith
  have hgE : eucNorm (eP z) / (2 * ρ) ≤ eucNorm v / (2 * ρ) :=
    div_le_div_of_nonneg_right hE h2ρ.le
  have hc1 : 0 ≤ (1 + s) * xw := by positivity
  have hc2 : 0 ≤ (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) := by positivity
  have e1 : (1 + s) * xw * (eucNorm (eP z) / (2 * ρ)) ≤ (1 + s) * xw * (eucNorm v / (2 * ρ)) :=
    mul_le_mul_of_nonneg_left hgE hc1
  have e2 : eucNorm (fP z) + r * (eucNorm (eP z) / (2 * ρ)) ≤
      eucNorm v * (1 + r / (2 * ρ)) := by
    have := mul_le_mul_of_nonneg_left hgE hr
    have e : eucNorm v * (1 + r / (2 * ρ)) = eucNorm v + r * (eucNorm v / (2 * ρ)) := by ring
    rw [e]; linarith
  have e3 := mul_le_mul_of_nonneg_left e2 hc2
  have e4 : (1 + s) * xw * (eucNorm v / (2 * ρ)) = (1 + s) * (xw / (2 * ρ)) * eucNorm v := by ring
  have e5 : (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) * (eucNorm v * (1 + r / (2 * ρ))) =
      (1 + 2 * s * (1 + s)) * (xw / (2 * ρ)) * (1 + r / (2 * ρ)) * eucNorm v := by ring
  rw [add_mul]
  linarith

/-- The accuracy constant `accA = (1+s) r + (1 + 2s(1+s)) (r/2ρ)(2R_F)`. -/
noncomputable def accA (s r ρ RF : ℝ) : ℝ := (1 + s) * r + (1 + 2 * s * (1 + s)) * (r / (2 * ρ)) * (2 * RF)

/-- **Accuracy in projector form.** `P_F = Aᵀ graphProj(0) A` is the exact thin projector. -/
theorem proj_acc (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ}
    {RF ρ s r : ℝ} (hρ : 0 < ρ) (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {T : Matrix (Fin k) (Fin n) ℝ} (hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    (hTr : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤ r * eucNorm f)
    {x y : Fin (k + n) → ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    eucNorm ((Aᵀ * graphProj T * A - Aᵀ * graphProj 0 * A) *ᵥ (x - y)) ≤ accA s r ρ RF := by
  have h := proj_diff_aniso hA hρ hbase hthin hs le_rfl hr (T₁ := 0) (T₂ := T)
    (fun f => by rw [zero_mulVec, eucNorm_zero]; exact mul_nonneg hs (eucNorm_nonneg f)) hTs
    (fun f => by rw [zero_mulVec, show (0 : Fin k → ℝ) = (0 : ℝ) • (0 : Fin k → ℝ) by simp,
      ewid_smul]; simp)
    (by simpa using hTr) hx hy
  unfold accA
  simpa using h

lemma graphProj_zero_norm (z : Fin (k + n) → ℝ) :
    eucNorm (graphProj (0 : Matrix (Fin k) (Fin n) ℝ) *ᵥ z) = eucNorm (fP z) := by
  rw [← ConeFrame.append_eP_fP z, graphProj_zero, fP_append]
  unfold eucNorm; rw [ConeFrame.eucNormSq_append]; simp [eucNormSq]

/-- **Extent along the frame.** -/
theorem extent_bound (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ}
    {RF ρ s r : ℝ} (hρ : 0 < ρ) (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) (hs : 0 ≤ s) (hr : 0 ≤ r)
    {T : Matrix (Fin k) (Fin n) ℝ} (hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    (hTr : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤ r * eucNorm f)
    {x y : Fin (k + n) → ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    eucNorm ((Aᵀ * graphProj T * A) *ᵥ (x - y)) ≤ 2 * RF + accA s r ρ RF := by
  have h1 := proj_acc hA hρ hbase hthin hs hr hTs hTr hx hy
  have e : (Aᵀ * graphProj T * A) *ᵥ (x - y) =
      (Aᵀ * graphProj T * A - Aᵀ * graphProj 0 * A) *ᵥ (x - y) +
        (Aᵀ * graphProj 0 * A) *ᵥ (x - y) := by rw [sub_mulVec]; abel
  rw [e]
  have h2 : eucNorm ((Aᵀ * graphProj (0 : Matrix (Fin k) (Fin n) ℝ) * A) *ᵥ (x - y)) ≤ 2 * RF := by
    rw [← hA.eucNorm_mulVec, conj_apply hA, graphProj_zero_norm, mulVec_sub, fP_sub]
    have h1 := hthin _ ⟨x, hx, rfl⟩
    have h2 := hthin _ ⟨y, hy, rfl⟩
    change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h1
    change eucNorm (fP (A *ᵥ y) - aF) ≤ RF at h2
    have e : fP (A *ᵥ x) - fP (A *ᵥ y) = (fP (A *ᵥ x) - aF) - (fP (A *ᵥ y) - aF) := by abel
    rw [e]; linarith [eucNorm_sub_le (fP (A *ᵥ x) - aF) (fP (A *ᵥ y) - aF)]
  linarith [eucNorm_add_le ((Aᵀ * graphProj T * A - Aᵀ * graphProj 0 * A) *ᵥ (x - y))
    ((Aᵀ * graphProj 0 * A) *ᵥ (x - y))]

end ProjDiff

section Prox

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {η : ℝ}

/-- **Steiner proximity from the frame data** (Case A input). -/
theorem prox_frame (Q : RationalDesign (k + n) η) (hA : IsOrthMat A) {K : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {RF ρ s r D : ℝ} (hρ : 0 < ρ) (hRF : 0 ≤ RF) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) {T : Matrix (Fin k) (Fin n) ℝ}
    (hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    (hTr : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤ r * eucNorm f) (hD : EucDiamLe K D)
    (hne : (sliceSet (Aᵀ * graphProj T * A) (basePoint Q (Aᵀ * graphProj T * A) K) K).Nonempty) :
    eucNorm (gapSel Q (Aᵀ * graphProj T * A) K - steinerPoint K) ≤
      2 * ((k + n : ℕ) : ℝ) * η * D +
        (steinerConst (k + n) * RF + (steinerConst (k + n) + 1) * accA s r ρ RF) +
        2 * ((k + n : ℕ) : ℝ) * η * ((1 + s) * (2 * RF)) + (2 * RF + accA s r ρ RF) := by
  obtain ⟨hPs, hPP⟩ := conj_symm_idem hA (graphProj_transpose T) (graphProj_mul_self T)
  obtain ⟨hFs, hFF⟩ := conj_symm_idem hA (graphProj_transpose (0 : Matrix (Fin k) (Fin n) ℝ))
    (graphProj_mul_self 0)
  set P := Aᵀ * graphProj T * A with hP
  set PF := Aᵀ * graphProj (0 : Matrix (Fin k) (Fin n) ℝ) * A with hPF
  have hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y →
      eucNorm (x - y) ≤ (1 + s) * (2 * RF) :=
    fun x hx y hy hxy => slice_thin hA hs hTs hthin hx hy hxy
  have hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ 2 * RF + accA s r ρ RF :=
    fun x hx y hy => extent_bound hA hρ hbase hthin hs hr hTs hTr hx hy
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have ha : ∀ x ∈ K.carrier, eucNorm (((1 - P) - (1 - PF)) *ᵥ (x - x₀)) ≤ accA s r ρ RF := by
    intro x hx
    have e : (1 - P) - (1 - PF) = -(P - PF) := by abel
    rw [e, neg_mulVec, eucNorm_neg]
    exact proj_acc hA hρ hbase hthin hs hr hTs hTr hx hx₀
  have h1 := steiner_proj_aniso (1 - P) (1 - PF) hx₀ ha
  set c₀ := Aᵀ *ᵥ Fin.append (0 : Fin k → ℝ) aF with hc₀
  have hPFc : PF *ᵥ c₀ = c₀ := by
    rw [hPF, hc₀]; simp only [← mulVec_mulVec]
    rw [hA.mulVec_transpose_mulVec, graphProj_zero]
  have h2 := steiner_flat (PE := 1 - PF) (compl_proj_symm hFs) (compl_proj_idem hFF) hRF
    (J := K) (c₀ := c₀) (by rw [sub_mulVec, one_mulVec, hPFc, sub_self]) (by
      intro x hx
      have e : x - (1 - PF) *ᵥ x - c₀ = PF *ᵥ x - c₀ := by rw [sub_mulVec, one_mulVec]; abel
      rw [e, ← hA.eucNorm_mulVec, mulVec_sub, hPF, conj_apply hA, hc₀,
        hA.mulVec_transpose_mulVec]
      rw [← ConeFrame.append_eP_fP (A *ᵥ x), graphProj_zero]
      have e2 : Fin.append (0 : Fin k → ℝ) (fP (A *ᵥ x)) - Fin.append (0 : Fin k → ℝ) aF =
          Fin.append (0 : Fin k → ℝ) (fP (A *ᵥ x) - aF) := by
        rw [sub_eq_add_neg, ← ConeFrame.append_neg, ← ConeFrame.append_add, neg_zero, add_zero,
          ← sub_eq_add_neg]
      rw [e2]
      have h3 := hthin _ ⟨x, hx, rfl⟩
      change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h3
      unfold eucNorm at h3 ⊢; rw [ConeFrame.eucNormSq_append]; simpa [eucNormSq] using h3)
  exact gapSel_steiner_prox Q hPs hPP hD hne hDS hW (by linarith)

/-- **Steiner proximity from the frame data, general tail** (Case A input). -/
theorem prox_frameT (Q : RationalDesign (k + n) η) (σ : CompactConvex (k + n) → Fin (k + n) → ℝ)
    (Reg : CompactConvex (k + n) → Prop) {cp : ℝ}
    (hσp : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' → EucDiamLe S D' →
      eucNorm (σ S - steinerPoint S) ≤ cp * D')
    (hA : IsOrthMat A) {K : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {RF ρ s r D : ℝ} (hρ : 0 < ρ) (hRF : 0 ≤ RF) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) {T : Matrix (Fin k) (Fin n) ℝ}
    (hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    (hTr : ∀ f, ewid (rotCC A hA K) (T *ᵥ f) ≤ r * eucNorm f) (hD : EucDiamLe K D)
    (hne : (sliceSet (Aᵀ * graphProj T * A) (basePoint Q (Aᵀ * graphProj T * A) K) K).Nonempty)
    (hRegK : Reg (sliceCCP (Aᵀ * graphProj T * A) (basePoint Q (Aᵀ * graphProj T * A) K) K hne)) :
    eucNorm (gapSelT Q σ (Aᵀ * graphProj T * A) K - steinerPoint K) ≤
      2 * ((k + n : ℕ) : ℝ) * η * D +
        (steinerConst (k + n) * RF + (steinerConst (k + n) + 1) * accA s r ρ RF) +
        cp * ((1 + s) * (2 * RF)) + (2 * RF + accA s r ρ RF) := by
  obtain ⟨hPs, hPP⟩ := conj_symm_idem hA (graphProj_transpose T) (graphProj_mul_self T)
  obtain ⟨hFs, hFF⟩ := conj_symm_idem hA (graphProj_transpose (0 : Matrix (Fin k) (Fin n) ℝ))
    (graphProj_mul_self 0)
  set P := Aᵀ * graphProj T * A with hP
  set PF := Aᵀ * graphProj (0 : Matrix (Fin k) (Fin n) ℝ) * A with hPF
  have hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y →
      eucNorm (x - y) ≤ (1 + s) * (2 * RF) :=
    fun x hx y hy hxy => slice_thin hA hs hTs hthin hx hy hxy
  have hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ 2 * RF + accA s r ρ RF :=
    fun x hx y hy => extent_bound hA hρ hbase hthin hs hr hTs hTr hx hy
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have ha : ∀ x ∈ K.carrier, eucNorm (((1 - P) - (1 - PF)) *ᵥ (x - x₀)) ≤ accA s r ρ RF := by
    intro x hx
    have e : (1 - P) - (1 - PF) = -(P - PF) := by abel
    rw [e, neg_mulVec, eucNorm_neg]
    exact proj_acc hA hρ hbase hthin hs hr hTs hTr hx hx₀
  have h1 := steiner_proj_aniso (1 - P) (1 - PF) hx₀ ha
  set c₀ := Aᵀ *ᵥ Fin.append (0 : Fin k → ℝ) aF with hc₀
  have hPFc : PF *ᵥ c₀ = c₀ := by
    rw [hPF, hc₀]; simp only [← mulVec_mulVec]
    rw [hA.mulVec_transpose_mulVec, graphProj_zero]
  have h2 := steiner_flat (PE := 1 - PF) (compl_proj_symm hFs) (compl_proj_idem hFF) hRF
    (J := K) (c₀ := c₀) (by rw [sub_mulVec, one_mulVec, hPFc, sub_self]) (by
      intro x hx
      have e : x - (1 - PF) *ᵥ x - c₀ = PF *ᵥ x - c₀ := by rw [sub_mulVec, one_mulVec]; abel
      rw [e, ← hA.eucNorm_mulVec, mulVec_sub, hPF, conj_apply hA, hc₀,
        hA.mulVec_transpose_mulVec]
      rw [← ConeFrame.append_eP_fP (A *ᵥ x), graphProj_zero]
      have e2 : Fin.append (0 : Fin k → ℝ) (fP (A *ᵥ x)) - Fin.append (0 : Fin k → ℝ) aF =
          Fin.append (0 : Fin k → ℝ) (fP (A *ᵥ x) - aF) := by
        rw [sub_eq_add_neg, ← ConeFrame.append_neg, ← ConeFrame.append_add, neg_zero, add_zero,
          ← sub_eq_add_neg]
      rw [e2]
      have h3 := hthin _ ⟨x, hx, rfl⟩
      change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h3
      unfold eucNorm at h3 ⊢; rw [ConeFrame.eucNormSq_append]; simpa [eucNormSq] using h3)
  exact gapSelT_steiner_prox Q σ Reg hσp hPs hPP hD hne hRegK hDS hW (by linarith)

end Prox

end GapFrameBounds
end DefinableSelector
