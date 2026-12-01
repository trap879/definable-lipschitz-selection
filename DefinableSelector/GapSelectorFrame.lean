import DefinableSelector.SingleGapSelector

/-!
# DefinableSelector.GapSelectorFrame

Theorem 10.4(i) for the selector's own frame. The thin projector is
`P̂ = specProj N_ν(K)`, and by `designFrame_accuracy_rot` it equals `Aᵀ graphProj(T) A`, where
`A` rotates `K`'s true splitting to coordinates and `‖T f‖ ≤ c_T ‖f‖` is small. This module
derives the three hypotheses of `gapSel_mem` from the frame data:

* `rel_disc_of_approx`: a convex body in a plane that approximates every point of a relative
  disc of radius `r` within `ε` contains the relative disc of radius `r - ε`;
* `slice_thin`: points of `K` with the same `V`-projection differ by at most `(1 + c_T) 2R_F`;
* `base_approx`: the base `π_V K` approximates a relative disc of radius `ρ₀/(1 + c_T)` within
  `R_F`, when `π_E (AK)` contains a disc of radius `ρ₀`;
* `gapSel_mem_frame`: membership `s(K) ∈ K` for the selector built from `N_ν(K)`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapSelectorFrame

open EuclideanGeometry GaussianSteiner RationalDesigns SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector ConeFrame ConeFrameAccuracy GaussDesign ConeFrameDesign DesignFrame

section Approx

variable {m : ℕ}

/-- **Approximate discs.** A body `J` in the plane `z + range Pv` that comes within `ε` of every
point of the relative disc of radius `r` around `c` contains the relative disc of radius `r - ε`. -/
theorem rel_disc_of_approx {Pv : Matrix (Fin m) (Fin m) ℝ} (hPs : Pvᵀ = Pv) (hPP : Pv * Pv = Pv)
    {J : CompactConvex m} {z c : Fin m → ℝ} {r ε : ℝ} (hr : 0 ≤ r)
    (hJ : ∀ x ∈ J.carrier, InPlane Pv z x) (hc : InPlane Pv z c)
    (happ : ∀ y, InPlane Pv c y → eucNorm (y - c) ≤ r → ∃ x ∈ J.carrier, eucNorm (x - y) ≤ ε) :
    ∀ y, InPlane Pv c y → eucNorm (y - c) ≤ r - ε → y ∈ J.carrier := by
  intro y hy hyr
  have hyz : InPlane Pv z y := inPlane_trans hc hy
  have hdotV : ∀ x ∈ J.carrier, ∀ u, dot (y - x) u = dot (y - x) (Pv *ᵥ u) := by
    intro x hx u
    have hxy : InPlane Pv x y := inPlane_trans (inPlane_symm (hJ x hx)) hyz
    unfold InPlane at hxy
    conv_lhs => rw [← hxy]
    rw [dot_mulVec_left, hPs]
  apply mem_of_forall_dot_le_supp J y
  intro u _
  set v := Pv *ᵥ u with hv
  by_cases hv0 : v = 0
  · obtain ⟨x0, hx0⟩ := J.nonempty
    have h := hdotV x0 hx0 u
    rw [← hv, hv0, show dot (y - x0) (0 : Fin m → ℝ) = 0 by simp [dot], dot_sub_left] at h
    have := dot_le_supp J u hx0
    linarith
  · have hnv : 0 < eucNorm v := eucNorm_pos_iff.mpr hv0
    set uh := (eucNorm v)⁻¹ • v with huh
    have huhn : eucNorm uh = 1 := by
      rw [huh, eucNorm_smul, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    have hPuh : Pv *ᵥ uh = uh := by
      rw [huh, mulVec_smul, hv, mulVec_mulVec, hPP]
    set y₁ := c + r • uh with hy₁
    have hy₁c : InPlane Pv c y₁ := by
      unfold InPlane; rw [hy₁, add_sub_cancel_left, mulVec_smul, hPuh]
    have hy₁r : eucNorm (y₁ - c) ≤ r := by
      rw [hy₁, add_sub_cancel_left, eucNorm_smul, huhn, abs_of_nonneg hr, mul_one]
    obtain ⟨x₁, hx₁, hx₁y⟩ := happ y₁ hy₁c hy₁r
    have h := hdotV x₁ hx₁ u
    rw [← hv] at h
    have hvuh : v = eucNorm v • uh := by
      rw [huh, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have h1 : dot (y - c) uh ≤ r - ε := by
      have := dot_le_eucNorm_mul (y - c) uh
      rw [huhn, mul_one] at this; linarith
    have h2 : dot (c - y₁) uh = -r := by
      rw [hy₁, sub_add_cancel_left, dot_neg_left, dot_smul_left, ← eucNormSq_eq_dot,
        ← eucNorm_sq, huhn]; ring
    have h3 : dot (y₁ - x₁) uh ≤ ε := by
      have := dot_le_eucNorm_mul (y₁ - x₁) uh
      rw [huhn, mul_one, eucNorm_sub_rev] at this; linarith
    have hsplit : dot (y - x₁) uh = dot (y - c) uh + dot (c - y₁) uh + dot (y₁ - x₁) uh := by
      rw [← dot_add_left, ← dot_add_left]; congr 1; abel
    have hneg : dot (y - x₁) v ≤ 0 := by
      rw [hvuh, dot_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (eucNorm_nonneg v) (by linarith)
    rw [dot_sub_left] at h
    have := dot_le_supp J u hx₁
    linarith

end Approx

section Frame

variable {k n : ℕ}

lemma graphProj_compl_idem (T : Matrix (Fin k) (Fin n) ℝ) :
    (1 - graphProj T) * (1 - graphProj T) = 1 - graphProj T :=
  compl_proj_idem (graphProj_mul_self T)

lemma graphProj_compl_symm (T : Matrix (Fin k) (Fin n) ℝ) : (1 - graphProj T)ᵀ = 1 - graphProj T :=
  compl_proj_symm (graphProj_transpose T)

lemma eP_sub (x y : Fin (k + n) → ℝ) : eP (x - y) = eP x - eP y := rfl
lemma fP_sub (x y : Fin (k + n) → ℝ) : fP (x - y) = fP x - fP y := rfl

/-- `graphVec T (fP z) = z` for `z ∈ graph T`. -/
lemma eq_graphVec_of_mem {T : Matrix (Fin k) (Fin n) ℝ} {z : Fin (k + n) → ℝ}
    (hz : z ∈ graphSub T) : graphVec T (fP z) = z := by
  obtain ⟨f, rfl⟩ := mem_graphSub.mp hz
  simp [graphVec]

variable {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {T : Matrix (Fin k) (Fin n) ℝ}

/-- **Thin slices.** -/
theorem slice_thin (hA : IsOrthMat A) {cT : ℝ} (hcT : 0 ≤ cT) (hT : ∀ f, eucNorm (T *ᵥ f) ≤ cT * eucNorm f)
    {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ} (hthin : ThinF (rotCC A hA K) aF RF)
    {x y : Fin (k + n) → ℝ} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hxy : (1 - Aᵀ * graphProj T * A) *ᵥ x = (1 - Aᵀ * graphProj T * A) *ᵥ y) :
    eucNorm (x - y) ≤ (1 + cT) * (2 * RF) := by
  set v := x - y
  have hv : (Aᵀ * graphProj T * A) *ᵥ v = v := by
    have : (1 - Aᵀ * graphProj T * A) *ᵥ v = (0 : Fin (k + n) → ℝ) := by
      rw [mulVec_sub, hxy, sub_self]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at this; exact this.symm
  have hAv : graphProj T *ᵥ (A *ᵥ v) = A *ᵥ v := by
    have := congrArg (fun w => A *ᵥ w) hv
    simp only [← mulVec_mulVec] at this
    rwa [hA.mulVec_transpose_mulVec] at this
  have hmem : A *ᵥ v ∈ graphSub T := by
    rw [← hAv]; exact (graphProj_isDotProj T).mulVec_mem _
  have hgv := eq_graphVec_of_mem hmem
  have hf : eucNorm (fP (A *ᵥ v)) ≤ 2 * RF := by
    have h1 := hthin _ ⟨x, hx, rfl⟩
    have h2 := hthin _ ⟨y, hy, rfl⟩
    change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h1
    change eucNorm (fP (A *ᵥ y) - aF) ≤ RF at h2
    have e : fP (A *ᵥ v) = (fP (A *ᵥ x) - aF) - (fP (A *ᵥ y) - aF) := by
      rw [mulVec_sub, fP_sub]; abel
    rw [e]; linarith [eucNorm_sub_le (fP (A *ᵥ x) - aF) (fP (A *ᵥ y) - aF)]
  rw [← hA.eucNorm_mulVec, ← hgv, graphVec]
  refine le_trans (ConeFrame.eucNorm_append_le _ _) ?_
  nlinarith [hT (fP (A *ᵥ v)), eucNorm_nonneg (fP (A *ᵥ v))]

lemma conj_apply (hA : IsOrthMat A) (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (x : Fin (k + n) → ℝ) : A *ᵥ ((Aᵀ * M * A) *ᵥ x) = M *ᵥ (A *ᵥ x) := by
  simp only [← mulVec_mulVec]; rw [hA.mulVec_transpose_mulVec]

lemma compl_conj (hA : IsOrthMat A) (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    1 - Aᵀ * M * A = Aᵀ * (1 - M) * A := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA.1]

lemma eP_graphVec (f : Fin n → ℝ) : eP (graphVec T f) = T *ᵥ f := by simp [graphVec]
lemma fP_graphVec (f : Fin n → ℝ) : fP (graphVec T f) = f := by simp [graphVec]

lemma graphProj_compl_mulVec (z : Fin (k + n) → ℝ) :
    graphProj T *ᵥ ((1 - graphProj T) *ᵥ z) = 0 := by
  rw [mulVec_mulVec, proj_mul_compl (graphProj_mul_self T), zero_mulVec]

/-- **The base approximates a disc.** -/
theorem base_approx (hA : IsOrthMat A) {cT : ℝ} (hcT : 0 ≤ cT)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ cT * eucNorm f)
    {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ} (hthin : ThinF (rotCC A hA K) aF RF)
    {e₀ : Fin k → ℝ} {ρ₀ : ℝ}
    (hdisc : ∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA K).carrier, eP p = e) :
    ∀ y, InPlane (1 - Aᵀ * graphProj T * A)
        (Aᵀ *ᵥ ((1 - graphProj T) *ᵥ Fin.append e₀ aF)) y →
      eucNorm (y - Aᵀ *ᵥ ((1 - graphProj T) *ᵥ Fin.append e₀ aF)) ≤ ρ₀ / (1 + cT) →
      ∃ x ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier, eucNorm (x - y) ≤ RF := by
  set G := graphProj T with hG
  set w₀ := Fin.append e₀ aF with hw₀
  set c₀ := Aᵀ *ᵥ ((1 - G) *ᵥ w₀) with hc₀
  rw [compl_conj hA]
  intro y hy hyr
  have hPvc : (Aᵀ * (1 - G) * A) *ᵥ c₀ = c₀ := by
    have hh : (1 - G) *ᵥ ((1 - G) *ᵥ w₀) = (1 - G) *ᵥ w₀ := by
      rw [mulVec_mulVec, hG, graphProj_compl_idem]
    rw [hc₀]; simp only [← mulVec_mulVec]
    rw [hA.mulVec_transpose_mulVec, hh]
  have hPvy : (Aᵀ * (1 - G) * A) *ᵥ y = y := by
    have h1 : (Aᵀ * (1 - G) * A) *ᵥ (y - c₀) = y - c₀ := hy
    rw [mulVec_sub, hPvc] at h1
    have := congrArg (· + c₀) h1; simpa using this
  set y' := A *ᵥ y with hy'
  have hGy : G *ᵥ y' = 0 := by
    have h1 : A *ᵥ ((Aᵀ * (1 - G) * A) *ᵥ y) = A *ᵥ y := by rw [hPvy]
    rw [conj_apply hA, ← hy'] at h1
    rw [← h1, graphProj_compl_mulVec]
  set c' := (1 - G) *ᵥ w₀ with hc'
  have hAc : A *ᵥ c₀ = c' := by rw [hc₀, hA.mulVec_transpose_mulVec]
  set Δ := y' - c' with hΔ
  have hΔn : eucNorm Δ ≤ ρ₀ / (1 + cT) := by
    rw [hΔ, hy', ← hAc, ← mulVec_sub, hA.eucNorm_mulVec]; exact hyr
  have hGw : G *ᵥ w₀ ∈ graphSub T := (graphProj_isDotProj T).mulVec_mem _
  have hgw := eq_graphVec_of_mem hGw
  have hGw' : G *ᵥ w₀ = w₀ - c' := by rw [hc', sub_mulVec, one_mulVec]; abel
  have he₀ : e₀ = eP c' + T *ᵥ (aF - fP c') := by
    have h1 := congrArg eP hgw
    rw [eP_graphVec, hGw', eP_sub, fP_sub, hw₀, eP_append, fP_append] at h1
    rw [h1]; abel
  set e := eP y' + T *ᵥ (aF - fP y') with he
  have hee : e - e₀ = eP Δ - T *ᵥ fP Δ := by
    rw [he₀, he, hΔ, eP_sub, fP_sub, mulVec_sub, mulVec_sub, mulVec_sub]; abel
  have hen : eucNorm (e - e₀) ≤ ρ₀ := by
    rw [hee]
    have h1 := eucNorm_sub_le (eP Δ) (T *ᵥ fP Δ)
    have h2 := FrameHyp.eucNorm_eP_le Δ
    have h3 := hT (fP Δ)
    have h4 := FrameHyp.eucNorm_fP_le Δ
    have h5 : (1 + cT) * eucNorm Δ ≤ ρ₀ := by
      rw [le_div_iff₀ (by linarith)] at hΔn; linarith
    nlinarith
  obtain ⟨p, ⟨x, hxK, rfl⟩, hpe⟩ := hdisc e hen
  refine ⟨(Aᵀ * (1 - G) * A) *ᵥ x, ⟨x, hxK, rfl⟩, ?_⟩
  set gvec := Fin.append e aF - y' with hgvec
  have hgv : graphVec T (aF - fP y') = gvec := by
    rw [← append_eP_fP gvec, graphVec, hgvec, eP_sub, fP_sub, eP_append, fP_append, he,
      add_sub_cancel_left]
  have hGg : G *ᵥ gvec = gvec := by
    rw [← hgv]; exact graphProj_mulVec_of_mem (mem_graphSub.mpr ⟨_, rfl⟩)
  have hlift : (1 - G) *ᵥ Fin.append e aF = y' := by
    have : Fin.append e aF = y' + gvec := by rw [hgvec]; abel
    rw [this, sub_mulVec, one_mulVec, mulVec_add, hGy, hGg]; abel
  rw [← hA.eucNorm_mulVec, mulVec_sub, conj_apply hA, ← hy', ← hlift, ← mulVec_sub]
  change eucNorm ((1 - G) *ᵥ (orthEquiv A hA x - Fin.append e aF)) ≤ RF
  have hp : orthEquiv A hA x - Fin.append e aF =
      Fin.append (0 : Fin k → ℝ) (fP (orthEquiv A hA x) - aF) := by
    rw [← append_eP_fP (orthEquiv A hA x - Fin.append e aF), eP_sub, fP_sub, eP_append,
      fP_append, hpe, sub_self]
  rw [hp]
  refine le_trans (eucNorm_proj_le (graphProj_compl_symm T) (graphProj_compl_idem T) _) ?_
  have := hthin _ ⟨x, hxK, rfl⟩
  have e2 : eucNorm (Fin.append (0 : Fin k → ℝ) (fP (orthEquiv A hA x) - aF)) =
      eucNorm (fP (orthEquiv A hA x) - aF) := by
    unfold eucNorm; rw [ConeFrame.eucNormSq_append]; simp [eucNormSq]
  rw [e2]; exact this

lemma ne_zero_of_fixed {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {v : Fin (k + n) → ℝ}
    (hv : v ≠ 0) (h : M *ᵥ v = v) : M ≠ 0 := by
  rintro rfl; rw [zero_mulVec] at h; exact hv h.symm

lemma conj_ne_zero (hA : IsOrthMat A) {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : M ≠ 0) :
    Aᵀ * M * A ≠ 0 := by
  intro h; apply hM
  calc M = (A * Aᵀ) * M * (A * Aᵀ) := by rw [hA.2, Matrix.one_mul, Matrix.mul_one]
    _ = A * (Aᵀ * M * A) * Aᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

lemma graphProj_ne_zero (hn : 1 ≤ n) (T : Matrix (Fin k) (Fin n) ℝ) : graphProj T ≠ 0 := by
  set f : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  have hf : f ≠ 0 := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [f] at this
  refine ne_zero_of_fixed (v := graphVec T f) ?_
    (graphProj_mulVec_of_mem (mem_graphSub.mpr ⟨f, rfl⟩))
  intro h; apply hf; have := congrArg fP h; rwa [fP_graphVec] at this

lemma graphProj_compl_ne_zero (hk : 1 ≤ k) (T : Matrix (Fin k) (Fin n) ℝ) :
    1 - graphProj T ≠ 0 := by
  set e : Fin k → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he : e ≠ 0 := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp [e] at this
  refine ne_zero_of_fixed (v := cographVec T e) ?_ ?_
  · intro h; apply he; have := congrArg eP h; simpa [cographVec] using this
  · rw [sub_mulVec, one_mulVec,
      graphProj_mulVec_of_mem_cograph (mem_cographSub.mpr ⟨e, rfl⟩), sub_zero]

end Frame

section Main

variable {k n : ℕ}

/-- **Theorem 10.4(i) for the selector's own frame** (with the base depth and a nonempty slice). Let `A` rotate `K`'s splitting to
coordinates, with the frame hypotheses on `AK` at the selector's scale `t`, `π_E(AK)` containing
a disc of radius `ρ₀`, and `K` containing a ball of radius `r_F`. With `c_T` bounding the graph
map (`(24 k √(n+2) R_F + t/200)/(2ρ) ≤ c_T`) and the stated size conditions, the selector built
from `N_ν(K)` lies in `K`. -/
theorem gapSel_mem_frame {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε) {η : ℝ} (Q : RationalDesign (k + n) η)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {K : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp (rotCC A hA K) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass (rotCC A hA K) t / 1000)
    {cT : ℝ} (hcT : (24 * k * Real.sqrt (n + 2) * RF + t / 200) / (2 * ρ) ≤ cT)
    {e₀ : Fin k → ℝ} {ρ₀ : ℝ}
    (hdisc : ∀ e, eucNorm (e - e₀) ≤ ρ₀ → ∃ p ∈ (rotCC A hA K).carrier, eP p = e)
    {a : Fin (k + n) → ℝ} {rF Λ₀ ΛS : ℝ} (hrF : 0 < rF) (hball : closedEucBall a rF ⊆ K.carrier)
    (hr₀ : 0 < ρ₀ / (1 + cT) - RF) (hΛ₀ : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS)
    (hdiamK : EucDiamLe K (2 * Λ₀ * (ρ₀ / (1 + cT) - RF)))
    (hsl : (1 + cT) * (2 * RF) ≤
      2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * rF))
    (hη₀ : 4 * ((k + n : ℕ) : ℝ) * η * Λ₀ ≤ fDepth (k + n) Λ₀)
    (hηS : 2 * ((k + n : ℕ) : ℝ) * η * ΛS ≤ fDepth (k + n) ΛS) :
    let P := specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t))
    (∀ y, InPlane (1 - P) (basePoint Q P K) y →
        eucNorm (y - basePoint Q P K) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) →
        y ∈ (matImageCC (1 - P) K).carrier) ∧
      (sliceSet P (basePoint Q P K) K).Nonempty ∧ gapSel Q P K ∈ K.carrier := by
  intro P'
  show (∀ y, InPlane (1 - P') (basePoint Q P' K) y →
        eucNorm (y - basePoint Q P' K) ≤ fDepth (k + n) Λ₀ * (ρ₀ / (1 + cT) - RF) →
        y ∈ (matImageCC (1 - P') K).carrier) ∧
      (sliceSet P' (basePoint Q P' K) K).Nonempty ∧ gapSel Q P' K ∈ K.carrier
  obtain ⟨T, hTw, -, hP, -, -⟩ := designFrame_accuracy_rot hR hh hε D hA hF hσ hK hE
  have hP'' : P' = Aᵀ * graphProj T * A := hP
  rw [hP'']
  have hρ := hF.hρ
  have hRF := hF.hRF
  have ht := hF.ht
  have hC0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + t / 200 := by positivity
  have hcT0 : 0 ≤ cT := le_trans (div_nonneg hC0 (by positivity)) hcT
  have hq : 0 ≤ ρ₀ / (1 + cT) := by linarith
  have hT : ∀ f, eucNorm (T *ᵥ f) ≤ cT * eucNorm f := by
    intro f
    have h1 := hF.hbase (T *ᵥ f)
    have h2 := hTw f
    have h3 : 2 * ρ * eucNorm (T *ᵥ f) ≤ (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f :=
      le_trans h1 h2
    have h4 : (24 * k * Real.sqrt (n + 2) * RF + t / 200) ≤ cT * (2 * ρ) := by
      rwa [div_le_iff₀ (by positivity)] at hcT
    have h5 := mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg f)
    nlinarith
  set G := graphProj T with hG
  set P := Aᵀ * G * A with hPdef
  have hPs : Pᵀ = P := by
    rw [hPdef, transpose_mul, transpose_mul, transpose_transpose, graphProj_transpose,
      Matrix.mul_assoc]
  have hPP : P * P = P := by
    rw [hPdef]
    calc Aᵀ * G * A * (Aᵀ * G * A) = Aᵀ * G * (A * Aᵀ) * G * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * G * A := by rw [hA.2, Matrix.mul_one, Matrix.mul_assoc Aᵀ G G, graphProj_mul_self]
  have hP0 : P ≠ 0 := conj_ne_zero hA (graphProj_ne_zero hF.hn T)
  have hV0 : 1 - P ≠ 0 := by
    rw [hPdef, compl_conj hA]; exact conj_ne_zero hA (graphProj_compl_ne_zero hF.hk T)
  set r₀ := ρ₀ / (1 + cT) - RF with hr₀def
  set c₀ := Aᵀ *ᵥ ((1 - G) *ᵥ Fin.append e₀ aF) with hc₀
  have happ := base_approx hA hcT0 hT hF.hthin hdisc
  have hc₀V : InPlane (1 - P) 0 c₀ := by
    unfold InPlane
    rw [sub_zero, hPdef, compl_conj hA, hc₀]
    have hh' : (1 - G) *ᵥ ((1 - G) *ᵥ Fin.append e₀ aF) = (1 - G) *ᵥ Fin.append e₀ aF := by
      rw [mulVec_mulVec, hG, graphProj_compl_idem]
    simp only [← mulVec_mulVec]
    rw [hA.mulVec_transpose_mulVec, hh']
  have hJplane : ∀ x ∈ (matImageCC (1 - P) K).carrier, InPlane (1 - P) 0 x := by
    rintro _ ⟨x, -, rfl⟩
    unfold InPlane; rw [sub_zero, mulVec_mulVec, compl_proj_idem hPP]
  have hbase := rel_disc_of_approx (compl_proj_symm hPs) (compl_proj_idem hPP)
    hq hJplane hc₀V happ
  have hbdiam : EucDiamLe (matImageCC (1 - P) K) (2 * Λ₀ * r₀) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm ((1 - P) *ᵥ x - (1 - P) *ᵥ y) ≤ _
    rw [← mulVec_sub]
    exact le_trans (eucNorm_proj_le (compl_proj_symm hPs) (compl_proj_idem hPP) _)
      (hdiamK x hx y hy)
  have hslice : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y →
      eucNorm (x - y) ≤ 2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * rF) :=
    fun x hx y hy hxy => le_trans (slice_thin hA hcT0 hT hF.hthin hx hy hxy) hsl
  exact gapSel_mem Q hPs hPP hP0 hV0 hr₀ hrF hΛ₀ hΛS hbase hbdiam hball hslice hη₀ hηS

end Main

end GapSelectorFrame
end DefinableSelector
