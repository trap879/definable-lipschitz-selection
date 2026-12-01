import DefinableSelector.SliceRegime

/-!
# Lemma 12.2 for three-block flags

The ambient space is `Fin (k₁ + (k₂ + n₃))` with blocks `E₁ = Fin k₁` (base of level 1),
`E₂ = Fin k₂` and `E₃ = Fin n₃` (the thin part of level 1). A slice of level 1 lies in the tilted
plane `b + Aᵀ graph(T)`; at level 2 its base is `E₂` and its thin part is `E₁ ⊕ E₃`, so level 2
works in the splitting `Fin (k₂ + (k₁ + n₃))`: slices are relabelled by `blockSwap`
(`transportCC`), and the level-2 frame is `P_τ A P_τᵀ` (`frameT`).

* `slice_base_width` (Lemma 12.2(i)): if the rotated body contains the cylinder
  `a' + B_{E₁}(r₁) × B_{E₂}(r₂) × {0}`, `|T f| ≤ s|f|`, `s r₂ ≤ r₁`, and the base point `b` has
  depth `β` in `π_V K` with `|b - π_V a| ≤ D_V`, then every `E₂`-width of the slice is at least
  `2 β/(D_V + β) r₂`.
* `slice_thin2` (Lemma 12.2(ii)): the level-2 thin coordinates of the slice stay within
  `2 s R_F + R₃` of a point, where `R_F` is the level-1 thin radius and `R₃` the `E₃` radius.
* `slice_outer`: the slice has outer radius `(1 + s) 2R_F` about any of its points.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagSlices

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector GapSelectorFrame GapRecursion SliceRegime GapSelectorDesign GapSelectorTheorem
  GapSelectorLipschitz SelectorScale IntrinsicWidths GaussDesign RationalDesigns
  GapSelectorRegime

variable {k₁ k₂ n₃ : ℕ}

section Perm

variable {m m' : ℕ} (τ : Fin m' ≃ Fin m)

/-- The relabelling matrix `P_τ z = z ∘ τ`. -/
def permMat : Matrix (Fin m') (Fin m) ℝ :=
  Matrix.of fun i j => if τ i = j then 1 else 0

lemma permMat_mulVec (z : Fin m → ℝ) : permMat τ *ᵥ z = tvec τ z := by
  funext i
  simp [permMat, mulVec, dotProduct, ite_mul, Finset.sum_ite_eq, tvec]

lemma permMat_mul_transpose : permMat τ * (permMat τ)ᵀ = 1 := by
  ext i j
  simp only [permMat, mul_apply, transpose_apply, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, τ.injective.ne h]

lemma permMat_transpose_mul : (permMat τ)ᵀ * permMat τ = 1 := by
  ext i j
  simp only [permMat, mul_apply, transpose_apply, of_apply]
  have e : ∀ l : Fin m', ((if τ l = i then (1 : ℝ) else 0) *
      if τ l = j then 1 else 0) = if l = τ.symm i then
        (if i = j then 1 else 0) else 0 := by
    intro l
    by_cases hl : l = τ.symm i
    · subst hl; simp
    · have : τ l ≠ i := fun h => hl (by rw [← h]; simp)
      simp [this, hl]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply]

/-- The frame `P_τ A P_τᵀ` in the relabelled coordinates. -/
def frameT (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m') (Fin m') ℝ :=
  permMat τ * A * (permMat τ)ᵀ

lemma isOrthMat_frameT {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A) :
    IsOrthMat (frameT τ A) := by
  unfold frameT
  constructor
  · simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permMat τ)ᵀ (permMat τ), permMat_transpose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc Aᵀ A, hA.1, Matrix.one_mul, permMat_mul_transpose]
  · simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permMat τ)ᵀ (permMat τ), permMat_transpose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc A Aᵀ, hA.2, Matrix.one_mul, permMat_mul_transpose]

lemma frameT_tvec {A : Matrix (Fin m) (Fin m) ℝ} (x : Fin m → ℝ) :
    frameT τ A *ᵥ tvec τ x = tvec τ (A *ᵥ x) := by
  unfold frameT
  rw [← permMat_mulVec, ← permMat_mulVec]
  simp only [← mulVec_mulVec]
  rw [mulVec_mulVec x (permMat τ)ᵀ (permMat τ), permMat_transpose_mul, one_mulVec]

end Perm

section Swap

/-- The block relabelling `(E₂, E₁, E₃) → (E₁, E₂, E₃)` from the level-2 to the level-1
splitting. -/
def blockSwap : Fin (k₂ + (k₁ + n₃)) ≃ Fin (k₁ + (k₂ + n₃)) where
  toFun := Fin.addCases (motive := fun _ => Fin (k₁ + (k₂ + n₃)))
    (fun j => Fin.natAdd k₁ (Fin.castAdd n₃ j))
    (fun i => Fin.addCases (motive := fun _ => Fin (k₁ + (k₂ + n₃)))
      (fun i₁ => Fin.castAdd (k₂ + n₃) i₁) (fun l => Fin.natAdd k₁ (Fin.natAdd k₂ l)) i)
  invFun := Fin.addCases (motive := fun _ => Fin (k₂ + (k₁ + n₃)))
    (fun i => Fin.natAdd k₂ (Fin.castAdd n₃ i))
    (fun j => Fin.addCases (motive := fun _ => Fin (k₂ + (k₁ + n₃)))
      (fun j₁ => Fin.castAdd (k₁ + n₃) j₁) (fun l => Fin.natAdd k₂ (Fin.natAdd k₁ l)) j)
  left_inv i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp
    · refine Fin.addCases (fun j₁ => ?_) (fun l => ?_) j <;> simp
  right_inv i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp
    · refine Fin.addCases (fun j₁ => ?_) (fun l => ?_) j <;> simp

/-- The base of level 2 is `E₂`. -/
lemma eP_tvec (z : Fin (k₁ + (k₂ + n₃)) → ℝ) :
    eP (k := k₂) (n := k₁ + n₃) (tvec blockSwap z) = eP (k := k₂) (n := n₃) (fP z) := by
  funext i
  simp [tvec, eP, fP, blockSwap]

/-- The thin part of level 2 is `E₁ ⊕ E₃`. -/
lemma fP_tvec (z : Fin (k₁ + (k₂ + n₃)) → ℝ) :
    fP (k := k₂) (n := k₁ + n₃) (tvec blockSwap z) =
      Fin.append (eP (k := k₁) (n := k₂ + n₃) z) (fP (k := k₂) (n := n₃) (fP z)) := by
  funext j
  refine Fin.addCases (fun j₁ => ?_) (fun l => ?_) j
  · simp [tvec, eP, fP, blockSwap]
  · simp [tvec, eP, fP, blockSwap]

end Swap

section DeepHull

variable {k n : ℕ} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {T : Matrix (Fin k) (Fin n) ℝ}

lemma conjProj_mul_self (hA : IsOrthMat A) :
    (Aᵀ * graphProj T * A) * (Aᵀ * graphProj T * A) = Aᵀ * graphProj T * A := by
  calc Aᵀ * graphProj T * A * (Aᵀ * graphProj T * A)
      = Aᵀ * graphProj T * (A * Aᵀ) * graphProj T * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * graphProj T * A := by
      rw [hA.2, Matrix.mul_one, Matrix.mul_assoc Aᵀ (graphProj T) (graphProj T),
        graphProj_mul_self]

/-- Two points of a slice differ by a vector of `Aᵀ graph(T)`. -/
lemma slice_diff_graph (hA : IsOrthMat A) {b x y : Fin (k + n) → ℝ} {K : CompactConvex (k + n)}
    (hx : x ∈ sliceSet (Aᵀ * graphProj T * A) b K) (hy : y ∈ sliceSet (Aᵀ * graphProj T * A) b K) :
    A *ᵥ (x - y) = graphVec T (fP (A *ᵥ (x - y))) := by
  have hv : (Aᵀ * graphProj T * A) *ᵥ (x - y) = x - y := by
    have h1 : (Aᵀ * graphProj T * A) *ᵥ (x - b) = x - b := hx.2
    have h2 : (Aᵀ * graphProj T * A) *ᵥ (y - b) = y - b := hy.2
    have e : x - y = (x - b) - (y - b) := by abel
    rw [e, mulVec_sub, h1, h2]
  have hAv : graphProj T *ᵥ (A *ᵥ (x - y)) = A *ᵥ (x - y) := by
    have := congrArg (fun w => A *ᵥ w) hv
    simp only [← mulVec_mulVec] at this
    rwa [hA.mulVec_transpose_mulVec] at this
  have hmem : A *ᵥ (x - y) ∈ graphSub T := by
    rw [← hAv]; exact (graphProj_isDotProj T).mulVec_mem _
  exact (eq_graphVec_of_mem hmem).symm

/-- **The outer radius of a slice** about any of its points. -/
theorem slice_outer (hA : IsOrthMat A) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) {K : CompactConvex (k + n)}
    {aF : Fin n → ℝ} {RF : ℝ} (hthin : ThinF (rotCC A hA K) aF RF)
    {b : Fin (k + n) → ℝ} {x₀ : Fin (k + n) → ℝ}
    (hx₀ : x₀ ∈ sliceSet (Aᵀ * graphProj T * A) b K) :
    ∀ p ∈ sliceSet (Aᵀ * graphProj T * A) b K, eucNorm (p - x₀) ≤ (1 + s) * (2 * RF) := by
  intro p hp
  refine slice_thin hA hs hT hthin hp.1 hx₀.1 ?_
  have e : ∀ q ∈ sliceSet (Aᵀ * graphProj T * A) b K,
      (1 - Aᵀ * graphProj T * A) *ᵥ q = (1 - Aᵀ * graphProj T * A) *ᵥ b := by
    intro q hq
    have h : (Aᵀ * graphProj T * A) *ᵥ (q - b) = q - b := hq.2
    have : (1 - Aᵀ * graphProj T * A) *ᵥ (q - b) = 0 := by
      rw [sub_mulVec, one_mulVec, h, sub_self]
    rw [mulVec_sub, sub_eq_zero] at this; exact this
  rw [e p hp, e x₀ hx₀]

/-- **The deep-point hull (core of Lemma 12.2).** If the base point `b` has depth `β` in the
projection `π_V K` and `|b - π_V a| ≤ D_V`, then there are `μ ≥ β/(D_V+β)` and `x'' ∈ K` such that
for every graph vector `g` with `a' + (Tg, g)` in the rotated body, the point
`μ Aᵀ(a' + (Tg, g)) + (1-μ) x''` lies in the slice through `b`. -/
theorem slice_deep_hull (hA : IsOrthMat A) {K : CompactConvex (k + n)} {b : Fin (k + n) → ℝ}
    (hb : (1 - Aᵀ * graphProj T * A) *ᵥ b = b) {β Dv : ℝ} (hβ : 0 < β)
    (hdepth : ∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier)
    {a' : Fin (k + n) → ℝ}
    (hDv : eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ (Aᵀ *ᵥ a')) ≤ Dv) :
    ∃ (μ : ℝ) (x'' : Fin (k + n) → ℝ), β / (Dv + β) ≤ μ ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∀ g, a' + graphVec T g ∈ (rotCC A hA K).carrier →
        μ • (Aᵀ *ᵥ (a' + graphVec T g)) + (1 - μ) • x'' ∈
          sliceSet (Aᵀ * graphProj T * A) b K := by
  set P := Aᵀ * graphProj T * A with hPdef
  set Pv : Matrix (Fin (k + n)) (Fin (k + n)) ℝ := 1 - P with hPv
  have hPP : P * P = P := conjProj_mul_self hA
  have hPvPv : Pv * Pv = Pv := compl_proj_idem hPP
  set a := Aᵀ *ᵥ a' with ha
  set d := b - Pv *ᵥ a with hd
  have hPvd : Pv *ᵥ d = d := by rw [hd, mulVec_sub, hb, mulVec_mulVec, hPvPv]
  set z'' := b + (β / eucNorm d) • d with hz''
  have hz''J : z'' ∈ (matImageCC Pv K).carrier := by
    apply hdepth
    · unfold InPlane
      rw [hz'', add_sub_cancel_left, mulVec_smul, hPvd]
    · rw [hz'', add_sub_cancel_left, eucNorm_smul]
      by_cases hd0 : eucNorm d = 0
      · rw [hd0, mul_zero]; exact hβ.le
      · rw [abs_of_nonneg (div_nonneg hβ.le (eucNorm_nonneg d)), div_mul_cancel₀ _ hd0]
  obtain ⟨x'', hx''K, hPx''0⟩ := hz''J
  have hPx'' : Pv *ᵥ x'' = z'' := hPx''0
  set μ := β / (eucNorm d + β) with hμ
  have hden : 0 < eucNorm d + β := by linarith [eucNorm_nonneg d]
  have hμpos : 0 < μ := div_pos hβ hden
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hden]; linarith [eucNorm_nonneg d]
  have hcomb : μ • (Pv *ᵥ a) + (1 - μ) • z'' = b := by
    by_cases hd0 : eucNorm d = 0
    · have hd00 : d = 0 := eucNorm_eq_zero.mp hd0
      have hμ' : μ = 1 := by rw [hμ, hd0, zero_add, div_self hβ.ne']
      have hba : b = Pv *ᵥ a := sub_eq_zero.mp hd00
      rw [hμ', sub_self, zero_smul, add_zero, one_smul, ← hba]
    · have hdpos : 0 < eucNorm d := lt_of_le_of_ne (eucNorm_nonneg d) (Ne.symm hd0)
      have hkey : (1 - μ) * (β / eucNorm d) = μ := by
        rw [hμ]; field_simp; ring
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz'', hd, Pi.sub_apply]
      linear_combination (b i - (Pv *ᵥ a) i) * hkey
  have hμ₀ : β / (Dv + β) ≤ μ := by
    have hDv' : eucNorm d ≤ Dv := hDv
    exact div_le_div_of_nonneg_left hβ.le hden (by linarith)
  refine ⟨μ, x'', hμ₀, hμpos, hμ1, fun g hg => ?_⟩
  obtain ⟨x, hxK, hx⟩ := hg
  have hx' : A *ᵥ x = a' + graphVec T g := hx
  have hxa : Aᵀ *ᵥ (a' + graphVec T g) = x := by rw [← hx', hA.transpose_mulVec_mulVec]
  have hPg : Pv *ᵥ (Aᵀ *ᵥ graphVec T g) = 0 := by
    have : P *ᵥ (Aᵀ *ᵥ graphVec T g) = Aᵀ *ᵥ graphVec T g := by
      rw [hPdef]
      simp only [← mulVec_mulVec]
      rw [hA.mulVec_transpose_mulVec, graphProj_mulVec_of_mem (mem_graphSub.mpr ⟨_, rfl⟩)]
    rw [hPv, sub_mulVec, one_mulVec, this, sub_self]
  have h1 : Pv *ᵥ x = Pv *ᵥ a := by
    rw [← hxa, mulVec_add, mulVec_add, hPg, add_zero]
  rw [hxa]
  refine ⟨K.convex hxK hx''K hμpos.le (by linarith) (by ring), ?_⟩
  show P *ᵥ (μ • x + (1 - μ) • x'' - b) = μ • x + (1 - μ) • x'' - b
  have hPvq : Pv *ᵥ (μ • x + (1 - μ) • x'') = b := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, h1, hPx'', hcomb]
  have h0 : Pv *ᵥ (μ • x + (1 - μ) • x'' - b) = 0 := by rw [mulVec_sub, hPvq, hb, sub_self]
  rw [hPv, sub_mulVec, one_mulVec, sub_eq_zero] at h0
  exact h0.symm

/-- Solving the tilt equation `u = T(Mu + Nw)` when `|T| |M| ≤ 1/2`. -/
lemma exists_tilt_solve {q : ℕ} {s τ : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : ∀ u, eucNorm (M *ᵥ u) ≤ τ * eucNorm u) (hsτ : s * τ ≤ 1 / 2)
    (N : Matrix (Fin n) (Fin q) ℝ) :
    ∃ U : Matrix (Fin k) (Fin q) ℝ, (∀ w, U *ᵥ w = T *ᵥ (M *ᵥ (U *ᵥ w) + N *ᵥ w)) ∧
      ∀ w, eucNorm (U *ᵥ w) ≤ 2 * s * eucNorm (N *ᵥ w) := by
  have hTM : ∀ u, eucNorm (T *ᵥ (M *ᵥ u)) ≤ 1 / 2 * eucNorm u := by
    intro u
    have h1 := hT (M *ᵥ u)
    have h2 := mul_le_mul_of_nonneg_left (hM u) hs
    have h3 := mul_le_mul_of_nonneg_right hsτ (eucNorm_nonneg u)
    nlinarith
  set L : Matrix (Fin k) (Fin k) ℝ := 1 - T * M with hL
  have hexp : ∀ y, L *ᵥ y = y - T *ᵥ (M *ᵥ y) := by
    intro y; rw [hL, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  have hinj : Function.Injective L.mulVec := by
    intro u v huv
    have h0 : L *ᵥ (u - v) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr huv
    rw [hexp, sub_eq_zero] at h0
    have h := hTM (u - v)
    rw [← h0] at h
    have : eucNorm (u - v) = 0 := le_antisymm (by linarith) (eucNorm_nonneg _)
    exact sub_eq_zero.mp (eucNorm_eq_zero.mp this)
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  set U := L⁻¹ * (T * N) with hU
  have hsol : ∀ w, U *ᵥ w = T *ᵥ (M *ᵥ (U *ᵥ w) + N *ᵥ w) := by
    intro w
    have hLU : L *ᵥ (U *ᵥ w) = T *ᵥ (N *ᵥ w) := by
      rw [mulVec_mulVec, hU, Matrix.mul_nonsing_inv_cancel_left L (T * N) hdet, ← mulVec_mulVec]
    rw [hexp] at hLU
    rw [mulVec_add, ← hLU]; abel
  refine ⟨U, hsol, fun w => ?_⟩
  have h1 := eucNorm_add_le (T *ᵥ (M *ᵥ (U *ᵥ w))) (T *ᵥ (N *ᵥ w))
  rw [← mulVec_add, ← hsol] at h1
  have h2 := hTM (U *ᵥ w)
  have h3 := hT (N *ᵥ w)
  linarith

/-- **Lemma 12.2 for tilted discs.** If the rotated body contains the tilted disc
`a' + (u, Mu + Nw)` for `|u| ≤ r₁`, `w ∈ W`, with `|T||M| ≤ 1/2` and `2s|Nw| ≤ r₁` on `W`, then
the slice through a deep base point contains the scaled tilted disc
`μ Aᵀ(a' + (Uw, M Uw + Nw)) + (1-μ)x''` for `w ∈ W`, where `Uw = T(M Uw + Nw)` and
`|Uw| ≤ 2s|Nw|`. This is the inductive step for flags with any number of blocks. -/
theorem slice_tilted_disc (hA : IsOrthMat A) {s τ : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : ∀ u, eucNorm (M *ᵥ u) ≤ τ * eucNorm u) (hsτ : s * τ ≤ 1 / 2) {q : ℕ}
    {N : Matrix (Fin n) (Fin q) ℝ} {K : CompactConvex (k + n)} {a' : Fin (k + n) → ℝ}
    {r₁ : ℝ} {W : Set (Fin q → ℝ)}
    (hcyl : ∀ u w, eucNorm u ≤ r₁ → w ∈ W →
      a' + Fin.append u (M *ᵥ u + N *ᵥ w) ∈ (rotCC A hA K).carrier)
    (hNr : ∀ w ∈ W, 2 * s * eucNorm (N *ᵥ w) ≤ r₁) {b : Fin (k + n) → ℝ}
    (hb : (1 - Aᵀ * graphProj T * A) *ᵥ b = b) {β Dv : ℝ} (hβ : 0 < β)
    (hdepth : ∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier)
    (hDv : eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ (Aᵀ *ᵥ a')) ≤ Dv) :
    ∃ (U : Matrix (Fin k) (Fin q) ℝ) (μ : ℝ) (x'' : Fin (k + n) → ℝ),
      β / (Dv + β) ≤ μ ∧ 0 < μ ∧ μ ≤ 1 ∧
      (∀ w, U *ᵥ w = T *ᵥ (M *ᵥ (U *ᵥ w) + N *ᵥ w)) ∧
      (∀ w, eucNorm (U *ᵥ w) ≤ 2 * s * eucNorm (N *ᵥ w)) ∧
      ∀ w ∈ W,
        μ • (Aᵀ *ᵥ (a' + Fin.append (U *ᵥ w) (M *ᵥ (U *ᵥ w) + N *ᵥ w))) + (1 - μ) • x'' ∈
          sliceSet (Aᵀ * graphProj T * A) b K := by
  obtain ⟨U, hsol, hUb⟩ := exists_tilt_solve hs hT hM hsτ N
  obtain ⟨μ, x'', h0, h1, h2, hS⟩ := slice_deep_hull hA hb hβ hdepth hDv
  refine ⟨U, μ, x'', h0, h1, h2, hsol, hUb, fun w hw => ?_⟩
  have hg : Fin.append (U *ᵥ w) (M *ᵥ (U *ᵥ w) + N *ᵥ w) =
      graphVec T (M *ᵥ (U *ᵥ w) + N *ᵥ w) := by
    unfold graphVec; rw [← hsol]
  rw [hg]
  apply hS
  rw [← hg]
  exact hcyl _ _ ((hUb w).trans (hNr w hw)) hw

end DeepHull

section Slice

variable {A : Matrix (Fin (k₁ + (k₂ + n₃))) (Fin (k₁ + (k₂ + n₃))) ℝ} {T : Matrix (Fin k₁) (Fin (k₂ + n₃)) ℝ}

lemma append_sub_append {p q : ℕ} {a c : Fin p → ℝ} {b d : Fin q → ℝ} :
    Fin.append a b - Fin.append c d = Fin.append (a - c) (b - d) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

/-- **Lemma 12.2(ii): the level-2 thin radius of a slice.** -/
theorem slice_thin2 (hA : IsOrthMat A) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) {K : CompactConvex (k₁ + (k₂ + n₃))}
    {aF : Fin (k₂ + n₃) → ℝ} {RF : ℝ} (hthin : ThinF (rotCC A hA K) aF RF)
    {a₃ : Fin n₃ → ℝ} {R₃ : ℝ}
    (h₃ : ∀ z ∈ (rotCC A hA K).carrier, eucNorm (fP (k := k₂) (n := n₃) (fP z) - a₃) ≤ R₃)
    {b : Fin (k₁ + (k₂ + n₃)) → ℝ} (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty) :
    ThinF (rotCC (frameT blockSwap A) (isOrthMat_frameT blockSwap hA)
        (transportCC blockSwap (sliceCCP (Aᵀ * graphProj T * A) b K hne)))
      (Fin.append (eP (k := k₁) (n := k₂ + n₃) (A *ᵥ hne.some)) a₃) (2 * s * RF + R₃) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx₀ := hne.some_mem
  set x₀ := hne.some
  show eucNorm (fP (frameT blockSwap A *ᵥ tvec blockSwap x) - _) ≤ _
  rw [frameT_tvec, fP_tvec, append_sub_append]
  refine le_trans (ConeFrame.eucNorm_append_le _ _) ?_
  have hg := slice_diff_graph hA hx hx₀
  have hE : eP (k := k₁) (n := k₂ + n₃) (A *ᵥ x) - eP (A *ᵥ x₀) = T *ᵥ fP (A *ᵥ (x - x₀)) := by
    rw [← eP_sub, ← mulVec_sub, hg, eP_graphVec, ← hg]
  have hf : eucNorm (fP (A *ᵥ (x - x₀))) ≤ 2 * RF := by
    have h1 := hthin _ ⟨x, hx.1, rfl⟩
    have h2 := hthin _ ⟨x₀, hx₀.1, rfl⟩
    change eucNorm (fP (A *ᵥ x) - aF) ≤ RF at h1
    change eucNorm (fP (A *ᵥ x₀) - aF) ≤ RF at h2
    have e : fP (A *ᵥ (x - x₀)) = (fP (A *ᵥ x) - aF) - (fP (A *ᵥ x₀) - aF) := by
      rw [mulVec_sub, fP_sub]; abel
    rw [e]; linarith [eucNorm_sub_le (fP (A *ᵥ x) - aF) (fP (A *ᵥ x₀) - aF)]
  have h3 : eucNorm (fP (k := k₂) (n := n₃) (fP (A *ᵥ x)) - a₃) ≤ R₃ := h₃ _ ⟨x, hx.1, rfl⟩
  rw [hE]
  have h4 := hT (fP (A *ᵥ (x - x₀)))
  have h5 := mul_le_mul_of_nonneg_left hf hs
  linarith

/-- **Lemma 12.2(i): the level-2 base widths of a slice.** -/
theorem slice_base_width (hA : IsOrthMat A) {s : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) {K : CompactConvex (k₁ + (k₂ + n₃))}
    {a' : Fin (k₁ + (k₂ + n₃)) → ℝ} {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂) (hsr : s * r₂ ≤ r₁)
    (hcyl : ∀ (e : Fin k₁ → ℝ) (f₂ : Fin k₂ → ℝ), eucNorm e ≤ r₁ → eucNorm f₂ ≤ r₂ →
      a' + Fin.append e (Fin.append f₂ (0 : Fin n₃ → ℝ)) ∈ (rotCC A hA K).carrier)
    {b : Fin (k₁ + (k₂ + n₃)) → ℝ} (hb : (1 - Aᵀ * graphProj T * A) *ᵥ b = b) {β Dv : ℝ}
    (hβ : 0 < β)
    (hdepth : ∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier)
    (hDv : eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ (Aᵀ *ᵥ a')) ≤ Dv)
    (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty) :
    ∀ v, 2 * (β / (Dv + β) * r₂) * eucNorm v ≤
      ewid (rotCC (frameT blockSwap A) (isOrthMat_frameT blockSwap hA)
        (transportCC blockSwap (sliceCCP (Aᵀ * graphProj T * A) b K hne))) v := by
  set P := Aᵀ * graphProj T * A with hPdef
  obtain ⟨μ, x'', hμ₀, hμpos, hμ1, hS⟩ := slice_deep_hull hA hb hβ hdepth hDv
  set q : (Fin k₂ → ℝ) → Fin (k₁ + (k₂ + n₃)) → ℝ :=
    fun f₂ => μ • (Aᵀ *ᵥ (a' + graphVec T (Fin.append f₂ (0 : Fin n₃ → ℝ)))) + (1 - μ) • x''
    with hq
  have hqS : ∀ f₂, eucNorm f₂ ≤ r₂ → q f₂ ∈ sliceSet P b K := by
    intro f₂ hf₂
    have he : eucNorm (T *ᵥ Fin.append f₂ (0 : Fin n₃ → ℝ)) ≤ r₁ := by
      have h1 := hT (Fin.append f₂ (0 : Fin n₃ → ℝ))
      rw [eucNorm_append_zero] at h1
      linarith [mul_le_mul_of_nonneg_left hf₂ hs]
    exact hS _ (hcyl _ _ he hf₂)
  -- the widths
  intro v
  have hμ₀0 : 0 ≤ β / (Dv + β) * r₂ := by
    have : 0 ≤ Dv := le_trans (eucNorm_nonneg _) hDv
    positivity
  by_cases hv : eucNorm v = 0
  · rw [hv, mul_zero]; exact ewid_nonneg _ v
  have hvpos : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv)
  set f := (r₂ / eucNorm v) • v with hf
  have hfn : eucNorm f = r₂ := by
    rw [hf, eucNorm_smul, abs_of_nonneg (div_nonneg hr₂ hvpos.le), div_mul_cancel₀ _ hv]
  have hfn' : eucNorm (-f) = r₂ := by rw [show -f = (-1 : ℝ) • f by simp, eucNorm_smul]; simp [hfn]
  have hp := hqS f hfn.le
  have hm := hqS (-f) hfn'.le
  have hw := dot_eP_sub_le_ewid (rotCC (frameT blockSwap A) (isOrthMat_frameT blockSwap hA)
      (transportCC blockSwap (sliceCCP P b K hne))) v
    (p := frameT blockSwap A *ᵥ tvec blockSwap (q f)) (q := frameT blockSwap A *ᵥ tvec blockSwap (q (-f)))
    ⟨tvec blockSwap (q f), ⟨q f, hp, rfl⟩, rfl⟩ ⟨tvec blockSwap (q (-f)), ⟨q (-f), hm, rfl⟩, rfl⟩
  have hdiff : eP (k := k₂) (n := k₁ + n₃) (frameT blockSwap A *ᵥ tvec blockSwap (q f)) -
      eP (frameT blockSwap A *ᵥ tvec blockSwap (q (-f))) = (2 * μ) • f := by
    rw [frameT_tvec, frameT_tvec, eP_tvec, eP_tvec, ← eP_sub, ← fP_sub, ← mulVec_sub]
    have e : q f - q (-f) = μ • (Aᵀ *ᵥ (graphVec T (Fin.append f (0 : Fin n₃ → ℝ)) -
        graphVec T (Fin.append (-f) 0))) := by
      simp only [hq, mulVec_add, mulVec_sub]; module
    rw [e, mulVec_smul, hA.mulVec_transpose_mulVec]
    funext i
    simp [eP, fP, graphVec]
    ring
  rw [hdiff, dot_smul_right] at hw
  have hvv : dot v f = r₂ * eucNorm v := by
    have hsq : eucNormSq v = eucNorm v ^ 2 := by rw [eucNorm, Real.sq_sqrt (eucNormSq_nonneg v)]
    rw [hf, dot_smul_right, ← eucNormSq_eq_dot, hsq]
    field_simp
    linear_combination r₂ * hsq
  rw [hvv] at hw
  have : 2 * (β / (Dv + β) * r₂) * eucNorm v ≤ 2 * μ * (r₂ * eucNorm v) := by
    have := mul_le_mul_of_nonneg_right hμ₀ (by positivity : 0 ≤ 2 * (r₂ * eucNorm v))
    nlinarith
  linarith

end Slice

section LevelSlices

variable {k n : ℕ}

/-- **One level of a flag.** A body with base widths `≥ 2r|v|`, thin radius `R_F ≤ κr` and
outer radius `B` in the frame `A` lies in the level's step class, provided every slice through a
deep base point of a plane `Aᵀ graph(T)` with `|T| ≤ s` lies in the tail class. The slice
hypotheses passed on are those of Lemma 12.2: `b` is in the normal plane, has depth `βr` in
`π_V K`, and lies within `2B` of the projection of every point of `K`. -/
theorem level_stepReg {R : ℕ} {h ε η c κ κd Θ β s cT Λ : ℝ}
    (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (L : FlagLevel k n R h ε η c κ κd Θ β s cT Λ)
    {K : CompactConvex (k + n)} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {aF : Fin n → ℝ} {r RF B : ℝ} {x₀ : Fin (k + n) → ℝ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hr : 0 < r)
    (hbase : ∀ v, 2 * r * eucNorm v ≤ ewid (rotCC A hA K) v)
    (hthin : ThinF (rotCC A hA K) aF RF) (hRF0 : 0 ≤ RF) (hRF : RF ≤ κ * r)
    (hB : ∀ p ∈ K.carrier, eucNorm (p - x₀) ≤ B) (hBΘ : B ≤ Θ * c * r)
    (hBΛ : B ≤ Λ * (2 / (((k : ℝ) + 1) * (1 + cT)) - κ) * r)
    {Tail : CompactConvex (k + n) → Prop}
    (hS : ∀ (T : Matrix (Fin k) (Fin n) ℝ) (b : Fin (k + n) → ℝ)
      (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty),
      (∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) →
      (1 - Aᵀ * graphProj T * A) *ᵥ b = b →
      (∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β * r →
        y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier) →
      (∀ a ∈ K.carrier, eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ a) ≤ 2 * B) →
      Tail (sliceCCP (Aᵀ * graphProj T * A) b K hne)) :
    StepReg D Q c κ Θ β Tail K := by
  refine L.stepReg D Q hA hk hn hr hbase hthin hRF0 hRF hB hBΘ hBΛ ?_
  obtain ⟨ρ, emin, hlo, hF, hRFρ, hemin, hw, hx₀⟩ :=
    L.frameData hA hk hn hr hbase hthin hRF0 hRF hB hBΘ
  obtain ⟨T, hPT, hT⟩ := designProj_rep D L.gap hA hF hRFρ hemin hw hx₀
  have hG := gapRegime0_of_frame D Q L.gap L.hcT L.hΛ₀ L.hη₀
    (frameRegime_of_widths hA hk hn hr hbase hthin hRF0 hRF hB L.gap.hc L.gap.hκ L.hct
      L.hcT0 L.hsm L.hκT L.hΘ0 L.hΛ₀ hBΘ hBΛ L.hβ)
  have hdepth := hG.core.depth
  have hrho : r ≤ rho K k := rho_ge_of_base hA hk hbase
  rw [hPT] at hdepth
  rw [hPT]
  intro hne
  set P := Aᵀ * graphProj T * A with hPdef
  have hPP : P * P = P := conjProj_mul_self hA
  have hPs : Pᵀ = P := by
    rw [hPdef, transpose_mul, transpose_mul, transpose_transpose, graphProj_transpose,
      Matrix.mul_assoc]
  set b := basePoint Q P K with hbdef
  have hb : (1 - P) *ᵥ b = b := by
    rw [hbdef, basePoint, mulVec_mulVec, compl_proj_idem hPP]
  have hβ := L.gap.hβ₀
  have hβpos : 0 < β * r := mul_pos hβ hr
  have hdepth' : ∀ y, InPlane (1 - P) b y → eucNorm (y - b) ≤ β * r →
      y ∈ (matImageCC (1 - P) K).carrier :=
    fun y hy hyb => hdepth y hy (hyb.trans (mul_le_mul_of_nonneg_left hrho hβ.le))
  refine hS T b hne hT hb hdepth' fun a haK => ?_
  obtain ⟨x, hxK, hxb⟩ := hdepth' b (by unfold InPlane; rw [sub_self, mulVec_zero])
    (by rw [sub_self, eucNorm_zero]; exact hβpos.le)
  have hxb' : (1 - P) *ᵥ x = b := hxb
  rw [← hxb', ← mulVec_sub]
  refine le_trans (eucNorm_proj_le (compl_proj_symm hPs) (compl_proj_idem hPP) _) ?_
  have h1 := eucNorm_sub_le_trans x x₀ a
  rw [eucNorm_sub_rev x₀] at h1
  linarith [hB x hxK, hB a haK]

end LevelSlices

section Assembly

lemma append_zero_zero {a b : ℕ} : Fin.append (0 : Fin a → ℝ) (0 : Fin b → ℝ) = 0 := by
  funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

/-- The level-1 base widths from the cylinder. -/
lemma cyl_base_width {A : Matrix (Fin (k₁ + (k₂ + n₃))) (Fin (k₁ + (k₂ + n₃))) ℝ} (hA : IsOrthMat A)
    {K : CompactConvex (k₁ + (k₂ + n₃))} {a' : Fin (k₁ + (k₂ + n₃)) → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hcyl : ∀ (e : Fin k₁ → ℝ) (f₂ : Fin k₂ → ℝ), eucNorm e ≤ r₁ → eucNorm f₂ ≤ r₂ →
      a' + Fin.append e (Fin.append f₂ (0 : Fin n₃ → ℝ)) ∈ (rotCC A hA K).carrier) :
    ∀ v, 2 * r₁ * eucNorm v ≤ ewid (rotCC A hA K) v := by
  intro v
  by_cases hv : eucNorm v = 0
  · rw [hv, mul_zero]; exact ewid_nonneg _ v
  have hvpos : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv)
  set e := (r₁ / eucNorm v) • v with he
  have hen : eucNorm e = r₁ := by
    rw [he, eucNorm_smul, abs_of_nonneg (div_nonneg hr₁ hvpos.le), div_mul_cancel₀ _ hv]
  have hen' : eucNorm (-e) = r₁ := by
    rw [show -e = (-1 : ℝ) • e by simp, eucNorm_smul]; simp [hen]
  have h0 : eucNorm (0 : Fin k₂ → ℝ) ≤ r₂ := by rw [eucNorm_zero]; exact hr₂
  have hw := dot_eP_sub_le_ewid (rotCC A hA K) v (hcyl e 0 hen.le h0) (hcyl (-e) 0 hen'.le h0)
  have hd : eP (k := k₁) (n := k₂ + n₃) (a' + Fin.append e (Fin.append (0 : Fin k₂ → ℝ) (0 : Fin n₃ → ℝ))) -
      eP (a' + Fin.append (-e) (Fin.append (0 : Fin k₂ → ℝ) (0 : Fin n₃ → ℝ))) = (2 : ℝ) • e := by
    funext i; simp [eP]; ring
  rw [hd, dot_smul_right] at hw
  have hsq : eucNormSq v = eucNorm v ^ 2 := by rw [eucNorm, Real.sq_sqrt (eucNormSq_nonneg v)]
  have hve : dot v e = r₁ * eucNorm v := by
    rw [he, dot_smul_right, ← eucNormSq_eq_dot, hsq]
    field_simp
    linear_combination r₁ * hsq
  rw [hve] at hw
  linarith

/-- **The three-block flag class.** In a rotated frame the body contains the cylinder
`a' + B_{E₁}(r₁) × B_{E₂}(r₂) × {0}`, its thin coordinates `E₂ ⊕ E₃` stay within `R_F` of `a_F`,
its `E₃` coordinates within `R₃` of `a₃`, and it has outer radius `B`. -/
def Flag3 (r₁ r₂ RF R₃ B : ℝ) (K : CompactConvex (k₁ + (k₂ + n₃))) : Prop :=
  ∃ (A : Matrix (Fin (k₁ + (k₂ + n₃))) (Fin (k₁ + (k₂ + n₃))) ℝ) (hA : IsOrthMat A)
    (a' : Fin (k₁ + (k₂ + n₃)) → ℝ) (aF : Fin (k₂ + n₃) → ℝ) (a₃ : Fin n₃ → ℝ)
    (x₀ : Fin (k₁ + (k₂ + n₃)) → ℝ),
    (∀ (e : Fin k₁ → ℝ) (f₂ : Fin k₂ → ℝ), eucNorm e ≤ r₁ → eucNorm f₂ ≤ r₂ →
      a' + Fin.append e (Fin.append f₂ (0 : Fin n₃ → ℝ)) ∈ (rotCC A hA K).carrier) ∧
    ThinF (rotCC A hA K) aF RF ∧
    (∀ z ∈ (rotCC A hA K).carrier, eucNorm (fP (k := k₂) (n := n₃) (fP z) - a₃) ≤ R₃) ∧
    ∀ p ∈ K.carrier, eucNorm (p - x₀) ≤ B

variable {R₁ R₂ : ℕ} {h₁ ε₁ η₁ h₂ ε₂ η₂ : ℝ}
  {c₁ κ₁ κd₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ κd₂ Θ₂ β₂ s₂ cT₂ Λ₂ : ℝ}

set_option maxHeartbeats 2000000 in
/-- **Lemma 12.2 for three-block flags.** A body of the flag class is in the level-1 step class
whose slices are in the level-2 step class (with the Steiner point as the last level), under the
explicit radius conditions; the level-2 base half-width is `μ r₂`, `μ = β₁ r₁ / (2B + β₁ r₁)`, and the
level-1 tilt is `s₁`. -/
theorem flag3_stepReg
    (D₁ : GaussDesignData (k₁ + (k₂ + n₃)) R₁ h₁ ε₁) (Q₁ : RationalDesign (k₁ + (k₂ + n₃)) η₁)
    (D₂ : GaussDesignData (k₂ + (k₁ + n₃)) R₂ h₂ ε₂) (Q₂ : RationalDesign (k₂ + (k₁ + n₃)) η₂)
    (L₁ : FlagLevel k₁ (k₂ + n₃) R₁ h₁ ε₁ η₁ c₁ κ₁ κd₁ Θ₁ β₁ s₁ cT₁ Λ₁)
    (L₂ : FlagLevel k₂ (k₁ + n₃) R₂ h₂ ε₂ η₂ c₂ κ₂ κd₂ Θ₂ β₂ s₂ cT₂ Λ₂)
    {r₁ r₂ RF R₃ B : ℝ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hRF0 : 0 ≤ RF)
    (hR₃ : 0 ≤ R₃) (hRF₁ : RF ≤ κ₁ * r₁) (hBΘ₁ : B ≤ Θ₁ * c₁ * r₁)
    (hBΛ₁ : B ≤ Λ₁ * (2 / (((k₁ : ℝ) + 1) * (1 + cT₁)) - κ₁) * r₁) (hsr : s₁ * r₂ ≤ r₁)
    (hRF₂ : 2 * s₁ * RF + R₃ ≤ κ₂ * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂))
    (hBΘ₂ : (1 + s₁) * (2 * RF) ≤ Θ₂ * c₂ * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂))
    (hBΛ₂ : (1 + s₁) * (2 * RF) ≤
      Λ₂ * (2 / (((k₂ : ℝ) + 1) * (1 + cT₂)) - κ₂) * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂))
    {K : CompactConvex (k₁ + (k₂ + n₃))} (hK : Flag3 r₁ r₂ RF R₃ B K) :
    StepReg D₁ Q₁ c₁ κ₁ Θ₁ β₁
      (fun S => StepReg D₂ Q₂ c₂ κ₂ Θ₂ β₂ (fun _ => True) (transportCC blockSwap S)) K := by
  obtain ⟨A, hA, a', aF, a₃, x₀, hcyl, hthin, h₃, hB⟩ := hK
  have hn : 1 ≤ k₂ + n₃ := le_trans hk₂ (Nat.le_add_right k₂ n₃)
  have hn₂ : 1 ≤ k₁ + n₃ := le_trans hk₁ (Nat.le_add_right k₁ n₃)
  have hbase₁ := cyl_base_width hA hr₁.le hr₂.le hcyl
  -- the cylinder centre is a point of `K`
  have haK : Aᵀ *ᵥ a' ∈ K.carrier := by
    have h0 : eucNorm (0 : Fin k₁ → ℝ) ≤ r₁ := by rw [eucNorm_zero]; exact hr₁.le
    have h0' : eucNorm (0 : Fin k₂ → ℝ) ≤ r₂ := by rw [eucNorm_zero]; exact hr₂.le
    obtain ⟨x, hxK, hx⟩ := hcyl 0 0 h0 h0'
    have hx' : A *ᵥ x = a' := by
      have : A *ᵥ x = a' + Fin.append (0 : Fin k₁ → ℝ) (Fin.append (0 : Fin k₂ → ℝ) (0 : Fin n₃ → ℝ)) := hx
      rw [this, append_zero_zero, append_zero_zero, add_zero]
    rw [← hx', hA.transpose_mulVec_mulVec]; exact hxK
  have hB0 : 0 ≤ B := le_trans (eucNorm_nonneg _) (hB _ haK)
  -- level 1
  refine level_stepReg D₁ Q₁ L₁ hA hk₁ hn hr₁ hbase₁ hthin hRF0 hRF₁ hB hBΘ₁ hBΛ₁ ?_
  intro T b hne hT hb hdepth' hDvK
  have hs₁ : 0 ≤ s₁ := s_nonneg L₁.gap
  have hβpos : 0 < β₁ * r₁ := mul_pos L₁.gap.hβ₀ hr₁
  have hDv := hDvK _ haK
  set P := Aᵀ * graphProj T * A with hPdef
  -- level 2
  have hρ₂ : 0 < β₁ * r₁ / (2 * B + β₁ * r₁) * r₂ := by
    have : 0 < 2 * B + β₁ * r₁ := by linarith
    positivity
  have hwidth := slice_base_width hA hs₁ hT hr₂.le hsr hcyl hb hβpos hdepth' hDv hne
  have hthin₂ := slice_thin2 hA hs₁ hT hthin h₃ hne
  have hout := slice_outer hA hs₁ hT hthin hne.some_mem
  have hout' : ∀ p ∈ (transportCC blockSwap (sliceCCP P b K hne)).carrier,
      eucNorm (p - tvec blockSwap hne.some) ≤ (1 + s₁) * (2 * RF) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← tvec_sub, eucNorm_tvec]; exact hout x hx
  exact L₂.stepReg D₂ Q₂ (isOrthMat_frameT blockSwap hA) hk₂ hn₂ hρ₂ hwidth hthin₂
    (by positivity) hRF₂ hout' hBΘ₂ hBΛ₂ (fun _ => trivial)

/-- The three-block flag class with each body's own radii. -/
def Flag3Reg (k₁ k₂ n₃ : ℕ) (c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ : ℝ)
    (K : CompactConvex (k₁ + (k₂ + n₃))) : Prop :=
  ∃ r₁ r₂ RF R₃ B : ℝ, 0 < r₁ ∧ 0 < r₂ ∧ 0 ≤ RF ∧ 0 ≤ R₃ ∧ RF ≤ κ₁ * r₁ ∧
    B ≤ Θ₁ * c₁ * r₁ ∧ B ≤ Λ₁ * (2 / (((k₁ : ℝ) + 1) * (1 + cT₁)) - κ₁) * r₁ ∧
    s₁ * r₂ ≤ r₁ ∧
    2 * s₁ * RF + R₃ ≤ κ₂ * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂) ∧
    (1 + s₁) * (2 * RF) ≤ Θ₂ * c₂ * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂) ∧
    (1 + s₁) * (2 * RF) ≤
      Λ₂ * (2 / (((k₂ : ℝ) + 1) * (1 + cT₂)) - κ₂) * (β₁ * r₁ / (2 * B + β₁ * r₁) * r₂) ∧
    Flag3 r₁ r₂ RF R₃ B K

/-- **Theorem 12.3 for three-block flags.** The three-level selector (design steps at both cuts,
the Steiner point on the last slice) is translation equivariant, selects a point of every body of
the flag class, and is Lipschitz there with the recursive constant. -/
theorem flag3_selector (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (D₁ : GaussDesignData (k₁ + (k₂ + n₃)) R₁ h₁ ε₁) (Q₁ : RationalDesign (k₁ + (k₂ + n₃)) η₁)
    (D₂ : GaussDesignData (k₂ + (k₁ + n₃)) R₂ h₂ ε₂) (Q₂ : RationalDesign (k₂ + (k₁ + n₃)) η₂)
    (L₁ : FlagLevel k₁ (k₂ + n₃) R₁ h₁ ε₁ η₁ c₁ κ₁ κd₁ Θ₁ β₁ s₁ cT₁ Λ₁)
    (L₂ : FlagLevel k₂ (k₁ + n₃) R₂ h₂ ε₂ η₂ c₂ κ₂ κd₂ Θ₂ β₂ s₂ cT₂ Λ₂) :
    let σ₂ := stepSel D₂ Q₂ steinerPoint c₂ κ₂ Θ₂ β₂ (fun _ => True)
    let σ := stepSel D₁ Q₁ (fun S => tvec blockSwap.symm (σ₂ (transportCC blockSwap S)))
      c₁ κ₁ Θ₁ β₁
      (fun S => StepReg D₂ Q₂ c₂ κ₂ Θ₂ β₂ (fun _ => True) (transportCC blockSwap S))
    let C := stepConst k₁ (k₂ + n₃) η₁
      (stepConst k₂ (k₁ + n₃) η₂ (steinerConst (k₂ + (k₁ + n₃))) c₂ κ₂ κd₂ Θ₂ β₂ s₂)
      c₁ κ₁ κd₁ Θ₁ β₁ s₁
    (∀ (K : CompactConvex (k₁ + (k₂ + n₃))) (a : Fin (k₁ + (k₂ + n₃)) → ℝ),
      σ (translateCC K a) = σ K + a) ∧
    (∀ K, Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K → σ K ∈ K.carrier) ∧
    ∀ (K L : CompactConvex (k₁ + (k₂ + n₃))) (δ : ℝ),
      Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K →
      Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ L → 0 ≤ δ → EucHausdorffLe K L δ →
      eucNorm (σ K - σ L) ≤ C * δ := by
  intro σ₂ σ C
  have hT := (Recursive.step D₁ Q₁ c₁ κ₁ κd₁ Θ₁ β₁ s₁ L₁.gap
    (Recursive.transport blockSwap
      (Recursive.step D₂ Q₂ c₂ κ₂ κd₂ Θ₂ β₂ s₂ L₂.gap (Recursive.base _)))).lipTail
  have hreg : ∀ K, Flag3Reg k₁ k₂ n₃ c₁ κ₁ Θ₁ β₁ s₁ cT₁ Λ₁ c₂ κ₂ Θ₂ cT₂ Λ₂ K →
      StepReg D₁ Q₁ c₁ κ₁ Θ₁ β₁
        (fun S => StepReg D₂ Q₂ c₂ κ₂ Θ₂ β₂ (fun _ => True) (transportCC blockSwap S)) K := by
    rintro K ⟨r₁, r₂, RF, R₃, B, hr₁, hr₂, hRF0, hR₃, hRF₁, hBΘ₁, hBΛ₁, hsr, hRF₂, hBΘ₂, hBΛ₂, hK⟩
    exact flag3_stepReg D₁ Q₁ D₂ Q₂ L₁ L₂ hk₁ hk₂ hr₁ hr₂ hRF0 hR₃ hRF₁ hBΘ₁ hBΛ₁ hsr hRF₂ hBΘ₂ hBΛ₂ hK
  exact ⟨hT.trans, fun K hK => hT.mem K (hreg K hK),
    fun K L δ hK hL hδ hH => hT.lip K L δ (hreg K hK) (hreg L hL) hδ hH⟩

end Assembly

end FlagSlices
end DefinableSelector
