import DefinableSelector.FlagSlices

/-!
# Flags with any number of blocks: the level transition

At a level the coordinates are `Fin (k + (q + p))`: the current base `E` (`k`), the later bases
(`q`), and the other directions (`p`: the final thin block and the earlier bases). The flag
invariant is a **tilted disc** (`TDisc`): the rotated body contains
`a' + (u, w, Mu + Nw)` for `|u| ≤ r` and `w ∈ W`, so the later-base coordinates follow the
parameters exactly and only the `p` coordinates are tilted.

* `tdisc_base_width`: a tilted disc gives base widths `≥ 2r|v|`.
* `tdisc_slice`: if `q = k' + q'`, the slice of the level's selector through a deep base point,
  relabelled to the next level's coordinates `Fin (k' + (q' + (p + k)))` (`rotBlocks`, frame
  `P_τ A P_τᵀ`), again contains a tilted disc, with parameters scaled by `μ ≥ β/(D_V+β)` and tilts
  `|M'|, |N'| ≤ 2s(1+ν)(1+τ) + ν`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagChain

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector GapSelectorFrame GapRecursion SliceRegime GapSelectorDesign GapSelectorTheorem
  GapSelectorLipschitz SelectorScale IntrinsicWidths GaussDesign RationalDesigns
  GapSelectorRegime FlagSlices

section Blocks

variable {a b c : ℕ}

/-- Stacking two matrices: `(X; Y) v = (Xv, Yv)`. -/
def stackMat (X : Matrix (Fin a) (Fin c) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ) :
    Matrix (Fin (a + b)) (Fin c) ℝ :=
  Matrix.of fun i j => Fin.addCases (motive := fun _ => ℝ) (fun i => X i j) (fun i => Y i j) i

lemma stackMat_mulVec (X : Matrix (Fin a) (Fin c) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ)
    (v : Fin c → ℝ) : stackMat X Y *ᵥ v = Fin.append (X *ᵥ v) (Y *ᵥ v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [stackMat, mulVec, dotProduct]

lemma append_add_append {x z : Fin a → ℝ} {y w : Fin b → ℝ} :
    Fin.append x y + Fin.append z w = Fin.append (x + z) (y + w) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma smul_append (t : ℝ) (x : Fin a → ℝ) (y : Fin b → ℝ) :
    t • Fin.append x y = Fin.append (t • x) (t • y) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma tvec_smul {m m' : ℕ} (τ : Fin m' ≃ Fin m) (t : ℝ) (z : Fin m → ℝ) :
    tvec τ (t • z) = t • tvec τ z := rfl

end Blocks

section Rot

variable {k k' q' p : ℕ}

/-- The relabelling `(E', Q', P, E) → (E, (E', Q'), P)` from the next level's coordinates to the
current one: the next base moves to the front and the current base joins the other
directions. -/
def rotBlocks : Fin (k' + (q' + (p + k))) ≃ Fin (k + ((k' + q') + p)) where
  toFun := Fin.addCases (motive := fun _ => Fin (k + ((k' + q') + p)))
    (fun j => Fin.natAdd k (Fin.castAdd p (Fin.castAdd q' j)))
    (fun i => Fin.addCases (motive := fun _ => Fin (k + ((k' + q') + p)))
      (fun l => Fin.natAdd k (Fin.castAdd p (Fin.natAdd k' l)))
      (fun i => Fin.addCases (motive := fun _ => Fin (k + ((k' + q') + p)))
        (fun t => Fin.natAdd k (Fin.natAdd (k' + q') t))
        (fun e => Fin.castAdd ((k' + q') + p) e) i) i)
  invFun := Fin.addCases (motive := fun _ => Fin (k' + (q' + (p + k))))
    (fun e => Fin.natAdd k' (Fin.natAdd q' (Fin.natAdd p e)))
    (fun i => Fin.addCases (motive := fun _ => Fin (k' + (q' + (p + k))))
      (fun x => Fin.addCases (motive := fun _ => Fin (k' + (q' + (p + k))))
        (fun j => Fin.castAdd (q' + (p + k)) j)
        (fun l => Fin.natAdd k' (Fin.castAdd (p + k) l)) x)
      (fun t => Fin.natAdd k' (Fin.natAdd q' (Fin.castAdd k t))) i)
  left_inv i := by
    refine Fin.addCases (fun j => ?_) (fun i => ?_) i
    · simp
    · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
      · simp
      · refine Fin.addCases (fun t => ?_) (fun e => ?_) i <;> simp
  right_inv i := by
    refine Fin.addCases (fun e => ?_) (fun i => ?_) i
    · simp
    · refine Fin.addCases (fun x => ?_) (fun t => ?_) i
      · refine Fin.addCases (fun j => ?_) (fun l => ?_) x <;> simp
      · simp

lemma tvec_rot (e : Fin k → ℝ) (w₁ : Fin k' → ℝ) (w₂ : Fin q' → ℝ) (t : Fin p → ℝ) :
    tvec rotBlocks (Fin.append e (Fin.append (Fin.append w₁ w₂) t)) =
      Fin.append w₁ (Fin.append w₂ (Fin.append t e)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun i => ?_) i
  · simp [tvec, rotBlocks]
  · refine Fin.addCases (fun l => ?_) (fun i => ?_) i
    · simp [tvec, rotBlocks]
    · refine Fin.addCases (fun t => ?_) (fun e => ?_) i <;> simp [tvec, rotBlocks]

end Rot

section Transition

variable {k k' q' p : ℕ}

/-- **The tilted-disc invariant.** In the frame `A` the body contains `a' + (u, w, Mu + Nw)` for
`|u| ≤ r` and `w ∈ W`. -/
def TDisc {q : ℕ} (A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ) (hA : IsOrthMat A)
    (S : CompactConvex (k + (q + p))) (a' : Fin (k + (q + p)) → ℝ)
    (M : Matrix (Fin p) (Fin k) ℝ) (N : Matrix (Fin p) (Fin q) ℝ) (r : ℝ)
    (W : Set (Fin q → ℝ)) : Prop :=
  ∀ u w, eucNorm u ≤ r → w ∈ W →
    a' + Fin.append u (Fin.append w (M *ᵥ u + N *ᵥ w)) ∈ (rotCC A hA S).carrier

/-- A tilted disc gives base widths `≥ 2r|v|`. -/
theorem tdisc_base_width {q : ℕ} {A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ}
    (hA : IsOrthMat A) {S : CompactConvex (k + (q + p))} {a' : Fin (k + (q + p)) → ℝ}
    {M : Matrix (Fin p) (Fin k) ℝ} {N : Matrix (Fin p) (Fin q) ℝ} {r : ℝ}
    {W : Set (Fin q → ℝ)} (hD : TDisc A hA S a' M N r W) (hr : 0 ≤ r) (h0 : (0 : Fin q → ℝ) ∈ W) :
    ∀ v, 2 * r * eucNorm v ≤ ewid (rotCC A hA S) v := by
  intro v
  by_cases hv : eucNorm v = 0
  · rw [hv, mul_zero]; exact ewid_nonneg _ v
  have hvpos : 0 < eucNorm v := lt_of_le_of_ne (eucNorm_nonneg v) (Ne.symm hv)
  set e := (r / eucNorm v) • v with he
  have hen : eucNorm e = r := by
    rw [he, eucNorm_smul, abs_of_nonneg (div_nonneg hr hvpos.le), div_mul_cancel₀ _ hv]
  have hen' : eucNorm (-e) = r := by
    rw [show -e = (-1 : ℝ) • e by simp, eucNorm_smul]; simp [hen]
  have hw := dot_eP_sub_le_ewid (rotCC A hA S) v (hD e 0 hen.le h0) (hD (-e) 0 hen'.le h0)
  have hd : eP (k := k) (n := q + p) (a' + Fin.append e (Fin.append (0 : Fin q → ℝ)
      (M *ᵥ e + N *ᵥ (0 : Fin q → ℝ)))) -
      eP (a' + Fin.append (-e) (Fin.append (0 : Fin q → ℝ) (M *ᵥ (-e) + N *ᵥ (0 : Fin q → ℝ)))) =
      (2 : ℝ) • e := by
    funext i; simp [eP]; ring
  rw [hd, dot_smul_right] at hw
  have hsq : eucNormSq v = eucNorm v ^ 2 := by rw [eucNorm, Real.sq_sqrt (eucNormSq_nonneg v)]
  have hve : dot v e = r * eucNorm v := by
    rw [he, dot_smul_right, ← eucNormSq_eq_dot, hsq]
    field_simp
    linear_combination r * hsq
  rw [hve] at hw
  linarith

/-- **The level transition (Lemma 12.2 for any number of blocks).** The slice through a deep
base point of a tilted plane `Aᵀ graph(T)`, `|T| ≤ s`, relabelled by `rotBlocks`, contains a
tilted disc for the next level: base parameter `u'` (any radius `r'`), later-base parameter `w'`,
whenever `(u', w')/μ ∈ W`; its tilts are bounded by `2s(1+ν)(1+τ) + ν`. -/
theorem tdisc_slice
    {A : Matrix (Fin (k + ((k' + q') + p))) (Fin (k + ((k' + q') + p))) ℝ} (hA : IsOrthMat A)
    {T : Matrix (Fin k) (Fin ((k' + q') + p)) ℝ} {s τ ν : ℝ} (hs : 0 ≤ s)
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    {M : Matrix (Fin p) (Fin k) ℝ} {N : Matrix (Fin p) (Fin (k' + q')) ℝ}
    (hM : ∀ u, eucNorm (M *ᵥ u) ≤ τ * eucNorm u) (hN : ∀ w, eucNorm (N *ᵥ w) ≤ ν * eucNorm w)
    (hτ : 0 ≤ τ) (hsτ : s * τ ≤ 1 / 2)
    {K : CompactConvex (k + ((k' + q') + p))} {a' : Fin (k + ((k' + q') + p)) → ℝ} {r : ℝ}
    {W : Set (Fin (k' + q') → ℝ)} (hD : TDisc A hA K a' M N r W)
    (hW : ∀ w ∈ W, 2 * s * ((1 + ν) * eucNorm w) ≤ r)
    {b : Fin (k + ((k' + q') + p)) → ℝ}
    (hb : (1 - Aᵀ * graphProj T * A) *ᵥ b = b) {β Dv : ℝ} (hβ : 0 < β)
    (hdepth : ∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier)
    (hDv : eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ (Aᵀ *ᵥ a')) ≤ Dv)
    (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty) :
    ∃ (μ : ℝ) (a'' : Fin (k' + (q' + (p + k))) → ℝ) (M' : Matrix (Fin (p + k)) (Fin k') ℝ)
      (N' : Matrix (Fin (p + k)) (Fin q') ℝ),
      β / (Dv + β) ≤ μ ∧ 0 < μ ∧ μ ≤ 1 ∧
      (∀ u, eucNorm (M' *ᵥ u) ≤ (2 * s * (1 + ν) * (1 + τ) + ν) * eucNorm u) ∧
      (∀ w, eucNorm (N' *ᵥ w) ≤ (2 * s * (1 + ν) * (1 + τ) + ν) * eucNorm w) ∧
      ∀ r', TDisc (frameT rotBlocks A) (isOrthMat_frameT rotBlocks hA)
        (transportCC rotBlocks (sliceCCP (Aᵀ * graphProj T * A) b K hne)) a'' M' N' r'
        {w' | ∀ u', eucNorm u' ≤ r' → Fin.append (μ⁻¹ • u') (μ⁻¹ • w') ∈ W} := by
  set Mf : Matrix (Fin ((k' + q') + p)) (Fin k) ℝ := stackMat 0 M with hMf
  set Nf : Matrix (Fin ((k' + q') + p)) (Fin (k' + q')) ℝ := stackMat 1 N with hNf
  have hMNf : ∀ u w, Mf *ᵥ u + Nf *ᵥ w = Fin.append w (M *ᵥ u + N *ᵥ w) := by
    intro u w
    rw [hMf, hNf, stackMat_mulVec, stackMat_mulVec, append_add_append, zero_mulVec, one_mulVec,
      zero_add]
  have hMb : ∀ u, eucNorm (Mf *ᵥ u) ≤ τ * eucNorm u := by
    intro u; rw [hMf, stackMat_mulVec, zero_mulVec, DesignFrame.eucNorm_zero_append]; exact hM u
  have hNb : ∀ w, eucNorm (Nf *ᵥ w) ≤ (1 + ν) * eucNorm w := by
    intro w; rw [hNf, stackMat_mulVec, one_mulVec]
    have h1 := ConeFrame.eucNorm_append_le w (N *ᵥ w)
    have h2 := hN w
    linarith
  have hcyl : ∀ u w, eucNorm u ≤ r → w ∈ W →
      a' + Fin.append u (Mf *ᵥ u + Nf *ᵥ w) ∈ (rotCC A hA K).carrier := by
    intro u w hu hw; rw [hMNf]; exact hD u w hu hw
  have hNr : ∀ w ∈ W, 2 * s * eucNorm (Nf *ᵥ w) ≤ r := fun w hw =>
    le_trans (mul_le_mul_of_nonneg_left (hNb w) (by linarith)) (hW w hw)
  obtain ⟨U, μ, x'', h0, hμ, hμ1, hsol, hUb, hS⟩ :=
    slice_tilted_disc hA hs hT hMb hsτ hcyl hNr hb hβ hdepth hDv
  -- the next tilts
  set E₁ : Matrix (Fin (k' + q')) (Fin k') ℝ := stackMat 1 0 with hE₁
  set E₂ : Matrix (Fin (k' + q')) (Fin q') ℝ := stackMat 0 1 with hE₂
  set M' := stackMat ((M * U + N) * E₁) (U * E₁) with hM'
  set N' := stackMat ((M * U + N) * E₂) (U * E₂) with hN'
  have hE₁v : ∀ u, E₁ *ᵥ u = Fin.append u (0 : Fin q' → ℝ) := by
    intro u; rw [hE₁, stackMat_mulVec, one_mulVec, zero_mulVec]
  have hE₂v : ∀ w, E₂ *ᵥ w = Fin.append (0 : Fin k' → ℝ) w := by
    intro w; rw [hE₂, stackMat_mulVec, one_mulVec, zero_mulVec]
  have hUb' : ∀ w, eucNorm (U *ᵥ w) ≤ 2 * s * (1 + ν) * eucNorm w := fun w => by
    have h1 := hUb w
    have h2 := mul_le_mul_of_nonneg_left (hNb w) (by linarith : (0 : ℝ) ≤ 2 * s)
    linarith
  have hM'v : ∀ u, M' *ᵥ u =
      Fin.append ((M * U + N) *ᵥ (E₁ *ᵥ u)) (U *ᵥ (E₁ *ᵥ u)) := by
    intro u; simp only [hM', stackMat_mulVec, mulVec_mulVec]
  have hN'v : ∀ w, N' *ᵥ w =
      Fin.append ((M * U + N) *ᵥ (E₂ *ᵥ w)) (U *ᵥ (E₂ *ᵥ w)) := by
    intro w; simp only [hN', stackMat_mulVec, mulVec_mulVec]
  have htilt : ∀ e, eucNorm (Fin.append ((M * U + N) *ᵥ e) (U *ᵥ e)) ≤
      (2 * s * (1 + ν) * (1 + τ) + ν) * eucNorm e := by
    intro e
    have h1 := ConeFrame.eucNorm_append_le ((M * U + N) *ᵥ e) (U *ᵥ e)
    have h2 : (M * U + N) *ᵥ e = M *ᵥ (U *ᵥ e) + N *ᵥ e := by
      rw [add_mulVec, mulVec_mulVec]
    have h3 := eucNorm_add_le (M *ᵥ (U *ᵥ e)) (N *ᵥ e)
    have h4 := hM (U *ᵥ e)
    have h5 := mul_le_mul_of_nonneg_left (hUb' e) hτ
    have h6 := hN e
    have h7 := hUb' e
    rw [h2] at h1 ⊢
    linarith
  refine ⟨μ, μ • tvec rotBlocks a' + (1 - μ) • tvec rotBlocks (A *ᵥ x''), M', N', h0, hμ, hμ1,
    fun u => ?_, fun w => ?_, ?_⟩
  · rw [hM'v, hE₁v]
    have := htilt (Fin.append u (0 : Fin q' → ℝ)); rwa [eucNorm_append_zero] at this
  · rw [hN'v, hE₂v]
    have := htilt (Fin.append (0 : Fin k' → ℝ) w); rwa [DesignFrame.eucNorm_zero_append] at this
  intro r' u' w' hu' hw'
  have hwW := hw' u' hu'
  set w := Fin.append (μ⁻¹ • u') (μ⁻¹ • w') with hw
  have hy := hS w hwW
  refine ⟨tvec rotBlocks (μ • (Aᵀ *ᵥ (a' + Fin.append (U *ᵥ w) (Mf *ᵥ (U *ᵥ w) + Nf *ᵥ w))) +
    (1 - μ) • x''), ⟨_, hy, rfl⟩, ?_⟩
  show frameT rotBlocks A *ᵥ tvec rotBlocks _ = _
  rw [frameT_tvec]
  have hAy : A *ᵥ (μ • (Aᵀ *ᵥ (a' + Fin.append (U *ᵥ w) (Mf *ᵥ (U *ᵥ w) + Nf *ᵥ w))) +
      (1 - μ) • x'') = μ • (a' + Fin.append (U *ᵥ w) (Fin.append w (M *ᵥ (U *ᵥ w) + N *ᵥ w))) +
      (1 - μ) • (A *ᵥ x'') := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, hA.mulVec_transpose_mulVec, hMNf]
  have hrot : tvec rotBlocks (Fin.append (U *ᵥ w) (Fin.append w (M *ᵥ (U *ᵥ w) + N *ᵥ w))) =
      Fin.append (μ⁻¹ • u') (Fin.append (μ⁻¹ • w') (Fin.append (M *ᵥ (U *ᵥ w) + N *ᵥ w)
        (U *ᵥ w))) :=
    tvec_rot _ _ _ _
  have hsum : E₁ *ᵥ u' + E₂ *ᵥ w' = μ • w := by
    rw [hE₁v, hE₂v, append_add_append, add_zero, zero_add, hw, smul_append, smul_smul, smul_smul,
      mul_inv_cancel₀ hμ.ne', one_smul, one_smul]
  have hX : M' *ᵥ u' + N' *ᵥ w' = μ • Fin.append (M *ᵥ (U *ᵥ w) + N *ᵥ w) (U *ᵥ w) := by
    have e1 : (M * U + N) *ᵥ (μ • w) = μ • (M *ᵥ (U *ᵥ w) + N *ᵥ w) := by
      rw [mulVec_smul, add_mulVec, mulVec_mulVec]
    have e2 : U *ᵥ (μ • w) = μ • (U *ᵥ w) := mulVec_smul _ _ _
    rw [hM'v, hN'v, append_add_append, ← mulVec_add, ← mulVec_add, hsum, e1, e2, smul_append]
  have hpiece : ∀ Z : Fin (p + k) → ℝ, μ • Fin.append (μ⁻¹ • u') (Fin.append (μ⁻¹ • w') Z) =
      Fin.append u' (Fin.append w' (μ • Z)) := by
    intro Z
    rw [smul_append, smul_append, smul_smul, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul,
      one_smul]
  rw [hAy, tvec_add, tvec_smul, tvec_smul, tvec_add, hrot, hX, smul_add, hpiece]
  abel

end Transition

section Chain

/-- The data of one level: designs and parameters satisfying the level conditions. -/
structure LevelData (k n : ℕ) where
  R : ℕ
  h : ℝ
  ε : ℝ
  η : ℝ
  c : ℝ
  κ : ℝ
  κd : ℝ
  Θ : ℝ
  β : ℝ
  s : ℝ
  cT : ℝ
  Λ : ℝ
  D : GaussDesignData (k + n) R h ε
  Q : RationalDesign (k + n) η
  L : FlagLevel k n R h ε η c κ κd Θ β s cT Λ
  hk : 1 ≤ k
  hn : 1 ≤ n

/-- **A chain of levels.** `Chain k q p` lives on `Fin (k + (q + p))`: the current base `k`, the
later bases `q` and the other directions `p`. The next level has base `k'` (the front of `q`)
and other directions `p + k`; the last level has no later bases. -/
inductive Chain : ℕ → ℕ → ℕ → Type
  | last {k p : ℕ} (V : LevelData k (0 + p)) : Chain k 0 p
  | cons {k k' q' p : ℕ} (V : LevelData k ((k' + q') + p)) (t : Chain k' q' (p + k)) :
      Chain k (k' + q') p

namespace Chain

/-- The class of the chain: each level's step class, whose slices (relabelled) lie in the class
of the rest of the chain. -/
def reg : {k q p : ℕ} → Chain k q p → CompactConvex (k + (q + p)) → Prop
  | _, _, _, last V => StepReg V.D V.Q V.c V.κ V.Θ V.β (fun _ => True)
  | _, _, _, cons V t => StepReg V.D V.Q V.c V.κ V.Θ V.β (fun S => t.reg (transportCC rotBlocks S))

/-- The selector of the chain: a design step at every level, the Steiner point on the last
slice. -/
noncomputable def sel : {k q p : ℕ} → Chain k q p →
    CompactConvex (k + (q + p)) → Fin (k + (q + p)) → ℝ
  | _, _, _, last V => stepSel V.D V.Q steinerPoint V.c V.κ V.Θ V.β (fun _ => True)
  | _, _, _, cons V t => stepSel V.D V.Q (fun S => tvec rotBlocks.symm (t.sel (transportCC rotBlocks S)))
      V.c V.κ V.Θ V.β (fun S => t.reg (transportCC rotBlocks S))

/-- The Lipschitz constant of the chain. -/
noncomputable def const : {k q p : ℕ} → Chain k q p → ℝ
  | k, _, p, last V =>
      stepConst k (0 + p) V.η (steinerConst (k + (0 + p))) V.c V.κ V.κd V.Θ V.β V.s
  | k, _, p, @cons _ k' q' _ V t => stepConst k ((k' + q') + p) V.η t.const V.c V.κ V.κd V.Θ V.β V.s

theorem recursive : {k q p : ℕ} → (c : Chain k q p) → Recursive (k + (q + p)) c.sel c.reg c.const
  | _, _, _, last V => Recursive.step V.D V.Q V.c V.κ V.κd V.Θ V.β V.s V.L.gap (Recursive.base _)
  | _, _, _, cons V t =>
      Recursive.step V.D V.Q V.c V.κ V.κd V.Θ V.β V.s V.L.gap (Recursive.transport rotBlocks t.recursive)

/-- **Theorem 12.3 for any number of levels.** The chain selector is translation equivariant,
selects a point of each body of the chain class, and is `const`-Lipschitz there. -/
theorem lipTail {k q p : ℕ} (c : Chain k q p) :
    LipTail (k + (q + p)) c.sel c.reg c.const :=
  c.recursive.lipTail

end Chain

/-- **The geometric level conditions** (Lemma 12.2's three facts and the slice hypotheses): base
widths `≥ 2r|v|`, thin radius `R_F ≤ κr`, outer radius `B ≤ Θcr`, `B ≤ Λ(g-κ)r`, and every slice
through a deep base point of a plane `Aᵀ graph(T)`, `|T| ≤ s`, lies in `Tail`. -/
def LevelGeo {k n : ℕ} (V : LevelData k n) (K : CompactConvex (k + n))
    (Tail : CompactConvex (k + n) → Prop) : Prop :=
  ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
    (x₀ : Fin (k + n) → ℝ) (r RF B : ℝ), 0 < r ∧
    (∀ v, 2 * r * eucNorm v ≤ ewid (rotCC A hA K) v) ∧ ThinF (rotCC A hA K) aF RF ∧ 0 ≤ RF ∧
    RF ≤ V.κ * r ∧ (∀ p ∈ K.carrier, eucNorm (p - x₀) ≤ B) ∧ B ≤ V.Θ * V.c * r ∧
    B ≤ V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r ∧
    ∀ (T : Matrix (Fin k) (Fin n) ℝ) (b : Fin (k + n) → ℝ)
      (hne : (sliceSet (Aᵀ * graphProj T * A) b K).Nonempty),
      (∀ f, eucNorm (T *ᵥ f) ≤ V.s * eucNorm f) →
      (1 - Aᵀ * graphProj T * A) *ᵥ b = b →
      (∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ V.β * r →
        y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) K).carrier) →
      (∀ a ∈ K.carrier, eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ a) ≤ 2 * B) →
      Tail (sliceCCP (Aᵀ * graphProj T * A) b K hne)

namespace Chain

/-- The geometric class of a chain: the level conditions at every level, for every admissible
slice. -/
def Inv : {k q p : ℕ} → Chain k q p → CompactConvex (k + (q + p)) → Prop
  | _, _, _, last V => fun K => LevelGeo V K (fun _ => True)
  | _, _, _, cons V t => fun K => LevelGeo V K (fun S => t.Inv (transportCC rotBlocks S))

/-- The geometric class lies in the chain class. -/
theorem reg_of_inv : {k q p : ℕ} → (c : Chain k q p) → ∀ K, c.Inv K → c.reg K
  | _, _, _, last V => fun K hK => by
      obtain ⟨A, hA, aF, x₀, r, RF, B, hr, hbase, hthin, hRF0, hRF, hB, hBΘ, hBΛ, -⟩ := hK
      exact level_stepReg V.D V.Q V.L hA V.hk V.hn hr hbase hthin hRF0 hRF hB hBΘ hBΛ
        (fun _ _ _ _ _ _ _ => trivial)
  | _, _, _, cons V t => fun K hK => by
      obtain ⟨A, hA, aF, x₀, r, RF, B, hr, hbase, hthin, hRF0, hRF, hB, hBΘ, hBΛ, hS⟩ := hK
      exact level_stepReg V.D V.Q V.L hA V.hk V.hn hr hbase hthin hRF0 hRF hB hBΘ hBΛ
        (fun T b hne hT hb hd hDv => t.reg_of_inv _ (hS T b hne hT hb hd hDv))

/-- **Theorem 12.3 for any number of levels, geometric form.** On the bodies satisfying the level
conditions at every level, the chain selector selects a point of the body and is
`const`-Lipschitz; it is translation equivariant everywhere. -/
theorem selector_theorem {k q p : ℕ} (c : Chain k q p) :
    (∀ (K : CompactConvex (k + (q + p))) (a : Fin (k + (q + p)) → ℝ),
      c.sel (translateCC K a) = c.sel K + a) ∧
    (∀ K, c.Inv K → c.sel K ∈ K.carrier) ∧
    ∀ (K L : CompactConvex (k + (q + p))) (δ : ℝ), c.Inv K → c.Inv L → 0 ≤ δ →
      EucHausdorffLe K L δ → eucNorm (c.sel K - c.sel L) ≤ c.const * δ :=
  ⟨c.lipTail.trans, fun K hK => c.lipTail.mem K (c.reg_of_inv K hK),
    fun K L δ hK hL hδ hH => c.lipTail.lip K L δ (c.reg_of_inv K hK) (c.reg_of_inv L hL) hδ hH⟩

end Chain

end Chain

section Geometry

variable {k k' q' p : ℕ}

lemma eP_fP_tvec_rot (z : Fin (k + ((k' + q') + p)) → ℝ) :
    eP (k := q') (n := p + k) (fP (k := k') (n := q' + (p + k)) (tvec rotBlocks z)) =
      fP (k := k') (n := q') (eP (k := k' + q') (n := p) (fP (k := k) z)) := by
  have hz : z = Fin.append (eP z) (Fin.append (Fin.append (eP (eP (fP z))) (fP (eP (fP z))))
      (fP (fP z))) := by
    rw [append_eP_fP (eP (fP z)), append_eP_fP (fP z), append_eP_fP z]
  conv_lhs => rw [hz]
  rw [tvec_rot, fP_append, eP_append]

lemma fP_fP_tvec_rot (z : Fin (k + ((k' + q') + p)) → ℝ) :
    fP (k := q') (n := p + k) (fP (k := k') (n := q' + (p + k)) (tvec rotBlocks z)) =
      Fin.append (fP (k := k' + q') (n := p) (fP (k := k) z)) (eP (k := k) z) := by
  have hz : z = Fin.append (eP z) (Fin.append (Fin.append (eP (eP (fP z))) (fP (eP (fP z))))
      (fP (fP z))) := by
    rw [append_eP_fP (eP (fP z)), append_eP_fP (fP z), append_eP_fP z]
  conv_lhs => rw [hz]
  rw [tvec_rot, fP_append, fP_append]

namespace Chain

/-- The product of balls over the later bases, radii `ρ 0, ρ 1, …` in chain order. -/
def box : {k q p : ℕ} → Chain k q p → (ℕ → ℝ) → Set (Fin q → ℝ)
  | _, _, _, last _ => fun _ => univ
  | _, _, _, cons _ t => fun ρ =>
      {w | eucNorm (eP w) ≤ ρ 0 ∧ fP w ∈ t.box (fun i => ρ (i + 1))}

/-- The sum of the radii. -/
def rsum : {k q p : ℕ} → Chain k q p → (ℕ → ℝ) → ℝ
  | _, _, _, last _ => fun _ => 0
  | _, _, _, cons _ t => fun ρ => ρ 0 + t.rsum (fun i => ρ (i + 1))

theorem norm_le_rsum : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ) (w : Fin q → ℝ),
    w ∈ c.box ρ → eucNorm w ≤ c.rsum ρ
  | _, _, _, last _ => fun ρ w _ => by
      have : w = 0 := funext fun i => i.elim0
      rw [this, eucNorm_zero]; rfl
  | _, _, _, cons _ t => fun ρ w hw => by
      obtain ⟨h1, h2⟩ := hw
      have h3 := t.norm_le_rsum _ _ h2
      have h4 := ConeFrame.eucNorm_append_le (eP w) (fP w)
      rw [append_eP_fP] at h4
      simp only [rsum]
      linarith

theorem zero_mem_box : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ), (∀ i, 0 ≤ ρ i) →
    (0 : Fin q → ℝ) ∈ c.box ρ
  | _, _, _, last _ => fun _ _ => mem_univ _
  | _, _, _, @cons _ k' q' _ _ t => fun ρ hρ => by
      refine ⟨?_, ?_⟩
      · show eucNorm (eP (k := k') (n := q') (0 : Fin (k' + q') → ℝ)) ≤ ρ 0
        have : eP (k := k') (n := q') (0 : Fin (k' + q') → ℝ) = 0 := rfl
        rw [this, eucNorm_zero]; exact hρ 0
      · exact t.zero_mem_box _ (fun i => hρ (i + 1))

theorem box_scale : {k q p : ℕ} → (c : Chain k q p) → ∀ (ρ : ℕ → ℝ) (t₀ μ : ℝ), 0 < μ →
    t₀ ≤ μ → (∀ i, 0 ≤ ρ i) → ∀ w ∈ c.box (fun i => t₀ * ρ i), μ⁻¹ • w ∈ c.box ρ
  | _, _, _, last _ => fun _ _ _ _ _ _ _ _ => mem_univ _
  | _, _, _, cons _ t => fun ρ t₀ μ hμ ht hρ w hw => by
      obtain ⟨h1, h2⟩ := hw
      refine ⟨?_, ?_⟩
      · show eucNorm (eP (μ⁻¹ • w)) ≤ ρ 0
        have e : eP (μ⁻¹ • w) = μ⁻¹ • eP w := rfl
        rw [e, eucNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
        have h3 : t₀ * ρ 0 ≤ μ * ρ 0 := mul_le_mul_of_nonneg_right ht (hρ 0)
        calc μ⁻¹ * eucNorm (eP w) ≤ μ⁻¹ * (μ * ρ 0) :=
              mul_le_mul_of_nonneg_left (h1.trans h3) (inv_pos.mpr hμ).le
          _ = ρ 0 := by field_simp
      · exact t.box_scale (fun i => ρ (i + 1)) t₀ μ hμ ht (fun i => hρ (i + 1)) _ h2

lemma eP_tvec_rot (z : Fin (k + ((k' + q') + p)) → ℝ) :
    eP (k := k') (n := q' + (p + k)) (tvec rotBlocks z) =
      eP (k := k') (n := q') (eP (k := k' + q') (n := p) (fP (k := k) z)) := by
  have hz : z = Fin.append (eP z) (Fin.append (Fin.append (eP (eP (fP z))) (fP (eP (fP z))))
      (fP (fP z))) := by
    rw [append_eP_fP (eP (fP z)), append_eP_fP (fP z), append_eP_fP z]
  conv_lhs => rw [hz]
  rw [tvec_rot, eP_append]

/-- The thin radius `(a + R_r + σR_e)/(1-σ)` from the spreads. -/
noncomputable def thinR (a Rr σ Re : ℝ) : ℝ := (a + Rr + σ * Re) / (1 - σ)

/-- **The flag state at a level.** In the frame `A` the body contains a tilted disc over the box
`ρ` with tilts `τ, ν`. Any two of its points differ in the later-base coordinates by a vector of
the box `R`, in the base coordinates by at most `R_e`, and in the other coordinates by at most
`R_r + σ|z - z'|` (the final thin block, plus earlier bases that are tilted functions of the
rest). -/
def State {k q p : ℕ} (c : Chain k q p) (S : CompactConvex (k + (q + p))) (r : ℝ)
    (ρ R : ℕ → ℝ) (Re Rr σ τ ν : ℝ) : Prop :=
  ∃ (A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ) (hA : IsOrthMat A)
    (a' : Fin (k + (q + p)) → ℝ) (M : Matrix (Fin p) (Fin k) ℝ) (N : Matrix (Fin p) (Fin q) ℝ),
    TDisc A hA S a' M N r (c.box ρ) ∧ (∀ u, eucNorm (M *ᵥ u) ≤ τ * eucNorm u) ∧
    (∀ w, eucNorm (N *ᵥ w) ≤ ν * eucNorm w) ∧
    (∀ z ∈ (rotCC A hA S).carrier, ∀ z' ∈ (rotCC A hA S).carrier,
      eP (k := q) (n := p) (fP (k := k) (z - z')) ∈ c.box R ∧
      eucNorm (eP (k := k) (n := q + p) (z - z')) ≤ Re ∧
      eucNorm (fP (k := q) (n := p) (fP (k := k) (z - z'))) ≤ Rr + σ * eucNorm (z - z'))

/-- **The numerical flag conditions**, level by level: the level conditions with thin radius
`R_F = thinR (Σ R) R_r σ R_e` and outer radius `B = R_e + R_F`, the tilt conditions, and the
conditions of the next level for the scaled disc (factor `μ₀ = βr/(2B+βr)`), base spread `R 0`,
tilt sum `σ + s` and tilts `2s(1+ν)(1+τ)+ν`. -/
def Num : {k q p : ℕ} → Chain k q p → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | k, _, _, last V => fun r _ R Re Rr σ _ _ =>
      0 < r ∧ 0 ≤ Re ∧ 0 ≤ Rr ∧ 0 ≤ σ ∧ σ < 1 ∧
      thinR ((last V).rsum R) Rr σ Re ≤ V.κ * r ∧
      Re + thinR ((last V).rsum R) Rr σ Re ≤ V.Θ * V.c * r ∧
      Re + thinR ((last V).rsum R) Rr σ Re ≤
        V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r
  | k, _, _, cons V t => fun r ρ R Re Rr σ τ ν =>
      0 < r ∧ (∀ i, 0 ≤ ρ i) ∧ 0 ≤ Re ∧ 0 ≤ Rr ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 ≤ (cons V t).rsum R ∧
      0 ≤ τ ∧ 0 ≤ ν ∧ thinR ((cons V t).rsum R) Rr σ Re ≤ V.κ * r ∧
      Re + thinR ((cons V t).rsum R) Rr σ Re ≤ V.Θ * V.c * r ∧
      Re + thinR ((cons V t).rsum R) Rr σ Re ≤
        V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r ∧ V.s * τ ≤ 1 / 2 ∧
      2 * V.s * ((1 + ν) * (cons V t).rsum ρ) ≤ r ∧
      t.Num (V.β * r / (2 * (Re + thinR ((cons V t).rsum R) Rr σ Re) + V.β * r) * ρ 0)
        (fun i => V.β * r / (2 * (Re + thinR ((cons V t).rsum R) Rr σ Re) + V.β * r) * ρ (i + 1))
        (fun i => R (i + 1)) (R 0) Rr (σ + V.s)
        (2 * V.s * (1 + ν) * (1 + τ) + ν) (2 * V.s * (1 + ν) * (1 + τ) + ν)

lemma thinR_nonneg {a Rr σ Re : ℝ} (ha : 0 ≤ a) (hRr : 0 ≤ Rr) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (hRe : 0 ≤ Re) : 0 ≤ thinR a Rr σ Re := by
  unfold thinR; apply div_nonneg (by positivity) (by linarith)

lemma thin_of_spread {k q p : ℕ} (c : Chain k q p) {A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ}
    {hA : IsOrthMat A} {S : CompactConvex (k + (q + p))} {R : ℕ → ℝ} {Re Rr σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hsp : ∀ z ∈ (rotCC A hA S).carrier, ∀ z' ∈ (rotCC A hA S).carrier,
      eP (k := q) (n := p) (fP (k := k) (z - z')) ∈ c.box R ∧
      eucNorm (eP (k := k) (n := q + p) (z - z')) ≤ Re ∧
      eucNorm (fP (k := q) (n := p) (fP (k := k) (z - z'))) ≤ Rr + σ * eucNorm (z - z'))
    {z₀ : Fin (k + (q + p)) → ℝ} (hz₀ : z₀ ∈ (rotCC A hA S).carrier) :
    ThinF (rotCC A hA S) (fP z₀) (thinR (c.rsum R) Rr σ Re) := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hsp z hz z₀ hz₀
  have h4 := c.norm_le_rsum R _ h1
  have h5 : eucNorm (fP (z - z₀)) ≤ eucNorm (eP (fP (z - z₀))) + eucNorm (fP (fP (z - z₀))) := by
    have := ConeFrame.eucNorm_append_le (eP (fP (z - z₀))) (fP (fP (z - z₀)))
    rwa [append_eP_fP] at this
  have h6 : eucNorm (z - z₀) ≤ eucNorm (eP (z - z₀)) + eucNorm (fP (z - z₀)) := by
    have := ConeFrame.eucNorm_append_le (eP (z - z₀)) (fP (z - z₀))
    rwa [append_eP_fP] at this
  have h7 : σ * eucNorm (z - z₀) ≤ σ * (Re + eucNorm (fP (z - z₀))) :=
    mul_le_mul_of_nonneg_left (by linarith) hσ0
  show eucNorm (fP z - fP z₀) ≤ _
  rw [← fP_sub]
  unfold thinR
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma outer_of_spread {k q p : ℕ} {A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ}
    {hA : IsOrthMat A} {S : CompactConvex (k + (q + p))} {Re RF : ℝ} {x : Fin (k + (q + p)) → ℝ}
    (hthin : ThinF (rotCC A hA S) (fP (A *ᵥ x)) RF)
    (hRe : ∀ z ∈ (rotCC A hA S).carrier, ∀ z' ∈ (rotCC A hA S).carrier,
      eucNorm (eP (k := k) (n := q + p) (z - z')) ≤ Re) (hx : x ∈ S.carrier) :
    ∀ y ∈ S.carrier, eucNorm (y - x) ≤ Re + RF := by
  intro y hy
  rw [← hA.eucNorm_mulVec, mulVec_sub]
  have h1 := hRe _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
  change eucNorm (eP (A *ᵥ y - A *ᵥ x)) ≤ Re at h1
  have h2 : eucNorm (fP (A *ᵥ y) - fP (A *ᵥ x)) ≤ RF := hthin _ ⟨y, hy, rfl⟩
  have h3 := ConeFrame.eucNorm_append_le (eP (A *ᵥ y - A *ᵥ x)) (fP (A *ᵥ y - A *ᵥ x))
  rw [append_eP_fP] at h3
  rw [fP_sub] at h3
  linarith

/-- The level conditions from a flag state. -/
lemma levelGeo_of {k q p : ℕ} (c : Chain k q p) (V : LevelData k (q + p))
    {S : CompactConvex (k + (q + p))} {A : Matrix (Fin (k + (q + p))) (Fin (k + (q + p))) ℝ}
    {hA : IsOrthMat A} {a' : Fin (k + (q + p)) → ℝ} {M : Matrix (Fin p) (Fin k) ℝ}
    {N : Matrix (Fin p) (Fin q) ℝ} {x₀ z₀ : Fin (k + (q + p)) → ℝ}
    {r : ℝ} {ρ : ℕ → ℝ} {RF B : ℝ}
    (hD : TDisc A hA S a' M N r (c.box ρ)) (h0 : (0 : Fin q → ℝ) ∈ c.box ρ)
    (hthin : ThinF (rotCC A hA S) (fP z₀) RF)
    (hB : ∀ x ∈ S.carrier, eucNorm (x - x₀) ≤ B) (hr : 0 < r) (hRF0 : 0 ≤ RF)
    (hRF : RF ≤ V.κ * r) (hBΘ : B ≤ V.Θ * V.c * r)
    (hBΛ : B ≤ V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r)
    {Tail : CompactConvex (k + (q + p)) → Prop}
    (hTail : ∀ (T : Matrix (Fin k) (Fin (q + p)) ℝ) (b : Fin (k + (q + p)) → ℝ)
      (hne : (sliceSet (Aᵀ * graphProj T * A) b S).Nonempty),
      (∀ f, eucNorm (T *ᵥ f) ≤ V.s * eucNorm f) →
      (1 - Aᵀ * graphProj T * A) *ᵥ b = b →
      (∀ y, InPlane (1 - Aᵀ * graphProj T * A) b y → eucNorm (y - b) ≤ V.β * r →
        y ∈ (matImageCC (1 - Aᵀ * graphProj T * A) S).carrier) →
      (∀ a ∈ S.carrier, eucNorm (b - (1 - Aᵀ * graphProj T * A) *ᵥ a) ≤ 2 * B) →
      Tail (sliceCCP (Aᵀ * graphProj T * A) b S hne)) :
    LevelGeo V S Tail :=
  ⟨A, hA, fP z₀, x₀, r, RF, B, hr, tdisc_base_width hA hD hr.le h0,
    hthin, hRF0, hRF, hB, hBΘ, hBΛ, hTail⟩

set_option maxHeartbeats 1000000 in
/-- **Lemma 12.2 for any number of blocks.** A body in the flag state satisfying the numerical
flag conditions satisfies the level conditions at every level of the chain. -/
theorem inv_of_state : {k q p : ℕ} → (c : Chain k q p) → ∀ (S : CompactConvex (k + (q + p)))
    (r : ℝ) (ρ R : ℕ → ℝ) (Re Rr σ τ ν : ℝ), c.State S r ρ R Re Rr σ τ ν →
    c.Num r ρ R Re Rr σ τ ν → c.Inv S
  | _, _, _, last V => fun S r ρ R Re Rr σ τ ν hS hN => by
      obtain ⟨A, hA, a', M, N, hD, -, -, hsp⟩ := hS
      obtain ⟨hr, hRe, hRr, hσ, hσ1, hRF, hBΘ, hBΛ⟩ := hN
      obtain ⟨x, hx⟩ := S.nonempty
      have hz₀ : A *ᵥ x ∈ (rotCC A hA S).carrier := ⟨x, hx, rfl⟩
      have hthin := (last V).thin_of_spread hσ hσ1 hsp hz₀
      have hB := outer_of_spread hthin (fun z hz z' hz' => (hsp z hz z' hz').2.1) hx
      exact levelGeo_of (last V) V hD (mem_univ _) hthin hB hr
        (thinR_nonneg (le_refl 0) hRr hσ hσ1 hRe) hRF hBΘ hBΛ
        (Tail := fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  | _, _, _, @cons k k' q' p V t => fun S r ρ R Re Rr σ τ ν hS hN => by
      obtain ⟨A, hA, a', M, N, hD, hM, hNt, hsp⟩ := hS
      obtain ⟨hr, hρ, hRe, hRr, hσ, hσ1, hR0, hτ, hν, hRF, hBΘ, hBΛ, hsτ, hW, hNext⟩ := hN
      have h0 := (cons V t).zero_mem_box ρ hρ
      obtain ⟨x, hx⟩ := S.nonempty
      have hz₀ : A *ᵥ x ∈ (rotCC A hA S).carrier := ⟨x, hx, rfl⟩
      have hthin := (cons V t).thin_of_spread hσ hσ1 hsp hz₀
      have hs : 0 ≤ V.s := s_nonneg V.L.gap
      set RF := thinR ((cons V t).rsum R) Rr σ Re with hRFdef
      have hRF0 : 0 ≤ RF := thinR_nonneg hR0 hRr hσ hσ1 hRe
      have hB := outer_of_spread hthin (fun z hz z' hz' => (hsp z hz z' hz').2.1) hx
      show LevelGeo V S (fun S' => t.Inv (transportCC rotBlocks S'))
      refine levelGeo_of (cons V t) V hD h0 hthin hB hr hRF0 hRF hBΘ hBΛ
        (Tail := fun S' => t.Inv (transportCC rotBlocks S')) ?_
      intro T b hne hT hb hd hDv
      -- the disc centre is a point of the body
      have haK : Aᵀ *ᵥ a' ∈ S.carrier := by
        have h00 : eucNorm (0 : Fin k → ℝ) ≤ r := by rw [eucNorm_zero]; exact hr.le
        obtain ⟨x, hxK, hx⟩ := hD 0 0 h00 h0
        have hx' : A *ᵥ x = a' := by
          have e : A *ᵥ x = a' + Fin.append (0 : Fin k → ℝ) (Fin.append (0 : Fin (k' + q') → ℝ)
              (M *ᵥ 0 + N *ᵥ 0)) := hx
          rw [e, mulVec_zero, mulVec_zero, add_zero, FlagSlices.append_zero_zero,
            FlagSlices.append_zero_zero, add_zero]
        rw [← hx', hA.transpose_mulVec_mulVec]; exact hxK
      have hWb : ∀ w ∈ (cons V t).box ρ, 2 * V.s * ((1 + ν) * eucNorm w) ≤ r := by
        intro w hw
        have h1 := (cons V t).norm_le_rsum ρ w hw
        have h2 : 2 * V.s * ((1 + ν) * eucNorm w) ≤ 2 * V.s * ((1 + ν) * (cons V t).rsum ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith)) (by linarith)
        linarith
      have hβr : 0 < V.β * r := mul_pos V.L.gap.hβ₀ hr
      obtain ⟨μ, a'', M', N', hμ0, hμ, hμ1, hM', hN', hD'⟩ :=
        tdisc_slice hA hs hT hM hNt hτ hsτ hD hWb hb hβr hd (hDv _ haK) hne
      set μ₀ := V.β * r / (2 * (Re + RF) + V.β * r) with hμ₀
      refine t.inv_of_state _ (μ₀ * ρ 0) (fun i => μ₀ * ρ (i + 1)) (fun i => R (i + 1))
        (R 0) Rr (σ + V.s) (2 * V.s * (1 + ν) * (1 + τ) + ν)
        (2 * V.s * (1 + ν) * (1 + τ) + ν) ?_ hNext
      refine ⟨frameT rotBlocks A, isOrthMat_frameT rotBlocks hA, a'', M', N', ?_, hM', hN', ?_⟩
      · -- the tilted disc
        intro u' w' hu' hw'
        refine hD' (μ₀ * ρ 0) u' w' hu' ?_
        intro u'' hu''
        refine ⟨?_, ?_⟩
        · show eucNorm (eP (Fin.append (μ⁻¹ • u'') (μ⁻¹ • w'))) ≤ ρ 0
          rw [eP_append, eucNorm_smul, abs_of_pos (inv_pos.mpr hμ)]
          have h3 : μ₀ * ρ 0 ≤ μ * ρ 0 := mul_le_mul_of_nonneg_right hμ0 (hρ 0)
          calc μ⁻¹ * eucNorm u'' ≤ μ⁻¹ * (μ * ρ 0) :=
                mul_le_mul_of_nonneg_left (hu''.trans h3) (inv_pos.mpr hμ).le
            _ = ρ 0 := by field_simp
        · show fP (Fin.append (μ⁻¹ • u'') (μ⁻¹ • w')) ∈ t.box (fun i => ρ (i + 1))
          rw [fP_append]
          exact t.box_scale (fun i => ρ (i + 1)) μ₀ μ hμ hμ0 (fun i => hρ (i + 1)) w' hw'
      · -- the spreads
        rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩
        change eP (fP (frameT rotBlocks A *ᵥ tvec rotBlocks x₁ -
            frameT rotBlocks A *ᵥ tvec rotBlocks x₂)) ∈ _ ∧
          eucNorm (eP (frameT rotBlocks A *ᵥ tvec rotBlocks x₁ -
            frameT rotBlocks A *ᵥ tvec rotBlocks x₂)) ≤ _ ∧
          eucNorm (fP (fP (frameT rotBlocks A *ᵥ tvec rotBlocks x₁ -
            frameT rotBlocks A *ᵥ tvec rotBlocks x₂))) ≤ Rr + (σ + V.s) *
            eucNorm (frameT rotBlocks A *ᵥ tvec rotBlocks x₁ -
              frameT rotBlocks A *ᵥ tvec rotBlocks x₂)
        rw [frameT_tvec, frameT_tvec, ← tvec_sub, eP_fP_tvec_rot, eP_tvec_rot, fP_fP_tvec_rot,
          eucNorm_tvec]
        obtain ⟨h1, h2, h3⟩ := hsp (A *ᵥ x₁) ⟨x₁, hx₁.1, rfl⟩ (A *ᵥ x₂) ⟨x₂, hx₂.1, rfl⟩
        refine ⟨h1.2, h1.1, ?_⟩
        refine le_trans (ConeFrame.eucNorm_append_le _ _) ?_
        have hg := slice_diff_graph hA hx₁ hx₂
        have hE : eP (A *ᵥ x₁ - A *ᵥ x₂) = T *ᵥ fP (A *ᵥ (x₁ - x₂)) := by
          rw [← mulVec_sub, hg, eP_graphVec, ← hg]
        rw [hE, mulVec_sub]
        have h7 := hT (fP (A *ᵥ (x₁ - x₂)))
        have h8 := ConeFrame.FrameHyp.eucNorm_fP_le (A *ᵥ (x₁ - x₂))
        rw [mulVec_sub] at h7 h8
        have h9 := mul_le_mul_of_nonneg_left h8 hs
        linarith

/-- **Theorem 12.3 for flags with any number of blocks.** On the bodies in a flag state with the
numerical flag conditions, the chain selector selects a point of the body and is
`const`-Lipschitz (and it is translation equivariant everywhere). -/
theorem flag_theorem {k q p : ℕ} (c : Chain k q p) :
    (∀ (K : CompactConvex (k + (q + p))) (a : Fin (k + (q + p)) → ℝ),
      c.sel (translateCC K a) = c.sel K + a) ∧
    (∀ K r ρ R Re Rr σ τ ν, c.State K r ρ R Re Rr σ τ ν → c.Num r ρ R Re Rr σ τ ν →
      c.sel K ∈ K.carrier) ∧
    ∀ (K L : CompactConvex (k + (q + p))) (δ : ℝ) (r ρ R Re Rr σ τ ν r' ρ' R' Re' Rr' σ' τ' ν'),
      c.State K r ρ R Re Rr σ τ ν → c.Num r ρ R Re Rr σ τ ν →
      c.State L r' ρ' R' Re' Rr' σ' τ' ν' → c.Num r' ρ' R' Re' Rr' σ' τ' ν' → 0 ≤ δ →
      EucHausdorffLe K L δ → eucNorm (c.sel K - c.sel L) ≤ c.const * δ := by
  obtain ⟨h1, h2, h3⟩ := c.selector_theorem
  refine ⟨h1, fun K _ _ _ _ _ _ _ _ hS hN => h2 K (c.inv_of_state K _ _ _ _ _ _ _ _ hS hN), ?_⟩
  intro K L δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS hN hS' hN' hδ hH
  exact h3 K L δ (c.inv_of_state K _ _ _ _ _ _ _ _ hS hN)
    (c.inv_of_state L _ _ _ _ _ _ _ _ hS' hN') hδ hH

end Chain

end Geometry

end FlagChain
end DefinableSelector
