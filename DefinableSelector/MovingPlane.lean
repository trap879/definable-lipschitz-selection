import DefinableSelector.GapSelectorWidth

/-!
# DefinableSelector.MovingPlane

**The cone moment of a body lying in a plane (program note Lemma 12.1(a), Gaussian form).**
Several-level selectors (Theorem 12.3) compute a cone frame for a slice `S` lying in an affine
`d`-plane `H ⊆ ℝ^m`. The note uses an ambient spherical design weighted by `χ(|P_H u|)`; with the
Gaussian measure no weighting is needed, and the ambient cone moment of `S` splits exactly:

* `supp_append_flat`, `cw_append_flat`: if `S ⊆ ℝ^d × {c}` then `w_S(x, y) = w_{π S}(x)`;
* `dot_coneMatrix_flat`: `⟨N(S)(a₁, a₂), (b₁, b₂)⟩ = ⟨N_d(π S) a₁, b₁⟩ + Z_d(π S) ⟨a₂, b₂⟩`:
  the block on the plane is the intrinsic `d`-dimensional cone moment of `S`, the cross blocks
  vanish, and the normal block is `Z · I`;
* `dot_coneMatrix_plane`: the same for a plane `H = Aᵀ(ℝ^d × {c})` with any orthogonal `A`.

So the frame of a slice is the top eigenspace, inside `H`, of the compression `P_H N(S) P_H`, which
is basis-free (it is a compression of the ambient matrix) and equals the intrinsic cone moment of
`S` in any orthonormal coordinates of `H`; one ambient design serves every level.
-/

open Set Finset Matrix MeasureTheory

namespace DefinableSelector
namespace MovingPlane

open EuclideanGeometry GaussianSteiner GaussianTools ConeFrame RotatedFrame GapSelectorWidth

variable {d e : ℕ}

/-- `S` lies in the coordinate plane `ℝ^d × {c}`. -/
def FlatAt (S : CompactConvex (d + e)) (c : Fin e → ℝ) : Prop :=
  ∀ p ∈ S.carrier, fP p = c

lemma dot_append_eP (p : Fin (d + e) → ℝ) (x : Fin d → ℝ) (y : Fin e → ℝ) :
    dot p (Fin.append x y) = dot (eP p) x + dot y (fP p) := by
  rw [dot_comm p, ConeFrame.dot_append, dot_comm x]

/-- `h_S(x, y) = h_{π S}(x) + ⟨y, c⟩` for `S ⊆ ℝ^d × {c}`. -/
lemma supp_append_flat {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt S c)
    (x : Fin d → ℝ) (y : Fin e → ℝ) :
    supp S (Fin.append x y) = supp (eImageCC S) x + dot y c := by
  apply le_antisymm
  · obtain ⟨p, hp, hps⟩ := exists_mem_supp S (Fin.append x y)
    rw [← hps, dot_append_eP, hS p hp]
    have : dot (eP p) x ≤ supp (eImageCC S) x := dot_le_supp (eImageCC S) x ⟨p, hp, rfl⟩
    linarith
  · obtain ⟨q, ⟨p, hp, rfl⟩, hqs⟩ := exists_mem_supp (eImageCC S) x
    have := dot_le_supp S (Fin.append x y) hp
    rw [dot_append_eP, hS p hp] at this
    linarith

/-- `w_S(x, y) = w_{π S}(x)` for `S ⊆ ℝ^d × {c}`. -/
lemma cw_append_flat {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt S c)
    (x : Fin d → ℝ) (y : Fin e → ℝ) :
    cw S (Fin.append x y) = cw (eImageCC S) x := by
  unfold cw
  rw [← append_neg, supp_append_flat hS, supp_append_flat hS, dot_neg_left]
  ring

/-- Mass `Z_d(π S) = ∫ ψ_s(w_{π S}(x)/t) dγ_d(x)` of the intrinsic cone weight. -/
noncomputable def flatMass (s : ℕ) (S : CompactConvex (d + e)) (t : ℝ) : ℝ :=
  ∫ x, coneWeight s (cw (eImageCC S) x / t) ∂stdGauss d

lemma integrable_dot_stdGauss {m : ℕ} (f : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ => dot y f) (stdGauss m) := by
  unfold dot
  exact integrable_finset_sum _ fun i _ => (integrable_coord_stdGauss i).mul_const _

lemma integrable_dot_mul_dot_stdGauss {m : ℕ} (f f' : Fin m → ℝ) :
    Integrable (fun y : Fin m → ℝ => dot y f * dot y f') (stdGauss m) := by
  have h := integrable_bdd_mul_dot_dot (φ := fun _ : Fin m → ℝ => (1 : ℝ)) continuous_const
    (fun _ => by simp) f f'
  simpa only [one_mul] using h

/-- **The cone moment of a flat body.** For `S ⊆ ℝ^d × {c}`,
`⟨N(S)(a₁, a₂), (b₁, b₂)⟩ = ⟨N_d(π S) a₁, b₁⟩ + Z_d(π S) ⟨a₂, b₂⟩`. -/
theorem dot_coneMatrix_flat (s : ℕ) {S : CompactConvex (d + e)} {c : Fin e → ℝ}
    (hS : FlatAt S c) (t : ℝ) (a₁ b₁ : Fin d → ℝ) (a₂ b₂ : Fin e → ℝ) :
    dot (coneMatrix s S t *ᵥ Fin.append a₁ a₂) (Fin.append b₁ b₂) =
      dot (coneMatrix s (eImageCC S) t *ᵥ a₁) b₁ + flatMass s S t * dot a₂ b₂ := by
  set w : (Fin d → ℝ) → ℝ := fun x => coneWeight s (cw (eImageCC S) x / t) with hw
  have hwc : Continuous w := continuous_coneWeight_cw s (eImageCC S) t
  have hwb : ∀ x, |w x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (coneWeight_nonneg _ _)]; exact coneWeight_le_one _ _
  have hwbn : ∃ C, ∀ x, ‖w x‖ ≤ C := ⟨1, fun x => by rw [Real.norm_eq_abs]; exact hwb x⟩
  have hwi : Integrable w (stdGauss d) := by
    refine (integrable_const (1 : ℝ)).mono' hwc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]; exact hwb x
  rw [dot_coneMatrix_mulVec, dot_coneMatrix_mulVec]
  have hF := integrable_bdd_mul_dot_dot (continuous_coneWeight_cw s S t)
    (fun z => by rw [abs_of_nonneg (coneWeight_nonneg _ _)]; exact coneWeight_le_one _ _)
    (Fin.append a₁ a₂) (Fin.append b₁ b₂)
  rw [← mp_integral_comp (measurePreserving_append d e) hF.aestronglyMeasurable]
  have hpt : (fun p : (Fin d → ℝ) × (Fin e → ℝ) =>
      coneWeight s (cw S (Fin.append p.1 p.2) / t) *
        (dot (Fin.append p.1 p.2) (Fin.append a₁ a₂) *
          dot (Fin.append p.1 p.2) (Fin.append b₁ b₂))) =
      fun p => (w p.1 * (dot p.1 a₁ * dot p.1 b₁)) * 1 +
        ((w p.1 * dot p.1 a₁) * dot p.2 b₂ +
          ((w p.1 * dot p.1 b₁) * dot p.2 a₂ + w p.1 * (dot p.2 a₂ * dot p.2 b₂))) := by
    funext p
    rw [cw_append_flat hS, GaussianTools.dot_append, GaussianTools.dot_append]
    simp only [hw]
    ring
  rw [hpt]
  have i1 : Integrable (fun x => w x * (dot x a₁ * dot x b₁)) (stdGauss d) :=
    integrable_bdd_mul_dot_dot hwc hwb a₁ b₁
  have i2 : Integrable (fun x => w x * dot x a₁) (stdGauss d) :=
    (integrable_dot_stdGauss a₁).bdd_mul hwc.aestronglyMeasurable hwbn
  have i3 : Integrable (fun x => w x * dot x b₁) (stdGauss d) :=
    (integrable_dot_stdGauss b₁).bdd_mul hwc.aestronglyMeasurable hwbn
  have j1 : Integrable (fun _ : Fin e → ℝ => (1 : ℝ)) (stdGauss e) := integrable_const _
  have P1 := i1.prod_mul j1
  have P2 := i2.prod_mul (integrable_dot_stdGauss b₂)
  have P3 := i3.prod_mul (integrable_dot_stdGauss a₂)
  have P4 := hwi.prod_mul (integrable_dot_mul_dot_stdGauss a₂ b₂)
  rw [integral_add (g := fun p : (Fin d → ℝ) × (Fin e → ℝ) => w p.1 * dot p.1 a₁ * dot p.2 b₂ +
      (w p.1 * dot p.1 b₁ * dot p.2 a₂ + w p.1 * (dot p.2 a₂ * dot p.2 b₂))) P1 (P2.add (P3.add P4)),
    integral_add (g := fun p : (Fin d → ℝ) × (Fin e → ℝ) => w p.1 * dot p.1 b₁ * dot p.2 a₂ +
      w p.1 * (dot p.2 a₂ * dot p.2 b₂)) P2 (P3.add P4), integral_add P3 P4]
  rw [integral_prod_mul (fun x => w x * (dot x a₁ * dot x b₁)) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun x => w x * dot x a₁) (fun y => dot y b₂),
    integral_prod_mul (fun x => w x * dot x b₁) (fun y => dot y a₂),
    integral_prod_mul w (fun y => dot y a₂ * dot y b₂),
    integral_dot_stdGauss, integral_dot_stdGauss, integral_dot_mul_dot_stdGauss]
  simp only [integral_const, measure_univ, ENNReal.one_toReal, one_smul, mul_one, mul_zero,
    zero_add]
  rfl

/-- **The cone moment on a rotated plane.** If `A S ⊆ ℝ^d × {c}` (`A` orthogonal), then on
`Aᵀ`-coordinates `N(S)` is the intrinsic cone moment of `π(A S)` plus `Z · I` on the normal
block. -/
theorem dot_coneMatrix_plane (s : ℕ) {A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ} (hA : IsOrthMat A)
    {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt (rotCC A hA S) c) (t : ℝ)
    (a₁ b₁ : Fin d → ℝ) (a₂ b₂ : Fin e → ℝ) :
    dot (coneMatrix s S t *ᵥ (Aᵀ *ᵥ Fin.append a₁ a₂)) (Aᵀ *ᵥ Fin.append b₁ b₂) =
      dot (coneMatrix s (eImageCC (rotCC A hA S)) t *ᵥ a₁) b₁ +
        flatMass s (rotCC A hA S) t * dot a₂ b₂ := by
  rw [← dot_coneMatrix_rot hA, dot_coneMatrix_flat s hS]

section Design

open ConeFrameDesign GaussDesign

variable {R : ℕ} {h ε : ℝ}

/-- **One ambient design serves a flat body** (Lemma 12.1(a), design form): the design matrix of
`S ⊆ ℝ^d × {c}` approximates the intrinsic cone moment of `π S` on the plane, and `Z · I` on the
normal block, with the ambient design error. -/
theorem abs_design_flat_sub_le (hR : 1 ≤ R) (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt S c) {B t : ℝ} (hB : 0 ≤ B)
    (ht : 0 < t) (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B) (a₁ b₁ : Fin d → ℝ) (a₂ b₂ : Fin e → ℝ) :
    |dot (designMatrix D s S t *ᵥ Fin.append a₁ a₂) (Fin.append b₁ b₂) -
        (dot (coneMatrix s (eImageCC S) t *ᵥ a₁) b₁ + flatMass s S t * dot a₂ b₂)| ≤
      ((2 * s * B / t * (((d + e : ℕ) : ℝ) * R ^ 2) + 2 * Real.sqrt ((d + e : ℕ) : ℝ) * R) * h +
          ε * (((d + e : ℕ) : ℝ) * R ^ 2) + ((d + e : ℕ) : ℝ) * ((d + e : ℕ) + 2) / R ^ 2) *
        (eucNorm (Fin.append a₁ a₂) * eucNorm (Fin.append b₁ b₂)) := by
  rw [← dot_coneMatrix_flat s hS]
  exact abs_design_sub_le hR D s hB ht hK _ _

/-- **One ambient design serves a body in a rotated plane.** If `A S ⊆ ℝ^d × {c}`, the design
matrix of `S` in `Aᵀ`-coordinates approximates the intrinsic cone moment of `π(A S)` plus `Z · I`. -/
theorem abs_design_plane_sub_le (hR : 1 ≤ R) (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    {A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ} (hA : IsOrthMat A)
    {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt (rotCC A hA S) c) {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 < t) (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B)
    (a₁ b₁ : Fin d → ℝ) (a₂ b₂ : Fin e → ℝ) :
    |dot (designMatrix D s S t *ᵥ (Aᵀ *ᵥ Fin.append a₁ a₂)) (Aᵀ *ᵥ Fin.append b₁ b₂) -
        (dot (coneMatrix s (eImageCC (rotCC A hA S)) t *ᵥ a₁) b₁ +
          flatMass s (rotCC A hA S) t * dot a₂ b₂)| ≤
      ((2 * s * B / t * (((d + e : ℕ) : ℝ) * R ^ 2) + 2 * Real.sqrt ((d + e : ℕ) : ℝ) * R) * h +
          ε * (((d + e : ℕ) : ℝ) * R ^ 2) + ((d + e : ℕ) : ℝ) * ((d + e : ℕ) + 2) / R ^ 2) *
        (eucNorm (Fin.append a₁ a₂) * eucNorm (Fin.append b₁ b₂)) := by
  have hAt : IsOrthMat Aᵀ := ⟨by rw [transpose_transpose]; exact hA.2,
    by rw [transpose_transpose]; exact hA.1⟩
  rw [← dot_coneMatrix_plane s hA hS, ← hAt.eucNorm_mulVec (Fin.append a₁ a₂),
    ← hAt.eucNorm_mulVec (Fin.append b₁ b₂)]
  exact abs_design_sub_le hR D s hB ht hK _ _

end Design

section PlaneFrame

open ConeFrameDesign GaussDesign DesignFrame SpectralGraph ConeFrameAccuracy

variable {R : ℕ} {h ε : ℝ}

/-- The inclusion `ℝ^d → ℝ^(d+e)`, `a ↦ (a, 0)`. -/
def inclMat (d e : ℕ) : Matrix (Fin (d + e)) (Fin d) ℝ :=
  Matrix.of fun r j => (Fin.append (Pi.single j 1 : Fin d → ℝ) (0 : Fin e → ℝ)) r

lemma inclMat_mulVec (a : Fin d → ℝ) : inclMat d e *ᵥ a = Fin.append a 0 := by
  funext r
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · simp [inclMat, Matrix.mulVec, dotProduct, Fin.append_left, Pi.single_apply]
  · simp [inclMat, Matrix.mulVec, dotProduct, Fin.append_right]

/-- **The planar design matrix** `ιᵀ A N_ν(S) Aᵀ ι`: the ambient design matrix of `S` compressed
to the plane `Aᵀ(ℝ^d × 0)`, in the coordinates given by `A`. -/
noncomputable def planeMatrix (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    (A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ) (S : CompactConvex (d + e)) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (inclMat d e)ᵀ * A * designMatrix D s S t * Aᵀ * inclMat d e

lemma dot_planeMatrix (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    (A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ) (S : CompactConvex (d + e)) (t : ℝ)
    (a b : Fin d → ℝ) :
    dot (planeMatrix D s A S t *ᵥ a) b =
      dot (designMatrix D s S t *ᵥ (Aᵀ *ᵥ Fin.append a 0)) (Aᵀ *ᵥ Fin.append b 0) := by
  unfold planeMatrix
  simp only [← Matrix.mulVec_mulVec]
  rw [dot_mulVec_left, transpose_transpose, dot_mulVec_left, inclMat_mulVec, inclMat_mulVec]

lemma planeMatrix_symm (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    (A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ) (S : CompactConvex (d + e)) (t : ℝ) :
    (planeMatrix D s A S t)ᵀ = planeMatrix D s A S t := by
  simp only [planeMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, designMatrix_symm,
    Matrix.mul_assoc]

/-- The planar design matrix is close to the intrinsic cone moment of `π(A S)`. -/
theorem planeMatrix_near (hR : 1 ≤ R) (D : GaussDesignData (d + e) R h ε) (s : ℕ)
    {A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ} (hA : IsOrthMat A)
    {S : CompactConvex (d + e)} {c : Fin e → ℝ} (hS : FlatAt (rotCC A hA S) c) {B t E : ℝ}
    (hB : 0 ≤ B) (ht : 0 < t) (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B)
    (hDE : (2 * s * B / t * (((d + e : ℕ) : ℝ) * R ^ 2) + 2 * Real.sqrt ((d + e : ℕ) : ℝ) * R) * h +
          ε * (((d + e : ℕ) : ℝ) * R ^ 2) + ((d + e : ℕ) : ℝ) * ((d + e : ℕ) + 2) / R ^ 2 ≤ E)
    (a b : Fin d → ℝ) :
    |dot (planeMatrix D s A S t *ᵥ a) b - dot (coneMatrix s (eImageCC (rotCC A hA S)) t *ᵥ a) b| ≤
      E * (eucNorm a * eucNorm b) := by
  have h1 := abs_design_plane_sub_le hR D s hA hS hB ht hK a b 0 0
  rw [dot_zero_right, mul_zero, add_zero, ConeFrame.eucNorm_append_zero,
    ConeFrame.eucNorm_append_zero, ← dot_planeMatrix] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hDE
    (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)))

lemma eImage_rot_bound {A : Matrix (Fin (d + e)) (Fin (d + e)) ℝ} (hA : IsOrthMat A)
    {S : CompactConvex (d + e)} {B : ℝ} (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B) :
    ∀ p ∈ (eImageCC (rotCC A hA S)).carrier, eucNorm p ≤ B := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_rotCC hA S).mp hq
  calc eucNorm (eP (A *ᵥ x)) ≤ eucNorm (A *ᵥ x) := FrameHyp.eucNorm_eP_le _
    _ = eucNorm x := hA.eucNorm_mulVec x
    _ ≤ B := hK x hx

variable {k n : ℕ}

/-- **Lemma 12.1(a): the cone frame of a slice in a plane, from the ambient design.** If
`A S ⊆ ℝ^(k+n) × {c}` and `π(A S)` satisfies the frame hypotheses of Lemma 10.5 in the plane, the
planar design matrix (one ambient design, compressed to the plane) has the frame accuracy of
Lemma 10.5: its top-`n` spectral subspace is `graph T` with `w(T f) ≤ (24 k √(n+2) R_F + t/200)|f|`,
together with the threshold and block bounds. -/
theorem planeFrame_accuracy (hR : 1 ≤ R) (D : GaussDesignData ((k + n) + e) R h ε)
    {A : Matrix (Fin ((k + n) + e)) (Fin ((k + n) + e)) ℝ} (hA : IsOrthMat A)
    {S : CompactConvex ((k + n) + e)} {c : Fin e → ℝ} (hS : FlatAt (rotCC A hA S) c)
    {aF : Fin n → ℝ} {ρ RF t B E : ℝ} (hB : 0 ≤ B) (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B)
    (hE0 : 0 ≤ E)
    (hDE : (2 * k * B / t * ((((k + n) + e : ℕ) : ℝ) * R ^ 2) +
          2 * Real.sqrt ((((k + n) + e : ℕ) : ℝ)) * R) * h +
          ε * ((((k + n) + e : ℕ) : ℝ) * R ^ 2) +
          (((k + n) + e : ℕ) : ℝ) * (((k + n) + e : ℕ) + 2) / R ^ 2 ≤ E)
    (hF : FrameHyp (eImageCC (rotCC A hA S)) aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hE : E * (1 + B / t) ≤ refMass (eImageCC (rotCC A hA S)) t / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid (eImageCC (rotCC A hA S)) (T *ᵥ f) ≤
        (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f) ∧
      blkEF (planeMatrix D k A S t) + blkEE (planeMatrix D k A S t) * T =
        T * (blkFF (planeMatrix D k A S t) + blkFE (planeMatrix D k A S t) * T) ∧
      specSub (planeMatrix D k A S t) (frameThreshold (planeMatrix D k A S t)) = graphSub T ∧
      specProj (planeMatrix D k A S t) (frameThreshold (planeMatrix D k A S t)) = graphProj T ∧
      474 / 1000 * refMass (eImageCC (rotCC A hA S)) t ≤
        frameThreshold (planeMatrix D k A S t) ∧
      frameThreshold (planeMatrix D k A S t) ≤
        5685 / 10000 * refMass (eImageCC (rotCC A hA S)) t ∧
      ∃ α βw γ : ℝ, 95 / 100 * refMass (eImageCC (rotCC A hA S)) t ≤ α ∧ 0 ≤ βw ∧
        βw ≤ 75 / 1000 * refMass (eImageCC (rotCC A hA S)) t ∧
        0 ≤ γ ∧ γ * (2 * ρ) ≤ 12 / 1000 * refMass (eImageCC (rotCC A hA S)) t ∧
        (∀ f, α * eucNormSq f ≤ dot (blkFF (planeMatrix D k A S t) *ᵥ f) f) ∧
        (∀ v, ewid (eImageCC (rotCC A hA S)) (blkEE (planeMatrix D k A S t) *ᵥ v) ≤
          βw * ewid (eImageCC (rotCC A hA S)) v) ∧
        (∀ v, eucNorm (blkFE (planeMatrix D k A S t) *ᵥ v) ≤
          γ * ewid (eImageCC (rotCC A hA S)) v) :=
  matFrame_accuracy (planeMatrix D k A S t) (planeMatrix_symm D k A S t) hE0
    (planeMatrix_near hR D k hA hS hB hF.ht hK hDE) hF hσ (eImage_rot_bound hA hK) hE

end PlaneFrame

section FlatSlice

/-! ### Flat slices are ambient frame bodies

A slice of a body lies in a plane. With the Gaussian measure its ambient cone matrix has the
normal block `Z · I` (`dot_coneMatrix_flat`), the level of the thin block, so the normal directions
behave as thin directions of radius `0`: a body `S ⊆ ℝ^(k+(n+e))` that is flat in its last `e`
coordinates satisfies the ambient frame hypotheses with thin part `n + e` as soon as its plane image
does (`flat_frameHyp`), with the same `ρ`, `R_F`, base widths and reference mass. The single ambient
design then gives the frame of every level (`flat_designFrame_accuracy`), and nearby slices in
tilted planes are just nearby ambient bodies, so no separate tilt estimate is needed. -/

open ConeFrameDesign GaussDesign DesignFrame SpectralGraph ConeFrameAccuracy

variable {k n e : ℕ}

/-- Forget the last `e` coordinates: `ℝ^(k+(n+e)) → ℝ^(k+n)`. -/
def dropTail (p : Fin (k + (n + e)) → ℝ) : Fin (k + n) → ℝ :=
  fun i => p (Fin.castLE (by omega) i)

lemma eP_dropTail (p : Fin (k + (n + e)) → ℝ) : eP (dropTail (k := k) (n := n) (e := e) p) = eP p := by
  funext i
  simp only [dropTail, eP]
  congr 1

lemma fP_dropTail (p : Fin (k + (n + e)) → ℝ) (j : Fin n) :
    fP (dropTail (k := k) (n := n) (e := e) p) j = fP p (Fin.castAdd e j) := by
  simp only [dropTail, fP]
  congr 1

/-- The plane image of `S` (last `e` coordinates dropped). -/
noncomputable def dropTailCC (S : CompactConvex (k + (n + e))) : CompactConvex (k + n) where
  carrier := dropTail '' S.carrier
  nonempty := S.nonempty.image _
  isCompact := S.isCompact.image (continuous_pi fun i => continuous_apply _)
  convex := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    exact ⟨a • p + b • q, S.convex hp hq ha hb hab, by funext i; simp [dropTail]⟩

/-- `S` is flat in its last `e` coordinates, with values `c`. -/
def FlatTail (S : CompactConvex (k + (n + e))) (c : Fin e → ℝ) : Prop :=
  ∀ p ∈ S.carrier, ∀ j : Fin e, fP p (Fin.natAdd n j) = c j

lemma ewid_dropTail (S : CompactConvex (k + (n + e))) (v : Fin k → ℝ) :
    ewid (dropTailCC S) v = ewid S v := by
  have hs : ∀ u, supp (eImageCC (dropTailCC S)) u = supp (eImageCC S) u := by
    intro u
    unfold supp
    congr 1
    show (fun x => dot x u) '' (eP '' (dropTail '' S.carrier)) = (fun x => dot x u) '' (eP '' S.carrier)
    rw [Set.image_image eP dropTail]
    simp only [eP_dropTail]
  rw [ewid_eq_cw_eImage, ewid_eq_cw_eImage, hs, hs]

lemma refMass_dropTail (S : CompactConvex (k + (n + e))) (t : ℝ) :
    refMass (dropTailCC S) t = refMass S t := by
  unfold refMass refWeight
  simp only [ewid_dropTail]

lemma append_sub_append {a b : ℕ} (x x' : Fin a → ℝ) (y y' : Fin b → ℝ) :
    Fin.append x y - Fin.append x' y' = Fin.append (x - x') (y - y') := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma thinF_flat {S : CompactConvex (k + (n + e))} {c : Fin e → ℝ} (hS : FlatTail S c)
    {aF : Fin n → ℝ} {RF : ℝ} (h : ThinF (dropTailCC S) aF RF) :
    ThinF S (Fin.append aF c) RF := by
  intro p hp
  have hsplit : fP p = Fin.append (fP (dropTail (k := k) (n := n) (e := e) p)) c := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left, fP_dropTail]
    · rw [Fin.append_right]; exact hS p hp b
  rw [hsplit, append_sub_append, sub_self, ConeFrame.eucNorm_append_zero]
  exact h _ ⟨p, hp, rfl⟩

/-- **A flat slice is an ambient frame body.** If `S` is flat in its last `e` coordinates and its
plane image satisfies the frame hypotheses with thin part `n`, then `S` satisfies them in the
ambient splitting with thin part `n + e` (same `ρ`, `R_F`, `t`). -/
theorem flat_frameHyp {S : CompactConvex (k + (n + e))} {c : Fin e → ℝ} (hS : FlatTail S c)
    {aF : Fin n → ℝ} {ρ RF t : ℝ} (hF : FrameHyp (dropTailCC S) aF ρ RF t)
    (hsm : ((n + e : ℕ) : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * RF / t)) ^ 2 ≤ 1 / 4) :
    FrameHyp S (Fin.append aF c) ρ RF t :=
  { hk := hF.hk, hn := le_trans hF.hn (Nat.le_add_right n e), hρ := hF.hρ,
    hbase := fun v => by rw [← ewid_dropTail]; exact hF.hbase v,
    hthin := thinF_flat hS hF.hthin, hRF := hF.hRF, ht := hF.ht, htρ := hF.htρ, hsmall := hsm }

/-- **The frame of a slice from the ambient design.** If `A S` is flat in its last `e`
coordinates and its plane image satisfies the frame hypotheses, the ambient design matrix of `S`
has its top spectral subspace equal to `Aᵀ graph T` with the frame accuracy of Lemma 10.5
(the thin part now includes the `e` normal directions). -/
theorem flat_designFrame_accuracy {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + (n + e)) R h ε) {A : Matrix (Fin (k + (n + e))) (Fin (k + (n + e))) ℝ}
    (hA : IsOrthMat A) {S : CompactConvex (k + (n + e))} {c : Fin e → ℝ}
    (hS : FlatTail (rotCC A hA S) c) {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp (dropTailCC (rotCC A hA S)) aF ρ RF t)
    (hsm : ((n + e : ℕ) : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * RF / t)) ^ 2 ≤ 1 / 4)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt (((n + e : ℕ) : ℝ) * ((n + e : ℕ) + 2) * ((n + e : ℕ) + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ S.carrier, eucNorm p ≤ B)
    (hE : designErr (k + (n + e)) R h ε k B t * (1 + B / t) ≤
      refMass (dropTailCC (rotCC A hA S)) t / 1000) :
    ∃ T : Matrix (Fin k) (Fin (n + e)) ℝ,
      (∀ f, ewid (rotCC A hA S) (T *ᵥ f) ≤
        (24 * k * Real.sqrt ((n + e : ℕ) + 2) * RF + t / 200) * eucNorm f) ∧
      specSub (designMatrix D k S t) (frameThreshold (designMatrix D k S t)) =
        (graphSub T).map (Matrix.toLin' Aᵀ) ∧
      specProj (designMatrix D k S t) (frameThreshold (designMatrix D k S t)) =
        Aᵀ * graphProj T * A ∧
      474 / 1000 * refMass (rotCC A hA S) t ≤ frameThreshold (designMatrix D k S t) ∧
      frameThreshold (designMatrix D k S t) ≤ 5685 / 10000 * refMass (rotCC A hA S) t := by
  rw [refMass_dropTail] at hE
  exact designFrame_accuracy_rot hR hh hε D hA (flat_frameHyp hS hF hsm) hσ hK hE

end FlatSlice

end MovingPlane
end DefinableSelector
