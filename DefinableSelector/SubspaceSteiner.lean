import DefinableSelector.RotatedFrame
import DefinableSelector.RationalDesigns
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-!
# DefinableSelector.SubspaceSteiner

Steiner points and design Steiner points of bodies that lie in an arbitrary affine plane
`z + range P`, where `P` is an orthogonal projector (symmetric and idempotent). This is what the
Theorem 10.4 selector needs: its base `π_V K` lies in `V = F̂^⊥` and its slice `S(K)` lies in a
translate of `F̂`, and neither subspace is a coordinate subspace.

* `exists_orth_coordProj`: every orthogonal projector is `Aᵀ diag(1_B) A` for an orthogonal `A`
  (spectral theorem).
* `steinerPoint_rot`: `st(AK) = A st(K)`.
* `steinerPoint_rel_depth`: Lemma 9.1 relative to the plane: a relative disc of radius `r` and
  diameter `≤ 2Λr` put a relative disc of radius `2 fDepth m Λ r` around `st(J)` inside `J`.
* `design_proj_mem`: the orthogonal projection of the `m`-dimensional design point `q(J)` onto
  the plane of `J` lies in `J` once `2 m η Λ ≤ fDepth m Λ`. This is the membership step of
  Theorem 10.4(i) and of the base-depth step (P3).
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace SubspaceSteiner

open EuclideanGeometry GaussianSteiner RationalDesigns SpectralGraph RotatedFrame

variable {m : ℕ}

section Projectors

/-- The coordinate projector `diag(1_B)`. -/
noncomputable def coordProj (B : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i => if i ∈ B then 1 else 0

lemma coordProj_mulVec_apply (B : Finset (Fin m)) (v : Fin m → ℝ) (i : Fin m) :
    (coordProj B *ᵥ v) i = if i ∈ B then v i else 0 := by
  unfold coordProj
  rw [mulVec_diagonal]
  split_ifs <;> simp

/-- **Spectral form of an orthogonal projector.** -/
theorem exists_orth_coordProj {P : Matrix (Fin m) (Fin m) ℝ} (hPs : Pᵀ = P) (hPP : P * P = P) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, IsOrthMat A ∧ ∃ B : Finset (Fin m),
      A * P * Aᵀ = coordProj B := by
  have hH : P.IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hPs
  set U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : U * Uᵀ = 1 := by
    rw [← hstar]; exact (mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have h2 : Uᵀ * U = 1 := by
    rw [← hstar]; exact (mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hD : Uᵀ * P * U = diagonal hH.eigenvalues := by
    have := hH.star_mul_self_mul_eq_diagonal
    rw [← hU, hstar] at this
    rw [this]
    congr 1
  refine ⟨Uᵀ, ⟨by rw [transpose_transpose]; exact h1, by rw [transpose_transpose]; exact h2⟩,
    univ.filter fun i => hH.eigenvalues i = 1, ?_⟩
  rw [transpose_transpose, hD]
  have hidem : diagonal hH.eigenvalues * diagonal hH.eigenvalues = diagonal hH.eigenvalues := by
    rw [← hD]
    calc Uᵀ * P * U * (Uᵀ * P * U) = Uᵀ * P * (U * Uᵀ) * P * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * P * U := by rw [h1, Matrix.mul_one, Matrix.mul_assoc Uᵀ P P, hPP]
  rw [diagonal_mul_diagonal] at hidem
  have hev : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have := congrFun₂ hidem i i
    simp only [diagonal_apply_eq] at this
    have h : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hfun : (fun i => if i ∈ univ.filter (fun i => hH.eigenvalues i = 1) then (1 : ℝ) else 0) =
      hH.eigenvalues := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hev i with h | h <;> rw [h] <;> norm_num
  unfold coordProj; rw [hfun]

variable {P A : Matrix (Fin m) (Fin m) ℝ} {B : Finset (Fin m)}

/-- `P = Aᵀ diag(1_B) A`. -/
lemma proj_eq_of_conj (hA : IsOrthMat A) (hC : A * P * Aᵀ = coordProj B) :
    P = Aᵀ * coordProj B * A := by
  rw [← hC]
  calc P = (Aᵀ * A) * P * (Aᵀ * A) := by rw [hA.1, Matrix.one_mul, Matrix.mul_one]
    _ = Aᵀ * (A * P * Aᵀ) * A := by simp only [Matrix.mul_assoc]

/-- A vector is fixed by `P` iff its `A`-image vanishes off `B`. -/
lemma mulVec_eq_self_iff (hA : IsOrthMat A) (hC : A * P * Aᵀ = coordProj B) (v : Fin m → ℝ) :
    P *ᵥ v = v ↔ ∀ i ∉ B, (A *ᵥ v) i = 0 := by
  rw [proj_eq_of_conj hA hC]
  constructor
  · intro h i hi
    have h' : A *ᵥ ((Aᵀ * coordProj B * A) *ᵥ v) = A *ᵥ v := by rw [h]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hA.mulVec_transpose_mulVec] at h'
    have := congrFun h' i
    rw [coordProj_mulVec_apply, if_neg hi] at this
    exact this.symm
  · intro h
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have : coordProj B *ᵥ (A *ᵥ v) = A *ᵥ v := by
      funext i
      rw [coordProj_mulVec_apply]
      split_ifs with hi
      · rfl
      · exact (h i hi).symm
    rw [this, hA.transpose_mulVec_mulVec]

/-- An orthogonal projector does not increase the Euclidean norm. -/
lemma eucNorm_proj_le (hPs : Pᵀ = P) (hPP : P * P = P) (v : Fin m → ℝ) :
    eucNorm (P *ᵥ v) ≤ eucNorm v := by
  have hsq : dot (P *ᵥ v) (P *ᵥ v) = dot v (P *ᵥ v) := by
    rw [dot_mulVec_left, hPs, mulVec_mulVec, hPP]
  have hle : eucNormSq (P *ᵥ v) ≤ eucNorm v * eucNorm (P *ᵥ v) := by
    rw [eucNormSq_eq_dot, hsq]; exact dot_le_eucNorm_mul _ _
  by_cases h0 : eucNorm (P *ᵥ v) = 0
  · rw [h0]; exact eucNorm_nonneg _
  · have hpos : 0 < eucNorm (P *ᵥ v) := lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm h0)
    have : eucNorm (P *ᵥ v) * eucNorm (P *ᵥ v) ≤ eucNorm v * eucNorm (P *ᵥ v) := by
      rw [← sq, eucNorm_sq]; exact hle
    exact le_of_mul_le_mul_right this hpos

end Projectors

section Rotation

variable {A : Matrix (Fin m) (Fin m) ℝ}

/-- **Rotation equivariance of the Steiner point:** `st(AK) = A st(K)`. -/
theorem steinerPoint_rot (hA : IsOrthMat A) (K : CompactConvex m) :
    steinerPoint (rotCC A hA K) = A *ᵥ steinerPoint K := by
  apply eq_of_forall_dot
  intro x
  rw [dot_comm, dot_comm x]
  change dot (steinerPoint (orthImageCC (orthEquiv A hA) K)) x = _
  rw [dot_steinerPoint_orth (orthEquiv A hA) (fun y => hA.eucNormSq_mulVec y),
    orthEquiv_symm_apply, dot_mulVec_left]

end Rotation


section Plane

variable {P A : Matrix (Fin m) (Fin m) ℝ} {B : Finset (Fin m)}

/-- `x` lies in the affine plane `z + range P`. -/
def InPlane (P : Matrix (Fin m) (Fin m) ℝ) (z x : Fin m → ℝ) : Prop :=
  P *ᵥ (x - z) = x - z

lemma inPlane_trans {z c x : Fin m → ℝ} (hc : InPlane P z c) (hx : InPlane P c x) :
    InPlane P z x := by
  unfold InPlane at *
  have : x - z = (x - c) + (c - z) := by abel
  rw [this, mulVec_add, hx, hc]

lemma inPlane_symm {z x : Fin m → ℝ} (h : InPlane P z x) : InPlane P x z := by
  unfold InPlane at *
  rw [← neg_sub, mulVec_neg, h]

lemma CompactConvex.ext' {K L : CompactConvex m} (h : K.carrier = L.carrier) : K = L := by
  cases K; cases L; simp only at h; subst h; rfl

lemma liftVec_congr_off (y : Fin B.card → ℝ) {w w' : Fin m → ℝ} (h : ∀ i ∉ B, w i = w' i) :
    liftVec B y w = liftVec B y w' := by
  funext i
  unfold liftVec
  split_ifs with hi
  · rfl
  · exact h i hi

lemma lift_eq_of_off {x w : Fin m → ℝ} (h : ∀ i ∉ B, x i = w i) :
    liftVec B (projVec B x) w = x := by
  rw [liftVec_congr_off _ (fun i hi => (h i hi).symm)]
  exact liftVec_projVec_self B x

lemma projVec_sub (x y : Fin m → ℝ) : projVec B (x - y) = projVec B x - projVec B y := rfl

lemma eucNorm_lift_sub (y : Fin B.card → ℝ) (w : Fin m → ℝ) :
    eucNorm (liftVec B y w - w) = eucNorm (y - projVec B w) := by
  unfold eucNorm
  congr 1
  rw [eucNormSq_split_proj B, projVec_sub, projVec_liftVec]
  have h0 : projVec Bᶜ (liftVec B y w - w) = 0 := by
    funext j
    have hmem : Bᶜ.orderEmbOfFin rfl j ∈ Bᶜ := Finset.orderEmbOfFin_mem Bᶜ rfl j
    simp only [projVec, Pi.sub_apply, Pi.zero_apply]
    rw [liftVec_apply_not_mem B _ w (Finset.mem_compl.mp hmem), sub_self]
  rw [h0, eucNormSq_zero, add_zero]

/-- The depth factor decreases with the dimension. -/
lemma fDepth_anti_dim {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    fDepth k Λ ≤ fDepth d Λ := by
  unfold fDepth
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk' : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
  have hΛ0 : 0 < Λ := by linarith
  have hb0 : 0 ≤ 1 / (10 * Λ * (d : ℝ)) := by positivity
  have hb1 : 1 / (10 * Λ * (d : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hkd : 1 / (10 * Λ * (k : ℝ)) ≤ 1 / (10 * Λ * (d : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (1 / (10 * Λ * (k : ℝ))) ^ (k - 1) ≤ (1 / (10 * Λ * (d : ℝ))) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hkd _
    _ ≤ (1 / (10 * Λ * (d : ℝ))) ^ (d - 1) := pow_le_pow_of_le_one hb0 hb1 (by omega)

/-- **Lemma 9.1 relative to an arbitrary plane.** Let `J` lie in the plane `z + range P`, contain
the relative disc of radius `r` around `c`, and have diameter `≤ 2Λr`. Then the relative disc of
radius `2 fDepth m Λ r` around `st(J)` lies in `J`. -/
theorem steinerPoint_rel_depth (hPs : Pᵀ = P) (hPP : P * P = P) (hP0 : P ≠ 0)
    {J : CompactConvex m} {z c : Fin m → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hJ : ∀ x ∈ J.carrier, InPlane P z x)
    (hdisc : ∀ y, InPlane P c y → eucNorm (y - c) ≤ r → y ∈ J.carrier)
    (hdiam : EucDiamLe J (2 * Λ * r)) :
    ∀ y, InPlane P (steinerPoint J) y → eucNorm (y - steinerPoint J) ≤ 2 * fDepth m Λ * r →
      y ∈ J.carrier := by
  obtain ⟨A, hA, B, hC⟩ := exists_orth_coordProj hPs hPP
  have hB : 1 ≤ B.card := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · exfalso; apply hP0
      rw [proj_eq_of_conj hA hC, Finset.card_eq_zero.mp h]
      have : coordProj (∅ : Finset (Fin m)) = 0 := by
        unfold coordProj; ext i j; simp [diagonal_apply]
      rw [this, Matrix.mul_zero, Matrix.zero_mul]
    · exact h
  have hBm : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hoffJ : ∀ x ∈ J.carrier, ∀ i ∉ B, (A *ᵥ x) i = (A *ᵥ z) i := by
    intro x hx i hi
    have := (mulVec_eq_self_iff hA hC (x - z)).mp (hJ x hx) i hi
    rw [mulVec_sub, Pi.sub_apply] at this; linarith
  set J' := rotCC A hA J with hJ'
  set KE : CompactConvex B.card := projCC B J' with hKE
  have hJ'eq : J' = liftCC B KE (A *ᵥ z) := by
    apply CompactConvex.ext'
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨projVec B (A *ᵥ x), ⟨A *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩,
        lift_eq_of_off (hoffJ x hx)⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      change liftVec B (projVec B (A *ᵥ x)) (A *ᵥ z) ∈ (rotCC A hA J).carrier
      rw [lift_eq_of_off (hoffJ x hx)]
      exact ⟨x, hx, rfl⟩
  have hstA : A *ᵥ steinerPoint J = liftVec B (steinerPoint KE) (A *ᵥ z) := by
    rw [← steinerPoint_rot hA, ← hJ', hJ'eq, steinerPoint_liftCC]
  have hstE : steinerPoint KE = projVec B (A *ᵥ steinerPoint J) := by
    rw [hstA, projVec_liftVec]
  have hcJ : c ∈ J.carrier := hdisc c (by unfold InPlane; simp) (by simp; exact hr.le)
  have hball : closedEucBall (projVec B (A *ᵥ c)) r ⊆ KE.carrier := by
    intro yE hyE
    set y := Aᵀ *ᵥ liftVec B yE (A *ᵥ c)
    have hAy : A *ᵥ y = liftVec B yE (A *ᵥ c) := hA.mulVec_transpose_mulVec _
    have hyc : InPlane P c y := by
      refine (mulVec_eq_self_iff hA hC (y - c)).mpr fun i hi => ?_
      rw [mulVec_sub, Pi.sub_apply, hAy, liftVec_apply_not_mem B _ _ hi, sub_self]
    have hnorm : eucNorm (y - c) ≤ r := by
      rw [← hA.eucNorm_mulVec, mulVec_sub, hAy, eucNorm_lift_sub]; exact hyE
    refine ⟨A *ᵥ y, ⟨y, hdisc y hyc hnorm, rfl⟩, ?_⟩
    rw [hAy, projVec_liftVec]
  have hdiamE : EucDiamLe KE (2 * Λ * r) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [← projVec_sub]
    refine le_trans (eucNorm_projVec_le B _) ?_
    show eucNorm (A *ᵥ x - A *ᵥ y) ≤ _
    rw [← mulVec_sub, hA.eucNorm_mulVec]
    exact hdiam x hx y hy
  have hdepth := steinerPoint_depth hB KE hr hΛ hball hdiamE
  have hfd := fDepth_anti_dim hB hBm hΛ
  intro y hy hyn
  have hstJ := steinerPoint_mem J
  have hoffy : ∀ i ∉ B, (A *ᵥ y) i = (A *ᵥ z) i := by
    intro i hi
    have h1 := (mulVec_eq_self_iff hA hC (y - steinerPoint J)).mp hy i hi
    have h2 := hoffJ _ hstJ i hi
    rw [mulVec_sub, Pi.sub_apply] at h1; linarith
  have hyE : projVec B (A *ᵥ y) ∈ KE.carrier := by
    apply hdepth
    change eucNorm (projVec B (A *ᵥ y) - steinerPoint KE) ≤ 2 * fDepth B.card Λ * r
    rw [hstE, ← projVec_sub, ← mulVec_sub]
    refine le_trans (eucNorm_projVec_le B _) ?_
    rw [hA.eucNorm_mulVec]
    nlinarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hyE
  have hxy' : A *ᵥ x = A *ᵥ y := by
    rw [← lift_eq_of_off (hoffJ x hx), ← lift_eq_of_off hoffy]
    exact congrArg (fun v => liftVec B v (A *ᵥ z)) hxy
  have : x = y := by
    rw [← hA.transpose_mulVec_mulVec x, hxy', hA.transpose_mulVec_mulVec]
  exact this ▸ hx

/-- **Design membership on a plane.** The projection `z + P (q(J) - z)` of the design point onto
the plane of `J` lies in `J`. -/
theorem design_proj_mem {η : ℝ} (D : RationalDesign m η) (hPs : Pᵀ = P) (hPP : P * P = P)
    (hP0 : P ≠ 0) {J : CompactConvex m} {z c : Fin m → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hJ : ∀ x ∈ J.carrier, InPlane P z x)
    (hdisc : ∀ y, InPlane P c y → eucNorm (y - c) ≤ r → y ∈ J.carrier)
    (hdiam : EucDiamLe J (2 * Λ * r)) (hη : 2 * (m : ℝ) * η * Λ ≤ fDepth m Λ) :
    z + P *ᵥ (D.eval J - z) ∈ J.carrier := by
  have hstJ := steinerPoint_mem J
  have hzst : InPlane P z (steinerPoint J) := hJ _ hstJ
  have hdiff : z + P *ᵥ (D.eval J - z) - steinerPoint J = P *ᵥ (D.eval J - steinerPoint J) := by
    have e1 : D.eval J - z = (D.eval J - steinerPoint J) + (steinerPoint J - z) := by abel
    rw [e1, mulVec_add, hzst]; abel
  apply steinerPoint_rel_depth hPs hPP hP0 hr hΛ hJ hdisc hdiam
  · unfold InPlane; rw [hdiff, mulVec_mulVec, hPP]
  · rw [hdiff]
    refine le_trans (eucNorm_proj_le hPs hPP _) ?_
    refine le_trans (D.eval_sub_steinerPoint_le J (by positivity) hdiam) ?_
    nlinarith

/-- **Design depth on a plane.** If `4 m η Λ ≤ fDepth m Λ`, the relative disc of radius
`fDepth m Λ r` around the projected design point lies in `J`. -/
theorem design_proj_depth {η : ℝ} (D : RationalDesign m η) (hPs : Pᵀ = P) (hPP : P * P = P)
    (hP0 : P ≠ 0) {J : CompactConvex m} {z c : Fin m → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hJ : ∀ x ∈ J.carrier, InPlane P z x)
    (hdisc : ∀ y, InPlane P c y → eucNorm (y - c) ≤ r → y ∈ J.carrier)
    (hdiam : EucDiamLe J (2 * Λ * r)) (hη : 4 * (m : ℝ) * η * Λ ≤ fDepth m Λ) :
    ∀ y, InPlane P (z + P *ᵥ (D.eval J - z)) y →
      eucNorm (y - (z + P *ᵥ (D.eval J - z))) ≤ fDepth m Λ * r → y ∈ J.carrier := by
  have hstJ := steinerPoint_mem J
  have hzst : InPlane P z (steinerPoint J) := hJ _ hstJ
  set p := z + P *ᵥ (D.eval J - z) with hp
  have hdiff : p - steinerPoint J = P *ᵥ (D.eval J - steinerPoint J) := by
    have e1 : D.eval J - z = (D.eval J - steinerPoint J) + (steinerPoint J - z) := by abel
    rw [hp, e1, mulVec_add, hzst]; abel
  have hpst : InPlane P (steinerPoint J) p := by
    unfold InPlane; rw [hdiff, mulVec_mulVec, hPP]
  have hdist : eucNorm (p - steinerPoint J) ≤ fDepth m Λ * r := by
    rw [hdiff]
    refine le_trans (eucNorm_proj_le hPs hPP _) ?_
    refine le_trans (D.eval_sub_steinerPoint_le J (by positivity) hdiam) ?_
    nlinarith
  intro y hy hyr
  apply steinerPoint_rel_depth hPs hPP hP0 hr hΛ hJ hdisc hdiam y (inPlane_trans hpst hy)
  have := eucNorm_sub_le_trans y p (steinerPoint J)
  linarith

end Plane

end SubspaceSteiner
end DefinableSelector
