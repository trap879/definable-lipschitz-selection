import DefinableSelector.GapSelectorFrame

/-!
# DefinableSelector.SelectorScale

The scale of the Theorem 10.4 selector, `t(K) = c · r̂(K)` with `r̂ = ρ_k` (program note §10.1):
`r̂(K) = max_{dim V = k} min_{u ∈ S(V)} w_K(u)/2`.

* `abs_tsel_sub_le`: `|t(K) - t(L)| ≤ c · d_H(K, L)`.
* `rho_ge_of_base`: if every `E`-direction of the rotated body has width `≥ 2ρ`, then `ρ ≤ r̂(K)`
  (take `V = E`).
* `rho_le_of_thin`: if some unit `E`-direction has width `≤ 2ρ'` and the `F`-part has radius `R_F`,
  then `r̂(K) ≤ ρ' + R_F`: every `k`-plane `V` meets `span(e_min) ⊕ F`, because the map
  `(u, s) ↦ π_E(Au) - s e_min` from `V × ℝ` (dimension `k + 1`) to `ℝ^k` has a kernel.

So the selector's scale satisfies `cρ ≤ t(K) ≤ c(ρ' + R_F)`, which with `ρ' = ρ` (the exact half
minimal width) is the window used by the frame hypotheses.
-/

open Set Finset Matrix Module

namespace DefinableSelector
namespace SelectorScale

open EuclideanGeometry IntrinsicWidths ConeFrame RotatedFrame SpectralGraph

section Scale

variable {m : ℕ}

/-- The selector's scale `t(K) = c ρ_k(K)`. -/
noncomputable def tsel (c : ℝ) (k : ℕ) (K : CompactConvex m) : ℝ := c * rho K k

theorem abs_tsel_sub_le {c : ℝ} (hc : 0 ≤ c) {K L : CompactConvex m} {δ : ℝ}
    (hH : EucHausdorffLe K L δ) {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    |tsel c k K - tsel c k L| ≤ c * δ := by
  unfold tsel
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (abs_rho_sub_le hH hk hkm) hc

lemma tsel_translate (c : ℝ) (k : ℕ) (K : CompactConvex m) (a : Fin m → ℝ) :
    tsel c k (translateCC K a) = tsel c k K := by
  unfold tsel; rw [rho_translate]

end Scale

section Bounds

variable {k n : ℕ} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- `v ↦ (v, 0)`. -/
def eLin : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) where
  toFun v := Fin.append v 0
  map_add' u v := by
    rw [← ConeFrame.append_add]; simp
  map_smul' a v := by
    rw [RingHom.id_apply, ← ConeFrame.append_smul]; simp

/-- The rotated `E`-subspace `Aᵀ (ℝ^k × 0)`. -/
def eSub (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Submodule ℝ (Fin (k + n) → ℝ) :=
  LinearMap.range (Matrix.toLin' Aᵀ ∘ₗ eLin)

lemma finrank_eSub (hA : IsOrthMat A) : finrank ℝ (eSub (n := n) A) = k := by
  unfold eSub
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro v w h
  have h' : A *ᵥ (Aᵀ *ᵥ Fin.append v 0) = A *ᵥ (Aᵀ *ᵥ Fin.append w 0) := by
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, eLin, LinearMap.coe_mk,
      AddHom.coe_mk] at h
    rw [h]
  rw [hA.mulVec_transpose_mulVec, hA.mulVec_transpose_mulVec] at h'
  have := congrArg eP h'
  simpa using this

/-- **Lower bound** `ρ ≤ r̂(K)`. -/
theorem rho_ge_of_base (hA : IsOrthMat A) (hk : 1 ≤ k) {K : CompactConvex (k + n)} {ρ : ℝ}
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid (rotCC A hA K) v) : ρ ≤ rho K k := by
  refine le_trans ?_ (le_rho K (finrank_eSub hA))
  refine le_minHalfWidth K (ne_bot_of_finrank_pos (by rw [finrank_eSub hA]; omega)) ?_
  rintro u ⟨⟨v, rfl⟩, hu⟩
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, eLin, LinearMap.coe_mk,
    AddHom.coe_mk] at hu ⊢
  have hv : eucNorm v = 1 := by
    have h1 : eucNorm (Aᵀ *ᵥ Fin.append v 0) = 1 := eucNorm_eq_one_of_eucNormSq hu
    rw [hA.transpose.eucNorm_mulVec] at h1
    unfold eucNorm at h1 ⊢; rw [ConeFrame.eucNormSq_append] at h1; simpa [eucNormSq] using h1
  have hw : width K (Aᵀ *ᵥ Fin.append v 0) = ewid (rotCC A hA K) v := by
    unfold ewid
    conv_rhs => rw [← hA.mulVec_transpose_mulVec (Fin.append v 0)]
    rw [cw_rotCC_mulVec]; rfl
  rw [hw]
  have := hbase v
  rw [hv, mul_one] at this
  linarith

lemma cw_append_zero_le {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) (y : Fin n → ℝ) :
    cw K (Fin.append (0 : Fin k → ℝ) y) ≤ 2 * RF * eucNorm y := by
  unfold cw
  have h1 := supp_append_le hthin 0 y
  have h2 := supp_append_le hthin 0 (-y)
  have e1 : -(Fin.append (0 : Fin k → ℝ) y) = Fin.append (0 : Fin k → ℝ) (-y) := by
    rw [← ConeFrame.append_neg, neg_zero]
  rw [e1]
  rw [ConeFrame.append_zero_zero, supp_zero, eucNorm_neg, dot_neg_left] at h2
  rw [ConeFrame.append_zero_zero, supp_zero] at h1
  linarith

/-- **Upper bound** `r̂(K) ≤ ρ' + R_F`. -/
theorem rho_le_of_thin (hA : IsOrthMat A) {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF (rotCC A hA K) aF RF) (hRF : 0 ≤ RF) {emin : Fin k → ℝ} {ρ' : ℝ}
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA K) emin ≤ 2 * ρ') :
    rho K k ≤ ρ' + RF := by
  have hρ' : 0 ≤ ρ' := by
    have := ewid_nonneg (k := k) (n := n) (rotCC A hA K) emin
    linarith
  refine rho_le (by omega) fun V hV => ?_
  set φ : V × ℝ →ₗ[ℝ] (Fin k → ℝ) :=
    (ePartLin ∘ₗ Matrix.toLin' A ∘ₗ V.subtype).coprod (-(LinearMap.id.smulRight emin)) with hφ
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, hV, Module.finrank_fin_fun, Module.finrank_self]; omega
  obtain ⟨⟨u, s⟩, hus, hne⟩ := Submodule.ne_bot_iff _ |>.mp hker
  rw [LinearMap.mem_ker] at hus
  have hEu : eP (A *ᵥ (u : Fin (k + n) → ℝ)) = s • emin := by
    simp only [hφ, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Matrix.toLin'_apply, LinearMap.neg_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
      at hus
    have : ePartLin (A *ᵥ (u : Fin (k + n) → ℝ)) = s • emin := by
      rw [← sub_eq_zero]; simpa [sub_eq_add_neg] using hus
    exact this
  have hu0 : (u : Fin (k + n) → ℝ) ≠ 0 := by
    intro h0
    apply hne
    have hs : s • emin = 0 := by rw [← hEu, h0, mulVec_zero]; rfl
    have hs0 : s = 0 := by
      rcases smul_eq_zero.mp hs with h | h
      · exact h
      · rw [h, eucNorm_zero] at hemin; exact absurd hemin (by norm_num)
    have hu : u = 0 := Subtype.ext h0
    rw [hu, hs0]; rfl
  set uh := (eucNorm (u : Fin (k + n) → ℝ))⁻¹ • (u : Fin (k + n) → ℝ) with huh
  have huhmem : uh ∈ unitSphereIn V := normalize_mem_unitSphereIn u.2 hu0
  have hnu : 0 < eucNorm (u : Fin (k + n) → ℝ) := eucNorm_pos_iff.mpr hu0
  set s' := (eucNorm (u : Fin (k + n) → ℝ))⁻¹ * s with hs'
  set z := A *ᵥ uh with hz
  have hEz : eP z = s' • emin := by
    rw [hz, huh, mulVec_smul]
    show (eucNorm (u : Fin (k + n) → ℝ))⁻¹ • eP (A *ᵥ (u : Fin (k + n) → ℝ)) = s' • emin
    rw [hEu, smul_smul]
  have hz1 : eucNormSq z = 1 := by rw [hz, hA.eucNormSq_mulVec]; exact huhmem.2
  have hsplit : eucNormSq z = s' ^ 2 + eucNormSq (fP z) := by
    have h := ConeFrame.eucNormSq_append (eP z) (fP z)
    rw [ConeFrame.append_eP_fP] at h
    rw [h, hEz, eucNormSq_smul, ← eucNorm_sq emin, hemin]; ring
  have hs'1 : |s'| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [eucNormSq_nonneg (fP z)]
  have hf1 : eucNorm (fP z) ≤ 1 := by
    unfold eucNorm; rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s'])
  have hzs : z = s' • Fin.append emin (0 : Fin n → ℝ) + Fin.append (0 : Fin k → ℝ) (fP z) := by
    conv_lhs => rw [← ConeFrame.append_eP_fP z, hEz]
    rw [← ConeFrame.append_smul, smul_zero, ← ConeFrame.append_add, add_zero, zero_add]
  have hwidth : width K uh = cw (rotCC A hA K) z := by
    rw [hz, cw_rotCC_mulVec]; rfl
  have hcw : cw (rotCC A hA K) z ≤ |s'| * (2 * ρ') + 2 * RF * eucNorm (fP z) := by
    conv_lhs => rw [hzs]
    refine le_trans (cw_add_le _ _ _) (add_le_add ?_ (cw_append_zero_le hthin _))
    rw [cw_smul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have := minHalfWidth_le K huhmem
  rw [hwidth] at this
  have h1 : |s'| * (2 * ρ') ≤ 2 * ρ' := mul_le_of_le_one_left (by linarith) hs'1
  have h2 : 2 * RF * eucNorm (fP z) ≤ 2 * RF := mul_le_of_le_one_right (by linarith) hf1
  linarith

end Bounds

end SelectorScale
end DefinableSelector
