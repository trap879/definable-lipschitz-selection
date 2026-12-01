import DefinableSelector.SubspaceSteiner

/-!
# DefinableSelector.SingleGapSelector

The selector of program note Theorem 10.4 for a given thin projector `P` (in the selector,
`P = specProj N_ν(K)`, the projector onto `F̂`; `V = F̂^⊥` has projector `1 - P`):

* `b(K) = (1 - P) q(π_V K)`, the projected design point of the base `π_V K`;
* `S(K) = K ∩ (b(K) + range P)`, the slice through `b(K)`;
* `s(K) = b(K) + P q(S(K))`, the projection of the design point of `S(K)` onto its plane.

`gapSel_mem` is the membership half of Theorem 10.4(i), stated for any orthogonal projector `P`
and any body whose base contains a relative disc, whose slices are thin, and which contains a
ball. The design point of the base has relative depth (`design_proj_depth`); a point of the base
at that depth beyond `b(K)` lifts to `x'' ∈ K`, and the convex combination of the ball with `x''`
puts a relative disc of radius `μ r_F` in `S(K)`; `design_proj_mem` on `S(K)` finishes.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace SingleGapSelector

open EuclideanGeometry GaussianSteiner RationalDesigns SpectralGraph RotatedFrame SubspaceSteiner

variable {m : ℕ}

section Defs

/-- The linear image `M K`. -/
noncomputable def matImageCC (M : Matrix (Fin m) (Fin m) ℝ) (K : CompactConvex m) :
    CompactConvex m where
  carrier := (fun x => M *ᵥ x) '' K.carrier
  nonempty := K.nonempty.image _
  isCompact := K.isCompact.image (Continuous.matrix_mulVec continuous_const continuous_id)
  convex := K.convex.linear_image (Matrix.toLin' M)

/-- The slice `K ∩ (b + range P)`. -/
def sliceSet (P : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (K : CompactConvex m) :
    Set (Fin m → ℝ) :=
  K.carrier ∩ {x | InPlane P b x}

/-- The slice as a compact convex body, given that it is nonempty. -/
noncomputable def sliceCCP (P : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (K : CompactConvex m)
    (h : (sliceSet P b K).Nonempty) : CompactConvex m where
  carrier := sliceSet P b K
  nonempty := h
  isCompact := K.isCompact.inter_right (isClosed_eq
    (Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const))
    (continuous_id.sub continuous_const))
  convex := by
    refine K.convex.inter ?_
    intro x hx y hy s t _ _ hst
    simp only [mem_setOf_eq, InPlane] at hx hy ⊢
    have e : s • x + t • y - b = s • (x - b) + t • (y - b) := by
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (b i) * hst
    rw [e, mulVec_add, mulVec_smul, mulVec_smul, hx, hy]

variable {η : ℝ}

/-- The base point `b(K) = (1 - P) q(π_V K)`. -/
noncomputable def basePoint (Q : RationalDesign m η) (P : Matrix (Fin m) (Fin m) ℝ)
    (K : CompactConvex m) : Fin m → ℝ :=
  (1 - P) *ᵥ Q.eval (matImageCC (1 - P) K)

open Classical in
/-- The single-gap selector `s(K) = b(K) + P q(S(K))`. -/
noncomputable def gapSel (Q : RationalDesign m η) (P : Matrix (Fin m) (Fin m) ℝ)
    (K : CompactConvex m) : Fin m → ℝ :=
  if h : (sliceSet P (basePoint Q P K) K).Nonempty then
    basePoint Q P K + P *ᵥ Q.eval (sliceCCP P (basePoint Q P K) K h)
  else basePoint Q P K

end Defs

section Membership

variable {η : ℝ}

lemma compl_proj_symm {P : Matrix (Fin m) (Fin m) ℝ} (hPs : Pᵀ = P) : (1 - P)ᵀ = 1 - P := by
  rw [transpose_sub, transpose_one, hPs]

lemma compl_proj_idem {P : Matrix (Fin m) (Fin m) ℝ} (hPP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]

lemma proj_mul_compl {P : Matrix (Fin m) (Fin m) ℝ} (hPP : P * P = P) : P * (1 - P) = 0 := by
  rw [mul_sub, Matrix.mul_one, hPP, sub_self]

/-- **Theorem 10.4(i), membership, for a given thin projector**, together with the relative depth
`fDepth m Λ₀ r₀` of the base point and nonemptiness of the slice. -/
theorem gapSel_mem (Q : RationalDesign m η) {P : Matrix (Fin m) (Fin m) ℝ}
    (hPs : Pᵀ = P) (hPP : P * P = P) (hP0 : P ≠ 0) (hV0 : 1 - P ≠ 0)
    {K : CompactConvex m} {a c₀ : Fin m → ℝ} {r₀ rF Λ₀ ΛS : ℝ}
    (hr₀ : 0 < r₀) (hrF : 0 < rF) (hΛ₀ : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS)
    (hbase : ∀ y, InPlane (1 - P) c₀ y → eucNorm (y - c₀) ≤ r₀ →
      y ∈ (matImageCC (1 - P) K).carrier)
    (hbdiam : EucDiamLe (matImageCC (1 - P) K) (2 * Λ₀ * r₀))
    (hball : closedEucBall a rF ⊆ K.carrier)
    (hslice : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y →
      eucNorm (x - y) ≤ 2 * ΛS * (fDepth m Λ₀ / (2 * Λ₀ + fDepth m Λ₀) * rF))
    (hη₀ : 4 * (m : ℝ) * η * Λ₀ ≤ fDepth m Λ₀) (hηS : 2 * (m : ℝ) * η * ΛS ≤ fDepth m ΛS) :
    (∀ y, InPlane (1 - P) (basePoint Q P K) y →
        eucNorm (y - basePoint Q P K) ≤ fDepth m Λ₀ * r₀ → y ∈ (matImageCC (1 - P) K).carrier) ∧
      (sliceSet P (basePoint Q P K) K).Nonempty ∧ gapSel Q P K ∈ K.carrier := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (Subsingleton.elim P 0) hP0
    · exact h
  set Pv : Matrix (Fin m) (Fin m) ℝ := 1 - P with hPv
  have hPvs : Pvᵀ = Pv := compl_proj_symm hPs
  have hPvPv : Pv * Pv = Pv := compl_proj_idem hPP
  have hPPv : P * Pv = 0 := proj_mul_compl hPP
  have hPvP : ∀ v, v - Pv *ᵥ v = P *ᵥ v := fun v => by
    rw [hPv, sub_mulVec, one_mulVec]; abel
  set J := matImageCC Pv K with hJ
  have hJplane : ∀ x ∈ J.carrier, InPlane Pv 0 x := by
    rintro _ ⟨x, -, rfl⟩
    unfold InPlane; rw [sub_zero, mulVec_mulVec, hPvPv]
  set b := basePoint Q P K with hb
  have hb' : b = 0 + Pv *ᵥ (Q.eval J - 0) := by rw [hb, basePoint, zero_add, sub_zero]
  have hbdepth := design_proj_depth Q hPvs hPvPv hV0 hr₀ hΛ₀ hJplane hbase hbdiam hη₀
  rw [← hb'] at hbdepth
  set f := fDepth m Λ₀ with hf
  have hf0 : 0 < f := fDepth_pos hm hΛ₀
  have hPb : P *ᵥ b = 0 := by rw [hb, basePoint, mulVec_mulVec, ← hPv, hPPv, zero_mulVec]
  have hPvb : Pv *ᵥ b = b := by
    rw [hb, basePoint, mulVec_mulVec, ← hPv, hPvPv]
  have hbJ : b ∈ J.carrier :=
    hbdepth b (by unfold InPlane; rw [sub_self, mulVec_zero]) (by
      rw [sub_self, eucNorm_zero]; positivity)
  have hPa : Pv *ᵥ a ∈ J.carrier :=
    ⟨a, hball (by show eucNorm (a - a) ≤ rF; rw [sub_self, eucNorm_zero]; exact hrF.le), rfl⟩
  set d := b - Pv *ᵥ a with hd
  have hPvd : Pv *ᵥ d = d := by rw [hd, mulVec_sub, hPvb, mulVec_mulVec, hPvPv]
  set β' := f * r₀ with hβ'
  have hβ'0 : 0 < β' := mul_pos hf0 hr₀
  set z'' := b + (β' / eucNorm d) • d with hz''
  have hz''J : z'' ∈ J.carrier := by
    apply hbdepth
    · unfold InPlane
      rw [hz'', add_sub_cancel_left, mulVec_smul, hPvd]
    · rw [hz'', add_sub_cancel_left, eucNorm_smul]
      by_cases hd0 : eucNorm d = 0
      · rw [hd0, mul_zero]; exact hβ'0.le
      · rw [abs_of_nonneg (div_nonneg hβ'0.le (eucNorm_nonneg d)),
          div_mul_cancel₀ _ hd0]
  obtain ⟨x'', hx''K, hPx''0⟩ := hz''J
  have hPx'' : Pv *ᵥ x'' = z'' := hPx''0
  set μ := β' / (eucNorm d + β') with hμ
  have hden : 0 < eucNorm d + β' := by linarith [eucNorm_nonneg d]
  have hμpos : 0 < μ := div_pos hβ'0 hden
  have hμ1 : μ ≤ 1 := by
    rw [hμ, div_le_one hden]; linarith [eucNorm_nonneg d]
  have hcomb : μ • (Pv *ᵥ a) + (1 - μ) • z'' = b := by
    by_cases hd0 : eucNorm d = 0
    · have hd00 : d = 0 := eucNorm_eq_zero.mp hd0
      have hμ' : μ = 1 := by rw [hμ, hd0, zero_add, div_self hβ'0.ne']
      have hba : b = Pv *ᵥ a := sub_eq_zero.mp hd00
      rw [hμ', sub_self, zero_smul, add_zero, one_smul, ← hba]
    · have hdpos : 0 < eucNorm d := lt_of_le_of_ne (eucNorm_nonneg d) (Ne.symm hd0)
      have hkey : (1 - μ) * (β' / eucNorm d) = μ := by
        rw [hμ]; field_simp; ring
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz'', hd, Pi.sub_apply]
      linear_combination (b i - (Pv *ᵥ a) i) * hkey
  set w := μ • a + (1 - μ) • x'' with hw
  have hPw : Pv *ᵥ w = b := by
    rw [hw, mulVec_add, mulVec_smul, mulVec_smul]
    change μ • (Pv *ᵥ a) + (1 - μ) • (Pv *ᵥ x'') = b
    rw [hPx'']; exact hcomb
  have hwb : InPlane P b w := by
    unfold InPlane
    have e : w - b = P *ᵥ w := by rw [← hPw]; exact hPvP w
    rw [e, mulVec_mulVec, hPP]
  have hSdisc : ∀ y, InPlane P w y → eucNorm (y - w) ≤ μ * rF → y ∈ sliceSet P b K := by
    intro y hy hyr
    refine ⟨?_, inPlane_trans hwb hy⟩
    have hμne : μ ≠ 0 := hμpos.ne'
    have hmem : a + μ⁻¹ • (y - w) ∈ K.carrier := by
      apply hball
      show eucNorm (a + μ⁻¹ • (y - w) - a) ≤ rF
      rw [add_sub_cancel_left, eucNorm_smul, abs_of_pos (inv_pos.mpr hμpos)]
      calc μ⁻¹ * eucNorm (y - w) ≤ μ⁻¹ * (μ * rF) :=
            mul_le_mul_of_nonneg_left hyr (inv_pos.mpr hμpos).le
        _ = rF := by field_simp
    have hy_eq : μ • (a + μ⁻¹ • (y - w)) + (1 - μ) • x'' = y := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hμne, one_smul, hw]; abel
    rw [← hy_eq]
    exact K.convex hmem hx''K hμpos.le (by linarith) (by ring)
  have hne : (sliceSet P b K).Nonempty :=
    ⟨w, hSdisc w (by unfold InPlane; rw [sub_self, mulVec_zero])
      (by rw [sub_self, eucNorm_zero]; positivity)⟩
  set S := sliceCCP P b K hne with hS
  have hSplane : ∀ x ∈ S.carrier, InPlane P b x := fun x hx => hx.2
  have hoff : ∀ x ∈ S.carrier, Pv *ᵥ x = b := by
    intro x hx
    have h1 : P *ᵥ (x - b) = x - b := hx.2
    have h2 : Pv *ᵥ (x - b) = 0 := by
      rw [hPv, sub_mulVec, one_mulVec, h1, sub_self]
    rw [mulVec_sub, hPvb, sub_eq_zero] at h2; exact h2
  have hdle : eucNorm d ≤ 2 * Λ₀ * r₀ := hbdiam b hbJ _ hPa
  have hμ0 : f / (2 * Λ₀ + f) ≤ μ := by
    rw [hμ, hβ', div_le_div_iff (by positivity) hden]
    nlinarith [mul_le_mul_of_nonneg_left hdle hf0.le]
  have hSdiam : EucDiamLe S (2 * ΛS * (μ * rF)) := by
    intro x hx y hy
    refine le_trans (hslice x hx.1 y hy.1 (by rw [hoff x hx, hoff y hy])) ?_
    have := mul_le_mul_of_nonneg_right hμ0 hrF.le
    nlinarith
  have hmem := design_proj_mem Q hPs hPP hP0 (mul_pos hμpos hrF) hΛS hSplane
    (fun y hy hyr => hSdisc y hy hyr) hSdiam hηS
  have hgs : gapSel Q P K = b + P *ᵥ Q.eval S := by
    unfold gapSel
    exact dif_pos hne
  have e : b + P *ᵥ (Q.eval S - b) = b + P *ᵥ Q.eval S := by
    rw [mulVec_sub, hPb, sub_zero]
  refine ⟨hbdepth, hne, ?_⟩
  rw [hgs, ← e]
  exact hmem.1

end Membership

end SingleGapSelector
end DefinableSelector
