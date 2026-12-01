import DefinableSelector.EllipsoidFrame

/-!
# The min–max widths `ρ_j`

The adaptive tree chooses its flag type from the intrinsic widths

  `ρ_j(K) = sup_{dim V = j} inf_{u ∈ V, |u| = 1} w_K(u) / 2`.

* `rhoW_lip`: each `ρ_j` (`1 ≤ j ≤ m`) is `1`-Lipschitz in the Euclidean Hausdorff distance.
* `le_rhoW`, `rhoW_le`: Courant–Fischer for a body boxed in a frame. If `z + Aᵀ y ∈ K` whenever
  `|y i| ≤ a i`, and `|(A (x - z)) i| ≤ b i` on `K`, then `α ≤ ρ_{|S|}(K)` when `α ≤ a i` on `S`,
  and `ρ_j(K) ≤ √m β` when `b i ≤ β` on a set `T` with `j + |T| > m`.
* `rhoW_frame`: with the ellipsoid frame of `EllipsoidFrame`, the widths are comparable to the
  frame scales `σ`: `min_S σ / (2 m²) ≤ ρ_{|S|}` and `ρ_j ≤ 2 m √m max_T σ`.
-/

open Set Finset Matrix Module

namespace DefinableSelector
namespace MinMaxWidth

open EuclideanGeometry SpectralGraph RotatedFrame SimplexRounding

variable {m : ℕ}

/-- Half the width of `K` in direction `u`. -/
noncomputable def halfW (K : CompactConvex m) (u : Fin m → ℝ) : ℝ :=
  (supp K u + supp K (-u)) / 2

lemma halfW_nonneg (K : CompactConvex m) (u : Fin m → ℝ) : 0 ≤ halfW K u := by
  obtain ⟨x, hx⟩ := K.nonempty
  have h1 := dot_le_supp K u hx
  have h2 := dot_le_supp K (-u) hx
  rw [dot_neg_right] at h2
  unfold halfW; linarith

lemma abs_halfW_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (u : Fin m → ℝ) : |halfW K u - halfW L u| ≤ δ * eucNorm u := by
  have h1 := supp_diff_le hH u
  have h2 := supp_diff_le hH (-u)
  rw [eucNorm_neg] at h2
  unfold halfW
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma exists_norm_bound (K : CompactConvex m) : ∃ R, ∀ x ∈ K.carrier, eucNorm x ≤ R := by
  obtain ⟨x0, _, hmax⟩ :=
    K.isCompact.exists_isMaxOn K.nonempty continuous_eucNorm.continuousOn
  exact ⟨eucNorm x0, fun x hx => hmax hx⟩

lemma halfW_le_of_bound (K : CompactConvex m) {R : ℝ} (hR : ∀ x ∈ K.carrier, eucNorm x ≤ R)
    (u : Fin m → ℝ) : halfW K u ≤ R * eucNorm u := by
  obtain ⟨x, hx, hxs⟩ := exists_mem_supp K u
  obtain ⟨y, hy, hys⟩ := exists_mem_supp K (-u)
  have h1 : dot x u ≤ R * eucNorm u :=
    (dot_le_eucNorm_mul x u).trans (mul_le_mul_of_nonneg_right (hR x hx) (eucNorm_nonneg _))
  have h2 : dot y (-u) ≤ R * eucNorm u := by
    have := (dot_le_eucNorm_mul y (-u)).trans
      (mul_le_mul_of_nonneg_right (hR y hy) (eucNorm_nonneg _))
    rwa [eucNorm_neg] at this
  unfold halfW; rw [← hxs, ← hys]; linarith

/-- Levels `r` such that some `j`-dimensional subspace has half-width at least `r` on its unit
sphere. -/
def widthSet (K : CompactConvex m) (j : ℕ) : Set ℝ :=
  {r | ∃ V : Submodule ℝ (Fin m → ℝ), finrank ℝ V = j ∧
    ∀ u ∈ V, eucNorm u = 1 → r ≤ halfW K u}

/-- **The min–max width** `ρ_j(K)`. -/
noncomputable def rhoW (K : CompactConvex m) (j : ℕ) : ℝ := sSup (widthSet K j)

lemma exists_unit (V : Submodule ℝ (Fin m → ℝ)) (h : finrank ℝ V ≠ 0) :
    ∃ u ∈ V, eucNorm u = 1 := by
  have hV : V ≠ ⊥ := fun h' => h (by rw [h']; exact finrank_bot ℝ (Fin m → ℝ))
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨(eucNorm v)⁻¹ • v, V.smul_mem _ hv, ?_⟩
  rw [eucNorm_smul, abs_inv, abs_of_nonneg (eucNorm_nonneg _),
    inv_mul_cancel₀ (eucNorm_pos_iff.mpr hv0).ne']

/-- The span of the coordinate vectors in `S`. -/
noncomputable def coordSpan (S : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range fun i : S => stdBasis (i : Fin m))

lemma finrank_coordSpan (S : Finset (Fin m)) : finrank ℝ (coordSpan S) = S.card := by
  unfold coordSpan
  have hli : LinearIndependent ℝ fun i : S => stdBasis (i : Fin m) := by
    have := (Pi.basisFun ℝ (Fin m)).linearIndependent.comp (fun i : S => (i : Fin m))
      Subtype.val_injective
    convert this using 1
    funext i
    simp [EuclideanGeometry.stdBasis]
  rw [finrank_span_eq_card hli]
  simp

lemma coordSpan_apply {S : Finset (Fin m)} {w : Fin m → ℝ} (hw : w ∈ coordSpan S) :
    ∀ i ∉ S, w i = 0 := by
  let Z : Submodule ℝ (Fin m → ℝ) :=
    { carrier := {w | ∀ i ∉ S, w i = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hle : coordSpan S ≤ Z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ l hl
    have hne : l ≠ (i : Fin m) := fun h => hl (h ▸ i.2)
    simp [EuclideanGeometry.stdBasis, Pi.single_apply, hne]
  exact hle hw

/-- The coordinate subspace `S` of the frame `A`. -/
noncomputable def frameSub {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    (S : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) :=
  (coordSpan S).map (orthEquiv Aᵀ hA.transpose : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))

lemma finrank_frameSub {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A) (S : Finset (Fin m)) :
    finrank ℝ (frameSub hA S) = S.card := by
  unfold frameSub
  rw [LinearEquiv.finrank_map_eq, finrank_coordSpan]

lemma frameSub_apply {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A) {S : Finset (Fin m)}
    {u : Fin m → ℝ} (hu : u ∈ frameSub hA S) : ∀ i ∉ S, (A *ᵥ u) i = 0 := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
  have : A *ᵥ (orthEquiv Aᵀ hA.transpose w) = w := by
    rw [orthEquiv_apply, hA.mulVec_transpose_mulVec]
  intro i hi
  rw [show (orthEquiv Aᵀ hA.transpose : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) w =
    orthEquiv Aᵀ hA.transpose w from rfl, this]
  exact coordSpan_apply hw i hi

lemma widthSet_nonempty (K : CompactConvex m) {j : ℕ} (hjm : j ≤ m) :
    (widthSet K j).Nonempty := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := j)
    (by rw [card_univ, Fintype.card_fin]; exact hjm)
  exact ⟨0, coordSpan S, by rw [finrank_coordSpan, hS], fun u _ _ => halfW_nonneg K u⟩

lemma bddAbove_widthSet (K : CompactConvex m) {j : ℕ} (hj : 1 ≤ j) :
    BddAbove (widthSet K j) := by
  obtain ⟨R, hR⟩ := exists_norm_bound K
  refine ⟨R, ?_⟩
  rintro r ⟨V, hV, h⟩
  obtain ⟨u, hu, hu1⟩ := exists_unit V (by omega)
  calc r ≤ halfW K u := h u hu hu1
    _ ≤ R * eucNorm u := halfW_le_of_bound K hR u
    _ = R := by rw [hu1, mul_one]

/-- **`ρ_j` is `1`-Lipschitz** in the Euclidean Hausdorff distance. -/
theorem rhoW_lip {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j ≤ m) : |rhoW K j - rhoW L j| ≤ δ := by
  have key : ∀ {K L : CompactConvex m}, EucHausdorffLe K L δ → rhoW K j ≤ rhoW L j + δ := by
    intro K L hH
    refine csSup_le (widthSet_nonempty K hjm) ?_
    rintro r ⟨V, hV, h⟩
    have hmem : r - δ ∈ widthSet L j := ⟨V, hV, fun u hu hu1 => by
      have h1 := h u hu hu1
      have h2 := abs_halfW_sub_le hH u
      rw [hu1, mul_one, abs_le] at h2
      linarith [h2.1, h2.2]⟩
    have := le_csSup (bddAbove_widthSet L hj) hmem
    unfold rhoW; linarith
  rw [abs_le]
  constructor
  · linarith [key hH.symm]
  · linarith [key hH]

/-- **Courant–Fischer, lower bound.** -/
theorem le_rhoW {K : CompactConvex m} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    {z a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hin : ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ a i) → z + Aᵀ *ᵥ y ∈ K.carrier)
    (S : Finset (Fin m)) (hS : S.Nonempty) {α : ℝ} (hα0 : 0 ≤ α) (hα : ∀ i ∈ S, α ≤ a i) :
    α ≤ rhoW K S.card := by
  refine le_csSup (bddAbove_widthSet K (Finset.card_pos.mpr hS)) ⟨frameSub hA S,
    finrank_frameSub hA S, fun u hu hu1 => ?_⟩
  set w := A *ᵥ u with hw
  have hw0 : ∀ i ∉ S, w i = 0 := frameSub_apply hA hu
  have hw1 : eucNorm w = 1 := by rw [hw, hA.eucNorm_mulVec, hu1]
  have hwi : ∀ i, |w i| ≤ 1 := by
    intro i
    have : w i ^ 2 ≤ eucNormSq w :=
      Finset.single_le_sum (f := fun i => w i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← eucNorm_sq, hw1] at this
    rw [sq_le_sq, abs_one] at this; exact this
  have hy : ∀ s : ℝ, |s| = 1 → ∀ i, |((s * α) • w) i| ≤ a i := by
    intro s hs i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hα0]
    by_cases hi : i ∈ S
    · calc α * |w i| ≤ α * 1 := mul_le_mul_of_nonneg_left (hwi i) hα0
        _ = α := mul_one α
        _ ≤ a i := hα i hi
    · rw [hw0 i hi, abs_zero, mul_zero]; exact ha i
  have hdot : ∀ s : ℝ, dot (Aᵀ *ᵥ ((s * α) • w)) u = s * α := by
    intro s
    rw [dot_mulVec_left, transpose_transpose, ← hw, dot_smul_left,
      ← eucNormSq_eq_dot, ← eucNorm_sq, hw1]
    ring
  have h1 := dot_le_supp K u (hin _ (hy 1 abs_one))
  have h2 := dot_le_supp K (-u) (hin _ (hy (-1) (by norm_num)))
  rw [dot_add_left, hdot] at h1
  rw [dot_neg_right, dot_add_left, hdot] at h2
  unfold halfW; linarith

lemma sum_abs_le_sqrt (w : Fin m → ℝ) : ∑ i, |w i| ≤ Real.sqrt m * eucNorm w := by
  have h := dot_le_eucNorm_mul (fun i => |w i|) (fun _ => (1 : ℝ))
  have e1 : dot (fun i => |w i|) (fun _ => (1 : ℝ)) = ∑ i, |w i| := by simp [dot]
  have e2 : eucNorm (fun i => |w i|) = eucNorm w := by
    unfold eucNorm eucNormSq; simp only [sq_abs]
  have e3 : eucNorm (fun _ : Fin m => (1 : ℝ)) = Real.sqrt m := by
    unfold eucNorm eucNormSq; simp
  rw [e1, e2, e3] at h; linarith

/-- **Courant–Fischer, upper bound.** -/
theorem rhoW_le {K : CompactConvex m} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A)
    {z b : Fin m → ℝ} (hout : ∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤ b i)
    {j : ℕ} (hjm : j ≤ m) (T : Finset (Fin m)) (hT : m < j + T.card) {β : ℝ}
    (hβ : ∀ i ∈ T, b i ≤ β) : rhoW K j ≤ Real.sqrt m * β := by
  obtain ⟨x0, hx0⟩ := K.nonempty
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i0, hi0⟩ := hTne
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans ((hout x0 hx0 i0).trans (hβ i0 hi0))
  refine csSup_le (widthSet_nonempty K hjm) ?_
  rintro r ⟨V, hV, h⟩
  have hdim : finrank ℝ ↥(V ⊓ frameSub hA T) ≠ 0 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (frameSub hA T)
    have h2 := Submodule.finrank_le (V ⊔ frameSub hA T)
    rw [finrank_fin_fun] at h2
    rw [hV, finrank_frameSub] at h1
    omega
  obtain ⟨u, hu, hu1⟩ := exists_unit _ hdim
  have huV : u ∈ V := (Submodule.mem_inf.mp hu).1
  have huT := frameSub_apply hA (Submodule.mem_inf.mp hu).2
  set w := A *ᵥ u with hw
  have hw1 : eucNorm w = 1 := by rw [hw, hA.eucNorm_mulVec, hu1]
  have hbound : ∀ x ∈ K.carrier, ∀ s : ℝ, |s| = 1 →
      dot x (s • u) ≤ dot z (s • u) + Real.sqrt m * β := by
    intro x hx s hs
    have e : dot x (s • u) - dot z (s • u) = s * ∑ i, (A *ᵥ (x - z)) i * w i := by
      rw [← dot_sub_left, dot_smul_right, ← hA.dot_mulVec]
      rfl
    have hsum : |∑ i, (A *ᵥ (x - z)) i * w i| ≤ β * ∑ i, |w i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      by_cases hi : i ∈ T
      · exact mul_le_mul_of_nonneg_right ((hout x hx i).trans (hβ i hi)) (abs_nonneg _)
      · rw [huT i hi, abs_zero, mul_zero, mul_zero]
    have hs' : s * ∑ i, (A *ᵥ (x - z)) i * w i ≤ β * ∑ i, |w i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hs, one_mul]; exact hsum
    have := sum_abs_le_sqrt w
    rw [hw1, mul_one] at this
    have : β * ∑ i, |w i| ≤ β * Real.sqrt m := mul_le_mul_of_nonneg_left this hβ0
    linarith
  obtain ⟨x, hx, hxs⟩ := exists_mem_supp K u
  obtain ⟨y, hy, hys⟩ := exists_mem_supp K (-u)
  have h1 := hbound x hx 1 abs_one
  have h2 := hbound y hy (-1) (by norm_num)
  rw [one_smul] at h1
  rw [neg_one_smul] at h2
  have := h u huV hu1
  unfold halfW at this
  rw [← hxs, ← hys] at this
  have e3 : dot z (-u) = - dot z u := dot_neg_right z u
  linarith

/-- **The widths are comparable to the ellipsoid-frame scales.** -/
theorem rhoW_frame (K : CompactConvex m) (hm : 1 ≤ m)
    (hfull : ∃ w : Fin (m + 1) → Fin m → ℝ, (∀ i, w i ∈ K.carrier) ∧ (edgeMat w).det ≠ 0) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ, IsOrthMat A ∧ ∃ z σ : Fin m → ℝ, (∀ i, 0 < σ i) ∧
      (∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤ 2 * m * σ i) ∧
      (∀ y : Fin m → ℝ, (∀ i, |y i| ≤ σ i / (2 * m ^ 2)) → z + Aᵀ *ᵥ y ∈ K.carrier) ∧
      (∀ S : Finset (Fin m), S.Nonempty → ∀ α, 0 ≤ α → (∀ i ∈ S, α ≤ σ i) →
        α / (2 * m ^ 2) ≤ rhoW K S.card) ∧
      (∀ j ≤ m, ∀ T : Finset (Fin m), m < j + T.card → ∀ β, (∀ i ∈ T, σ i ≤ β) →
        rhoW K j ≤ Real.sqrt m * (2 * m * β)) := by
  obtain ⟨A, hA, z, σ, hσ, hout, hin⟩ := EllipsoidFrame.ellipsoid_frame K hm hfull
  have hm2 : (0 : ℝ) < 2 * m ^ 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  refine ⟨A, hA, z, σ, hσ, hout, hin, fun S hS α hα0 hα => ?_, fun j hj T hT β hβ => ?_⟩
  · exact le_rhoW hA (fun i => (div_pos (hσ i) hm2).le) hin S hS (div_nonneg hα0 hm2.le)
      fun i hi => div_le_div_of_nonneg_right (hα i hi) hm2.le
  · refine rhoW_le hA hout hj T hT fun i hi => ?_
    have : (0 : ℝ) ≤ 2 * m := by positivity
    exact mul_le_mul_of_nonneg_left (hβ i hi) this

end MinMaxWidth
end DefinableSelector
