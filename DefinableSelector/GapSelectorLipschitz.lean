import DefinableSelector.SingleGapSelector

/-!
# DefinableSelector.GapSelectorLipschitz

The Lipschitz half of Theorem 10.4, for given thin projectors `P` (of `K`) and `P'` (of `L`).

* `gapSel_translate`: `s(K + a) = s(K) + a` (when the slice is nonempty).
* `interp`: Lemma 8.4(ii)/(P4). If the base point `b` has relative depth `β` in `π_V K` and
  `K` has extent `≤ W` along `range P`, every `y ∈ K` is joined to the slice `S(K)` by
  `z' - y = (b - P_V y) + f` with `f ∈ range P`, `|f| ≤ |b - P_V y| W / β`.
* `caseB_core`: Case B of Theorem 10.4(ii) in origin form (`0 ∈ S(K)`, `b(K) = 0`): an explicit
  bound on `|s(K) - s(L)|` from the frame differences (`α`, `θ`), extents (`W`, `W'`), slice
  diameter `D_S`, diameter `D` and base depth `β`.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapSelectorLipschitz

open EuclideanGeometry GaussianSteiner RationalDesigns SpectralGraph RotatedFrame SubspaceSteiner
  SingleGapSelector

variable {m : ℕ} {η : ℝ}

section Translate

variable {P : Matrix (Fin m) (Fin m) ℝ}

lemma matImageCC_translate (M : Matrix (Fin m) (Fin m) ℝ) (K : CompactConvex m)
    (a : Fin m → ℝ) :
    matImageCC M (translateCC K a) = translateCC (matImageCC M K) (M *ᵥ a) := by
  apply CompactConvex.ext'
  ext p; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨M *ᵥ x, ⟨x, hx, rfl⟩, by simp [mulVec_add]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + a, ⟨x, hx, rfl⟩, by simp [mulVec_add]⟩

lemma basePoint_translate (Q : RationalDesign m η) (hPP : P * P = P) (K : CompactConvex m)
    (a : Fin m → ℝ) :
    basePoint Q P (translateCC K a) = basePoint Q P K + (1 - P) *ᵥ a := by
  unfold basePoint
  rw [matImageCC_translate, Q.eval_translate, mulVec_add, mulVec_mulVec, compl_proj_idem hPP]

lemma inPlane_translate_iff (hPP : P * P = P) (b a x : Fin m → ℝ) :
    InPlane P (b + (1 - P) *ᵥ a) (x + a) ↔ InPlane P b x := by
  unfold InPlane
  have e : x + a - (b + (1 - P) *ᵥ a) = (x - b) + P *ᵥ a := by
    rw [sub_mulVec, one_mulVec]; abel
  rw [e, mulVec_add, mulVec_mulVec, hPP]
  constructor
  · intro h; exact add_right_cancel h
  · intro h; rw [h]

lemma sliceSet_translate (hPP : P * P = P) (b : Fin m → ℝ) (K : CompactConvex m)
    (a : Fin m → ℝ) :
    sliceSet P (b + (1 - P) *ᵥ a) (translateCC K a) = (fun x => x + a) '' sliceSet P b K := by
  ext p; constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨x, ⟨hx, (inPlane_translate_iff hPP b a x).mp hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxp⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (inPlane_translate_iff hPP b a x).mpr hxp⟩

/-- **Translation equivariance** of the selector. -/
theorem gapSel_translate (Q : RationalDesign m η) (hPP : P * P = P) (K : CompactConvex m)
    (a : Fin m → ℝ) (hne : (sliceSet P (basePoint Q P K) K).Nonempty) :
    gapSel Q P (translateCC K a) = gapSel Q P K + a := by
  have hb := basePoint_translate Q hPP K a
  have hS := sliceSet_translate hPP (basePoint Q P K) K a
  have hne' : (sliceSet P (basePoint Q P (translateCC K a)) (translateCC K a)).Nonempty := by
    rw [hb, hS]; exact hne.image _
  have hSeq : sliceCCP P (basePoint Q P (translateCC K a)) (translateCC K a) hne' =
      translateCC (sliceCCP P (basePoint Q P K) K hne) a := by
    apply CompactConvex.ext'
    show sliceSet P (basePoint Q P (translateCC K a)) (translateCC K a) = _
    rw [hb, hS]; rfl
  have h1 : gapSel Q P (translateCC K a) = basePoint Q P (translateCC K a) +
      P *ᵥ Q.eval (sliceCCP P (basePoint Q P (translateCC K a)) (translateCC K a) hne') := by
    unfold gapSel; exact dif_pos hne'
  have h2 : gapSel Q P K = basePoint Q P K + P *ᵥ Q.eval (sliceCCP P (basePoint Q P K) K hne) := by
    unfold gapSel; exact dif_pos hne
  rw [h1, h2, hSeq, Q.eval_translate, hb, mulVec_add, sub_mulVec, one_mulVec]
  abel


open Classical in
/-- **The single-gap step with a general tail** `σ`: `s_σ(K) = b(K) + P σ(S(K))`. The single-gap
selector is the tail `σ = q` (`gapSel_eq_T`); several-level selectors use the next level's
selector as the tail. -/
noncomputable def gapSelT (Q : RationalDesign m η) (σ : CompactConvex m → Fin m → ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) (K : CompactConvex m) : Fin m → ℝ :=
  if h : (sliceSet P (basePoint Q P K) K).Nonempty then
    basePoint Q P K + P *ᵥ σ (sliceCCP P (basePoint Q P K) K h)
  else basePoint Q P K

lemma gapSel_eq_T (Q : RationalDesign m η) (P : Matrix (Fin m) (Fin m) ℝ) (K : CompactConvex m) :
    gapSel Q P K = gapSelT Q Q.eval P K := rfl

lemma sliceCCP_translate (Q : RationalDesign m η) (hPP : P * P = P) (K : CompactConvex m)
    (a : Fin m → ℝ) (hne : (sliceSet P (basePoint Q P K) K).Nonempty)
    (hne' : (sliceSet P (basePoint Q P (translateCC K a)) (translateCC K a)).Nonempty) :
    sliceCCP P (basePoint Q P (translateCC K a)) (translateCC K a) hne' =
      translateCC (sliceCCP P (basePoint Q P K) K hne) a := by
  apply CompactConvex.ext'
  show sliceSet P (basePoint Q P (translateCC K a)) (translateCC K a) = _
  rw [basePoint_translate Q hPP K a, sliceSet_translate hPP (basePoint Q P K) K a]; rfl

/-- Translation equivariance of the step, for a translation-equivariant tail. -/
theorem gapSelT_translate (Q : RationalDesign m η) (σ : CompactConvex m → Fin m → ℝ)
    (hσt : ∀ (S : CompactConvex m) (a : Fin m → ℝ), σ (translateCC S a) = σ S + a)
    (hPP : P * P = P) (K : CompactConvex m) (a : Fin m → ℝ)
    (hne : (sliceSet P (basePoint Q P K) K).Nonempty) :
    gapSelT Q σ P (translateCC K a) = gapSelT Q σ P K + a := by
  have hb := basePoint_translate Q hPP K a
  have hS := sliceSet_translate hPP (basePoint Q P K) K a
  have hne' : (sliceSet P (basePoint Q P (translateCC K a)) (translateCC K a)).Nonempty := by
    rw [hb, hS]; exact hne.image _
  have h1 : gapSelT Q σ P (translateCC K a) = basePoint Q P (translateCC K a) +
      P *ᵥ σ (sliceCCP P (basePoint Q P (translateCC K a)) (translateCC K a) hne') := dif_pos hne'
  have h2 : gapSelT Q σ P K = basePoint Q P K + P *ᵥ σ (sliceCCP P (basePoint Q P K) K hne) :=
    dif_pos hne
  rw [h1, h2, sliceCCP_translate Q hPP K a hne hne', hσt, hb, mulVec_add, sub_mulVec, one_mulVec]
  abel

end Translate

section Interp

variable {P : Matrix (Fin m) (Fin m) ℝ}

/-- **Interpolation (P4).** -/
theorem interp (hPP : P * P = P) {K : CompactConvex m} {b : Fin m → ℝ} {β W : ℝ} (hβ : 0 < β)
    (hbV : (1 - P) *ᵥ b = b)
    (hdepth : ∀ y, InPlane (1 - P) b y → eucNorm (y - b) ≤ β →
      y ∈ (matImageCC (1 - P) K).carrier)
    (hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    {y : Fin m → ℝ} (hy : y ∈ K.carrier) :
    ∃ z' ∈ K.carrier, (1 - P) *ᵥ z' = b ∧ ∃ f, P *ᵥ f = f ∧
      z' - y = (b - (1 - P) *ᵥ y) + f ∧ eucNorm f ≤ eucNorm (b - (1 - P) *ᵥ y) * W / β := by
  set Pv : Matrix (Fin m) (Fin m) ℝ := 1 - P with hPv
  have hPvPv : Pv * Pv = Pv := compl_proj_idem hPP
  have hsplit : ∀ v, v = Pv *ᵥ v + P *ᵥ v := fun v => by
    rw [hPv, sub_mulVec, one_mulVec]; abel
  set d := b - Pv *ᵥ y with hd
  have hPvd : Pv *ᵥ d = d := by rw [hd, mulVec_sub, hbV, mulVec_mulVec, hPvPv]
  by_cases hd0 : eucNorm d = 0
  · have hd00 : d = 0 := eucNorm_eq_zero.mp hd0
    refine ⟨y, hy, ?_, 0, by rw [mulVec_zero], ?_, by rw [eucNorm_zero, hd0]; simp⟩
    · have := sub_eq_zero.mp hd00; exact this.symm
    · rw [sub_self, hd00, add_zero]
  have hnd : 0 < eucNorm d := lt_of_le_of_ne (eucNorm_nonneg d) (Ne.symm hd0)
  set u := b + (β / eucNorm d) • d with hu
  have huK : u ∈ (matImageCC Pv K).carrier := by
    apply hdepth
    · unfold InPlane; rw [hu, add_sub_cancel_left, mulVec_smul, hPvd]
    · rw [hu, add_sub_cancel_left, eucNorm_smul, abs_of_pos (div_pos hβ hnd),
        div_mul_cancel₀ _ hd0]
  obtain ⟨xu, hxuK, hxu0⟩ := huK
  have hxu : Pv *ᵥ xu = u := hxu0
  set lam := β / (eucNorm d + β) with hlam
  have hden : 0 < eucNorm d + β := by linarith
  have hlam0 : 0 < lam := div_pos hβ hden
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one hden]; linarith
  have hkey : (1 - lam) * (β / eucNorm d) = lam := by rw [hlam]; field_simp; ring
  have hkey2 : (1 - lam) * (1 + β / eucNorm d) = 1 := by rw [hlam]; field_simp
  refine ⟨lam • y + (1 - lam) • xu, K.convex hy hxuK hlam0.le (by linarith) (by ring), ?_,
    (1 - lam) • (P *ᵥ (xu - y)), ?_, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hxu, hu]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply]
    linear_combination (b i - (Pv *ᵥ y) i) * hkey
  · rw [mulVec_smul, mulVec_mulVec, hPP]
  · have e1 : lam • y + (1 - lam) • xu - y = (1 - lam) • (xu - y) := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (1 - lam) • (Pv *ᵥ (xu - y)) = d := by
      rw [mulVec_sub, hxu, hu]
      have : b + (β / eucNorm d) • d - Pv *ᵥ y = (1 + β / eucNorm d) • d := by
        rw [add_smul, one_smul, hd]; abel
      rw [this, smul_smul, hkey2, one_smul]
    rw [e1]
    conv_lhs => rw [hsplit (xu - y)]
    rw [smul_add, e2]
  · rw [eucNorm_smul, abs_of_nonneg (by linarith)]
    have hWx := hW xu hxuK y hy
    have hW0 : 0 ≤ W := le_trans (eucNorm_nonneg _) hWx
    calc (1 - lam) * eucNorm (P *ᵥ (xu - y)) ≤ (1 - lam) * W :=
          mul_le_mul_of_nonneg_left hWx (by linarith)
      _ = eucNorm d * W / (eucNorm d + β) := by rw [hlam]; field_simp
      _ ≤ eucNorm d * W / β :=
          div_le_div_of_nonneg_left (mul_nonneg hnd.le hW0) hβ (by linarith)

end Interp

section CaseB

variable {P P' : Matrix (Fin m) (Fin m) ℝ}

lemma inPlane_iff_compl (b x : Fin m → ℝ) :
    InPlane P b x ↔ (1 - P) *ᵥ x = (1 - P) *ᵥ b := by
  unfold InPlane
  rw [← sub_eq_zero (a := (1 - P) *ᵥ x), ← mulVec_sub, sub_mulVec, one_mulVec, sub_eq_zero,
    eq_comm]

lemma compl_sub_compl (v : Fin m → ℝ) :
    (1 - P) *ᵥ v - (1 - P') *ᵥ v = (P' - P) *ᵥ v := by
  rw [← sub_mulVec]; congr 1; abel

lemma eucNorm_sub_proj_comm (v : Fin m → ℝ) :
    eucNorm ((P - P') *ᵥ v) = eucNorm ((P' - P) *ᵥ v) := by
  rw [← neg_sub P' P, neg_mulVec, eucNorm_neg]

/-- The Case B base bound. -/
noncomputable def cbB (cq α θ δ W D e : ℝ) : ℝ := cq * ((α + 1) * δ) + α * δ + θ * (W + e * D)

/-- The first slice distance. -/
noncomputable def d1B (θ δ DS W' β Cb : ℝ) : ℝ := δ + θ * DS + (Cb + δ + θ * DS) * W' / β

/-- The second slice distance. -/
noncomputable def d2B (θ δ DS W β Cb d1 : ℝ) : ℝ :=
  δ + θ * (DS + d1) + θ * Cb + (δ + θ * (DS + d1) + Cb) * W / β

/-- Nonnegativity of the Case B pieces. -/
lemma cbB_nonneg {cq α θ δ W D e : ℝ} (hcq : 0 ≤ cq) (hδ : 0 ≤ δ) (hαδ : 0 ≤ α * δ)
    (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hD : 0 ≤ D) (he : 0 ≤ e) : 0 ≤ cbB cq α θ δ W D e := by
  unfold cbB
  have h1 : 0 ≤ (α + 1) * δ := by linarith [show (α + 1) * δ = α * δ + δ by ring]
  exact add_nonneg (add_nonneg (mul_nonneg hcq h1) hαδ) (mul_nonneg hθ (add_nonneg hW (mul_nonneg he hD)))

lemma d1B_nonneg {θ δ DS W' β Cb : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hDS : 0 ≤ DS) (hW' : 0 ≤ W')
    (hβ : 0 < β) (hCb : 0 ≤ Cb) : 0 ≤ d1B θ δ DS W' β Cb := by
  unfold d1B; positivity

lemma d2B_nonneg {θ δ DS W β Cb d1 : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hDS : 0 ≤ DS) (hW : 0 ≤ W)
    (hβ : 0 < β) (hCb : 0 ≤ Cb) (hd1 : 0 ≤ d1) : 0 ≤ d2B θ δ DS W β Cb d1 := by
  unfold d2B; positivity

lemma max_tail_le {a b c X Y : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    X + Y + c * max a b ≤ X + Y + c * (a + b) :=
  add_le_add_left (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg ha hb) hc) _

/-- **Theorem 10.4(ii), Case B, origin form, for a general tail** `σ`: translation-equivariant,
`C_σ`-Lipschitz on a translation-invariant class `Reg` containing both slices, with
`|σ(S)| ≤ c_n D'` when `S ⊆ B(0, D')` has diameter `≤ D'`. -/
theorem caseB_coreT (Q : RationalDesign m η) (hη : 0 ≤ η)
    (σ : CompactConvex m → Fin m → ℝ) (Reg : CompactConvex m → Prop) {Cσ cn : ℝ}
    (hReg : ∀ (S : CompactConvex m) (a : Fin m → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex m) (a : Fin m → ℝ), σ (translateCC S a) = σ S + a)
    (hσL : ∀ (S S' : CompactConvex m) (d : ℝ), Reg S → Reg S' → 0 ≤ d → EucHausdorffLe S S' d →
      eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex m, Reg S → ∀ D' : ℝ, 0 ≤ D' → (∀ z ∈ S.carrier, eucNorm z ≤ D') →
      EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    (hPs : Pᵀ = P) (hPP : P * P = P) (hP's : P'ᵀ = P') (hP'P' : P' * P' = P')
    {K L : CompactConvex m} {δ α θ W W' D DS β : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (h0K : (0 : Fin m → ℝ) ∈ K.carrier) (hb0 : basePoint Q P K = 0)
    (hneL : (sliceSet P' (basePoint Q P' L) L).Nonempty)
    (hα : ∀ x ∈ K.carrier, eucNorm ((P' - P) *ᵥ x) ≤ α * δ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ v, eucNorm ((P' - P) *ᵥ v) ≤ θ * eucNorm v)
    (hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, eucNorm (P' *ᵥ (x - y)) ≤ W')
    (hD : EucDiamLe K D)
    (hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, (1 - P') *ᵥ x = (1 - P') *ᵥ y →
      eucNorm (x - y) ≤ DS)
    (hβ : 0 < β)
    (hdK : ∀ y, InPlane (1 - P) 0 y → eucNorm (y - 0) ≤ β → y ∈ (matImageCC (1 - P) K).carrier)
    (hdL : ∀ y, InPlane (1 - P') (basePoint Q P' L) y → eucNorm (y - basePoint Q P' L) ≤ β →
      y ∈ (matImageCC (1 - P') L).carrier)
    (hRegK : ∀ h, Reg (sliceCCP P 0 K h)) (hRegL : Reg (sliceCCP P' (basePoint Q P' L) L hneL)) :
    eucNorm (gapSelT Q σ P K - gapSelT Q σ P' L) ≤
      cbB (steinerConst m + m * η) α θ δ W D (2 * m * η) +
        θ * (cn * DS) +
        Cσ *
          max (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))
           (d2B θ δ DS W β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η))
             (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))) := by
  obtain ⟨cq, hcq⟩ : ∃ c, c = steinerConst m + m * η := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ c, c = cbB cq α θ δ W D (2 * m * η) := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ c, c = d1B θ δ DS W' β Cb := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ c, c = d2B θ δ DS W β Cb d1 := ⟨_, rfl⟩
  rw [← hcq, ← hCb, ← hd1, ← hd2]
  have hcq0 : 0 ≤ cq := by
    rw [hcq]; exact add_nonneg (steinerConst_nonneg m) (mul_nonneg (Nat.cast_nonneg m) hη)
  have hPvs := compl_proj_symm hPs
  have hPvPv := compl_proj_idem hPP
  have hPv's := compl_proj_symm hP's
  have hPv'Pv' := compl_proj_idem hP'P'
  have nPv : ∀ v, eucNorm ((1 - P) *ᵥ v) ≤ eucNorm v := eucNorm_proj_le hPvs hPvPv
  have nPv' : ∀ v, eucNorm ((1 - P') *ᵥ v) ≤ eucNorm v := eucNorm_proj_le hPv's hPv'Pv'
  have nP' : ∀ v, eucNorm (P' *ᵥ v) ≤ eucNorm v := eucNorm_proj_le hP's hP'P'
  have nP : ∀ v, eucNorm (P *ᵥ v) ≤ eucNorm v := eucNorm_proj_le hPs hPP
  have cP : ∀ v, (1 - P) *ᵥ v = v - P *ᵥ v := fun v => by rw [sub_mulVec, one_mulVec]
  have cP' : ∀ v, (1 - P') *ᵥ v = v - P' *ᵥ v := fun v => by rw [sub_mulVec, one_mulVec]
  -- nonnegativity
  obtain ⟨l0, hl0⟩ := L.nonempty
  have hW0 : 0 ≤ W := le_trans (eucNorm_nonneg _) (hW 0 h0K 0 h0K)
  have hW'0 : 0 ≤ W' := le_trans (eucNorm_nonneg _) (hW' l0 hl0 l0 hl0)
  have hD0 : 0 ≤ D := le_trans (eucNorm_nonneg _) (hD 0 h0K 0 h0K)
  have hDS0 : 0 ≤ DS := le_trans (eucNorm_nonneg _) (hDS 0 h0K 0 h0K rfl)
  have hαδ : 0 ≤ α * δ := le_trans (eucNorm_nonneg _) (hα 0 h0K)
  -- Step 1: the base point of L
  set b' := basePoint Q P' L with hb'
  set J := matImageCC (1 - P) K with hJ
  set J' := matImageCC (1 - P') L with hJ'
  have hHJ : EucHausdorffLe J J' ((α + 1) * δ) := by
    have key : ∀ x ∈ K.carrier, ∀ y ∈ L.carrier, eucNorm (x - y) ≤ δ →
        eucNorm ((1 - P) *ᵥ x - (1 - P') *ᵥ y) ≤ (α + 1) * δ := by
      intro x hx y hy hxy
      have e : (1 - P) *ᵥ x - (1 - P') *ᵥ y = (P' - P) *ᵥ x + (1 - P') *ᵥ (x - y) := by
        rw [cP, cP', cP', sub_mulVec, mulVec_sub]; abel
      rw [e]
      have := eucNorm_add_le ((P' - P) *ᵥ x) ((1 - P') *ᵥ (x - y))
      linarith [hα x hx, nPv' (x - y)]
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := hH.1 x hx
      exact ⟨(1 - P') *ᵥ y, ⟨y, hy, rfl⟩, key x hx y hy hxy⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hH.2 y hy
      exact ⟨(1 - P) *ᵥ x, ⟨x, hx, rfl⟩, key x hx y hy hxy⟩
  have hqJ := Q.eval_lipschitz (by nlinarith) hη hHJ
  obtain ⟨y₀, hy₀K, hy₀⟩ := steinerPoint_mem J
  have hy₀' : (1 - P) *ᵥ y₀ = steinerPoint J := hy₀
  have hdiamJ : EucDiamLe J D := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm ((1 - P) *ᵥ x - (1 - P) *ᵥ y) ≤ D
    rw [← mulVec_sub]; exact le_trans (nPv _) (hD x hx y hy)
  have hquadJ := Q.eval_sub_steinerPoint_le J hD0 hdiamJ
  have hPvqJ : (1 - P) *ᵥ Q.eval J = 0 := by rw [← hb0]; rfl
  have hb'eq : b' = (1 - P') *ᵥ (Q.eval J' - Q.eval J) + (P - P') *ᵥ Q.eval J := by
    have h0 : b' = (1 - P') *ᵥ Q.eval J' := rfl
    have h1 : Q.eval J - P *ᵥ Q.eval J = 0 := by rw [← cP]; exact hPvqJ
    calc b' = (1 - P') *ᵥ Q.eval J' := h0
      _ = ((1 - P') *ᵥ Q.eval J' - (Q.eval J - P' *ᵥ Q.eval J)) +
            (P *ᵥ Q.eval J - P' *ᵥ Q.eval J) + (Q.eval J - P *ᵥ Q.eval J) := by abel
      _ = _ := by rw [h1, add_zero, ← cP' (Q.eval J), ← mulVec_sub, ← sub_mulVec]
  have hCb : eucNorm b' ≤ Cb := by
    have e3 : (P - P') *ᵥ Q.eval J = (P - P') *ᵥ y₀ - (P - P') *ᵥ (P *ᵥ y₀) +
        (P - P') *ᵥ (Q.eval J - steinerPoint J) := by
      rw [← mulVec_sub, ← mulVec_add, ← hy₀', cP]
      exact congrArg (fun v => (P - P') *ᵥ v) (by abel)
    have h1 : eucNorm ((1 - P') *ᵥ (Q.eval J' - Q.eval J)) ≤ cq * ((α + 1) * δ) := by
      refine le_trans (nPv' _) ?_
      rw [eucNorm_sub_rev, hcq]; exact hqJ
    have h2 : eucNorm ((P - P') *ᵥ y₀) ≤ α * δ := by
      rw [eucNorm_sub_proj_comm]; exact hα y₀ hy₀K
    have h3 : eucNorm ((P - P') *ᵥ (P *ᵥ y₀)) ≤ θ * W := by
      rw [eucNorm_sub_proj_comm]
      refine le_trans (hθ _) (mul_le_mul_of_nonneg_left ?_ hθ0)
      have := hW y₀ hy₀K 0 h0K; rwa [sub_zero] at this
    have h4 : eucNorm ((P - P') *ᵥ (Q.eval J - steinerPoint J)) ≤ θ * (2 * m * η * D) := by
      rw [eucNorm_sub_proj_comm]
      exact le_trans (hθ _) (mul_le_mul_of_nonneg_left hquadJ hθ0)
    rw [hb'eq, e3]
    have t1 := eucNorm_add_le ((1 - P') *ᵥ (Q.eval J' - Q.eval J))
      ((P - P') *ᵥ y₀ - (P - P') *ᵥ (P *ᵥ y₀) + (P - P') *ᵥ (Q.eval J - steinerPoint J))
    have t2 := eucNorm_add_le ((P - P') *ᵥ y₀ - (P - P') *ᵥ (P *ᵥ y₀))
      ((P - P') *ᵥ (Q.eval J - steinerPoint J))
    have t3 := eucNorm_sub_le ((P - P') *ᵥ y₀) ((P - P') *ᵥ (P *ᵥ y₀))
    have e4 : θ * (W + 2 * m * η * D) = θ * W + θ * (2 * m * η * D) := by ring
    rw [hCb, cbB, e4]
    linarith
  have hCb0 : 0 ≤ Cb := le_trans (eucNorm_nonneg _) hCb
  have hPvb' : (1 - P') *ᵥ b' = b' := by
    show (1 - P') *ᵥ ((1 - P') *ᵥ Q.eval J') = (1 - P') *ᵥ Q.eval J'
    rw [mulVec_mulVec, hPv'Pv']
  have hP'b' : P' *ᵥ b' = 0 := by
    have h := cP' b'; rw [hPvb'] at h; exact sub_eq_self.mp h.symm
  -- the slices
  have hneK : (sliceSet P 0 K).Nonempty := ⟨0, h0K, by unfold InPlane; simp⟩
  have hSK : ∀ z ∈ sliceSet P 0 K, (1 - P) *ᵥ z = 0 := by
    intro z hz
    rw [(inPlane_iff_compl (P := P) 0 z).mp hz.2, mulVec_zero]
  have hSL : ∀ z ∈ sliceSet P' b' L, (1 - P') *ᵥ z = b' := by
    intro z hz
    rw [(inPlane_iff_compl (P := P') b' z).mp hz.2, hPvb']
  have hzS : ∀ z ∈ sliceSet P 0 K, eucNorm z ≤ DS := by
    intro z hz
    have := hDS z hz.1 0 h0K (by rw [hSK z hz, mulVec_zero])
    rwa [sub_zero] at this
  have h00 : (0 : Fin m → ℝ) ∈ sliceSet P 0 K := ⟨h0K, by unfold InPlane; simp⟩
  -- direction 1
  have dir1 : ∀ z ∈ sliceSet P 0 K, ∃ z' ∈ sliceSet P' b' L, eucNorm (z' - (z + b')) ≤ d1 := by
    intro z hz
    obtain ⟨y, hyL, hzy⟩ := hH.1 z hz.1
    have hz0 : z - P *ᵥ z = 0 := by rw [← cP]; exact hSK z hz
    have hPv'z : eucNorm ((1 - P') *ᵥ z) ≤ θ * DS := by
      have e : (1 - P') *ᵥ z = (P - P') *ᵥ z := by
        calc (1 - P') *ᵥ z = (z - P *ᵥ z) + (P *ᵥ z - P' *ᵥ z) := by rw [cP']; abel
          _ = (P - P') *ᵥ z := by rw [hz0, zero_add, sub_mulVec]
      rw [e, eucNorm_sub_proj_comm]
      exact le_trans (hθ z) (mul_le_mul_of_nonneg_left (hzS z hz) hθ0)
    have hE1 : eucNorm (b' - (1 - P') *ᵥ y) ≤ Cb + δ + θ * DS := by
      have e : b' - (1 - P') *ᵥ y = b' - (1 - P') *ᵥ (y - z) - (1 - P') *ᵥ z := by
        rw [mulVec_sub]; abel
      rw [e]
      have h1 := eucNorm_sub_le (b' - (1 - P') *ᵥ (y - z)) ((1 - P') *ᵥ z)
      have h2 := eucNorm_sub_le b' ((1 - P') *ᵥ (y - z))
      have h3 := nPv' (y - z)
      rw [eucNorm_sub_rev] at hzy
      linarith
    obtain ⟨z', hz'L, hz'b, f, -, hz'y, hf⟩ := interp hP'P' hβ hPvb' hdL hW' hyL
    refine ⟨z', ⟨hz'L, (inPlane_iff_compl (P := P') b' z').mpr (by rw [hz'b, hPvb'])⟩, ?_⟩
    have h1 : z' = y + ((b' - (1 - P') *ᵥ y) + f) := by rw [← hz'y]; abel
    have e : z' - (z + b') = P' *ᵥ (y - z) - (1 - P') *ᵥ z + f := by
      rw [h1, cP' y, cP' z, mulVec_sub]; abel
    rw [e]
    have t1 := eucNorm_add_le (P' *ᵥ (y - z) - (1 - P') *ᵥ z) f
    have t2 := eucNorm_sub_le (P' *ᵥ (y - z)) ((1 - P') *ᵥ z)
    have t3 := nP' (y - z)
    have hf' : eucNorm f ≤ (Cb + δ + θ * DS) * W' / β := by
      refine le_trans hf ?_
      apply div_le_div_of_nonneg_right _ hβ.le
      exact mul_le_mul_of_nonneg_right hE1 hW'0
    rw [eucNorm_sub_rev] at hzy
    rw [hd1, d1B]
    linarith
  -- direction 2
  have hw : ∀ z' ∈ sliceSet P' b' L, eucNorm (z' - b') ≤ DS + d1 := by
    intro z' hz'
    obtain ⟨z'', hz'', hz''d⟩ := dir1 0 h00
    have h1 := hDS' z' hz'.1 z'' hz''.1 (by rw [hSL z' hz', hSL z'' hz''])
    have h2 := eucNorm_sub_le_trans z' z'' b'
    rw [zero_add] at hz''d
    linarith
  have dir2 : ∀ z' ∈ sliceSet P' b' L, ∃ x' ∈ sliceSet P 0 K, eucNorm (x' - (z' - b')) ≤ d2 := by
    intro z' hz'
    obtain ⟨x, hxK, hxz⟩ := hH.2 z' hz'.1
    have hPv'w : (1 - P') *ᵥ (z' - b') = 0 := by rw [mulVec_sub, hSL z' hz', hPvb', sub_self]
    have hPvw : eucNorm ((1 - P) *ᵥ (z' - b')) ≤ θ * (DS + d1) := by
      have e : (1 - P) *ᵥ (z' - b') = (P' - P) *ᵥ (z' - b') := by
        calc (1 - P) *ᵥ (z' - b') = ((z' - b') - P' *ᵥ (z' - b')) +
              (P' *ᵥ (z' - b') - P *ᵥ (z' - b')) := by rw [cP]; abel
          _ = (P' - P) *ᵥ (z' - b') := by rw [← cP', hPv'w, zero_add, sub_mulVec]
      rw [e]; exact le_trans (hθ _) (mul_le_mul_of_nonneg_left (hw z' hz') hθ0)
    have hPb' : eucNorm (P *ᵥ b') ≤ θ * Cb := by
      have e : P *ᵥ b' = (P - P') *ᵥ b' := by rw [sub_mulVec, hP'b', sub_zero]
      rw [e, eucNorm_sub_proj_comm]
      exact le_trans (hθ b') (mul_le_mul_of_nonneg_left hCb hθ0)
    have hE2 : eucNorm (0 - (1 - P) *ᵥ x) ≤ δ + θ * (DS + d1) + Cb := by
      rw [zero_sub, eucNorm_neg]
      have e : (1 - P) *ᵥ x = (1 - P) *ᵥ (x - z') + (1 - P) *ᵥ (z' - b') + (1 - P) *ᵥ b' := by
        rw [← mulVec_add, ← mulVec_add]
        exact congrArg (fun v => (1 - P) *ᵥ v) (by abel)
      rw [e]
      have t1 := eucNorm_add_le ((1 - P) *ᵥ (x - z') + (1 - P) *ᵥ (z' - b')) ((1 - P) *ᵥ b')
      have t2 := eucNorm_add_le ((1 - P) *ᵥ (x - z')) ((1 - P) *ᵥ (z' - b'))
      have t3 := nPv (x - z')
      have t4 := nPv b'
      linarith
    have hPv0 : (1 - P) *ᵥ (0 : Fin m → ℝ) = 0 := mulVec_zero _
    obtain ⟨x', hx'K, hx'b, f, -, hx'x, hf⟩ := interp hPP hβ hPv0 hdK hW hxK
    refine ⟨x', ⟨hx'K, (inPlane_iff_compl (P := P) 0 x').mpr (by rw [hx'b, hPv0])⟩, ?_⟩
    have h1 : x' = x + ((0 - (1 - P) *ᵥ x) + f) := by rw [← hx'x]; abel
    have e : x' - (z' - b') = P *ᵥ (x - z') - (1 - P) *ᵥ (z' - b') + P *ᵥ b' + f := by
      rw [h1, cP x, cP (z' - b'), mulVec_sub, mulVec_sub]; abel
    rw [e]
    have t1 := eucNorm_add_le (P *ᵥ (x - z') - (1 - P) *ᵥ (z' - b') + P *ᵥ b') f
    have t2 := eucNorm_add_le (P *ᵥ (x - z') - (1 - P) *ᵥ (z' - b')) (P *ᵥ b')
    have t3 := eucNorm_sub_le (P *ᵥ (x - z')) ((1 - P) *ᵥ (z' - b'))
    have t4 := nP (x - z')
    have hf' : eucNorm f ≤ (δ + θ * (DS + d1) + Cb) * W / β := by
      refine le_trans hf ?_
      apply div_le_div_of_nonneg_right _ hβ.le
      exact mul_le_mul_of_nonneg_right hE2 hW0
    rw [hd2, d2B]
    linarith
  -- Hausdorff closeness of the slices
  have hd10 : 0 ≤ d1 := by
    obtain ⟨_, _, h⟩ := dir1 0 h00
    exact le_trans (eucNorm_nonneg _) h
  have hd20 : 0 ≤ d2 := by
    obtain ⟨z', hz'⟩ := hneL
    obtain ⟨_, _, h⟩ := dir2 z' hz'
    exact le_trans (eucNorm_nonneg _) h
  set S := sliceCCP P 0 K hneK with hS
  set S' := sliceCCP P' b' L hneL with hS'
  have hHS : EucHausdorffLe (translateCC S b') S' (max d1 d2) := by
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', h⟩ := dir1 z hz
      exact ⟨z', hz', by rw [eucNorm_sub_rev]; exact h.trans (le_max_left _ _)⟩
    · intro z' hz'
      obtain ⟨x', hx', h⟩ := dir2 z' hz'
      refine ⟨x' + b', ⟨x', hx', rfl⟩, ?_⟩
      have : x' + b' - z' = x' - (z' - b') := by abel
      rw [this]; exact h.trans (le_max_right _ _)
  have hqS := hσL _ _ _ (hReg S b' (hRegK hneK)) hRegL (le_max_of_le_left hd10) hHS
  rw [hσt] at hqS
  -- assembly
  have hne0 : (sliceSet P (basePoint Q P K) K).Nonempty := by rw [hb0]; exact hneK
  have hSeq : sliceCCP P (basePoint Q P K) K hne0 = S :=
    CompactConvex.ext' (by show sliceSet P (basePoint Q P K) K = sliceSet P 0 K; rw [hb0])
  have hs : gapSelT Q σ P K = P *ᵥ σ S := by
    have h : gapSelT Q σ P K = basePoint Q P K + P *ᵥ σ (sliceCCP P (basePoint Q P K) K hne0) :=
      dif_pos hne0
    rw [h, hSeq, hb0, zero_add]
  have hs' : gapSelT Q σ P' L = b' + P' *ᵥ σ S' := dif_pos hneL
  have hdiamS : EucDiamLe S DS := fun x hx y hy =>
    hDS x hx.1 y hy.1 (by rw [hSK x hx, hSK y hy])
  have hqSn : eucNorm (σ S) ≤ cn * DS := hσn S (hRegK hneK) DS hDS0 hzS hdiamS
  set e₁ := σ S' - (σ S + b') with he₁
  have he₁n : eucNorm e₁ ≤ Cσ * max d1 d2 := by
    rw [he₁, eucNorm_sub_rev]; exact hqS
  have hq' : σ S' = σ S + b' + e₁ := by rw [he₁]; abel
  have hfinal : gapSelT Q σ P K - gapSelT Q σ P' L =
      -(b' + (P' - P) *ᵥ σ S + P' *ᵥ e₁) := by
    rw [hs, hs', hq', mulVec_add, mulVec_add, hP'b', sub_mulVec]; abel
  rw [hfinal, eucNorm_neg]
  have t1 := eucNorm_add_le (b' + (P' - P) *ᵥ σ S) (P' *ᵥ e₁)
  have t2 := eucNorm_add_le b' ((P' - P) *ᵥ σ S)
  have t3 := le_trans (hθ (σ S)) (mul_le_mul_of_nonneg_left hqSn hθ0)
  have t4 := nP' e₁
  linarith

/-- **Theorem 10.4(ii), Case B, origin form.** -/
theorem caseB_core (Q : RationalDesign m η) (hη : 0 ≤ η)
    (hPs : Pᵀ = P) (hPP : P * P = P) (hP's : P'ᵀ = P') (hP'P' : P' * P' = P')
    {K L : CompactConvex m} {δ α θ W W' D DS β : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (h0K : (0 : Fin m → ℝ) ∈ K.carrier) (hb0 : basePoint Q P K = 0)
    (hneL : (sliceSet P' (basePoint Q P' L) L).Nonempty)
    (hα : ∀ x ∈ K.carrier, eucNorm ((P' - P) *ᵥ x) ≤ α * δ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ v, eucNorm ((P' - P) *ᵥ v) ≤ θ * eucNorm v)
    (hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, eucNorm (P' *ᵥ (x - y)) ≤ W')
    (hD : EucDiamLe K D)
    (hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, (1 - P') *ᵥ x = (1 - P') *ᵥ y →
      eucNorm (x - y) ≤ DS)
    (hβ : 0 < β)
    (hdK : ∀ y, InPlane (1 - P) 0 y → eucNorm (y - 0) ≤ β → y ∈ (matImageCC (1 - P) K).carrier)
    (hdL : ∀ y, InPlane (1 - P') (basePoint Q P' L) y → eucNorm (y - basePoint Q P' L) ≤ β →
      y ∈ (matImageCC (1 - P') L).carrier) :
    eucNorm (gapSel Q P K - gapSel Q P' L) ≤
      cbB (steinerConst m + m * η) α θ δ W D (2 * m * η) +
        θ * ((1 + 2 * m * η) * DS) +
        (steinerConst m + m * η) *
          (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)) +
           d2B θ δ DS W β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η))
             (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))) := by
  rw [gapSel_eq_T, gapSel_eq_T]
  obtain ⟨l0, hl0⟩ := L.nonempty
  have hcq : 0 ≤ steinerConst m + m * η :=
    add_nonneg (steinerConst_nonneg m) (mul_nonneg (Nat.cast_nonneg m) hη)
  have hW0 : 0 ≤ W := le_trans (eucNorm_nonneg _) (hW 0 h0K 0 h0K)
  have hW'0 : 0 ≤ W' := le_trans (eucNorm_nonneg _) (hW' l0 hl0 l0 hl0)
  have hD0 : 0 ≤ D := le_trans (eucNorm_nonneg _) (hD 0 h0K 0 h0K)
  have hDS0 : 0 ≤ DS := le_trans (eucNorm_nonneg _) (hDS 0 h0K 0 h0K rfl)
  have hαδ : 0 ≤ α * δ := le_trans (eucNorm_nonneg _) (hα 0 h0K)
  have hCb := cbB_nonneg (e := 2 * m * η) hcq hδ hαδ hθ0 hW0 hD0 (by positivity)
  have hd1 := d1B_nonneg hθ0 hδ hDS0 hW'0 hβ hCb
  have hd2 := d2B_nonneg hθ0 hδ hDS0 hW0 hβ hCb hd1
  refine le_trans ?_ (max_tail_le hcq hd1 hd2)
  exact caseB_coreT Q hη Q.eval (fun _ => True) (Cσ := steinerConst m + m * η)
    (cn := 1 + 2 * m * η) (fun _ _ _ => trivial) Q.eval_translate
    (fun S S' d _ _ hd hH => Q.eval_lipschitz hd hη hH)
    (fun S _ D' hD' hz hdiam => by
      have h1 := Q.eval_sub_steinerPoint_le S hD' hdiam
      have h2 := hz _ (steinerPoint_mem S)
      have h3 := eucNorm_sub_le_trans (Q.eval S) (steinerPoint S) 0
      rw [sub_zero, sub_zero] at h3
      nlinarith)
    hPs hPP hP's hP'P' hδ hH h0K hb0 hneL hα hθ0 hθ hW hW' hD hDS hDS' hβ hdK hdL
    (fun _ => trivial) trivial

lemma basePoint_fix (Q : RationalDesign m η) (hPP : P * P = P) (K : CompactConvex m) :
    (1 - P) *ᵥ basePoint Q P K = basePoint Q P K := by
  unfold basePoint; rw [mulVec_mulVec, compl_proj_idem hPP]

lemma hausdorff_translate {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (a : Fin m → ℝ) : EucHausdorffLe (translateCC K a) (translateCC L a) δ := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h⟩ := hH.1 x hx
    exact ⟨y + a, ⟨y, hy, rfl⟩, by rw [add_sub_add_right_eq_sub]; exact h⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hH.2 y hy
    exact ⟨x + a, ⟨x, hx, rfl⟩, by rw [add_sub_add_right_eq_sub]; exact h⟩

/-- **Theorem 10.4(ii), Case B, for a general tail**, with no normalization of the origin. -/
theorem caseB_generalT (Q : RationalDesign m η) (hη : 0 ≤ η)
    (σ : CompactConvex m → Fin m → ℝ) (Reg : CompactConvex m → Prop) {Cσ cn : ℝ}
    (hReg : ∀ (S : CompactConvex m) (a : Fin m → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex m) (a : Fin m → ℝ), σ (translateCC S a) = σ S + a)
    (hσL : ∀ (S S' : CompactConvex m) (d : ℝ), Reg S → Reg S' → 0 ≤ d → EucHausdorffLe S S' d →
      eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex m, Reg S → ∀ D' : ℝ, 0 ≤ D' → (∀ z ∈ S.carrier, eucNorm z ≤ D') →
      EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    (hPs : Pᵀ = P) (hPP : P * P = P) (hP's : P'ᵀ = P') (hP'P' : P' * P' = P')
    {K L : CompactConvex m} {δ α θ W W' D DS β : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hneK : (sliceSet P (basePoint Q P K) K).Nonempty)
    (hneL : (sliceSet P' (basePoint Q P' L) L).Nonempty)
    (hα : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm ((P' - P) *ᵥ (x - y)) ≤ α * δ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ v, eucNorm ((P' - P) *ᵥ v) ≤ θ * eucNorm v)
    (hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, eucNorm (P' *ᵥ (x - y)) ≤ W')
    (hD : EucDiamLe K D)
    (hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, (1 - P') *ᵥ x = (1 - P') *ᵥ y →
      eucNorm (x - y) ≤ DS)
    (hβ : 0 < β)
    (hdK : ∀ y, InPlane (1 - P) (basePoint Q P K) y → eucNorm (y - basePoint Q P K) ≤ β →
      y ∈ (matImageCC (1 - P) K).carrier)
    (hdL : ∀ y, InPlane (1 - P') (basePoint Q P' L) y → eucNorm (y - basePoint Q P' L) ≤ β →
      y ∈ (matImageCC (1 - P') L).carrier)
    (hRegK : ∀ h, Reg (sliceCCP P (basePoint Q P K) K h))
    (hRegL : ∀ h, Reg (sliceCCP P' (basePoint Q P' L) L h)) :
    eucNorm (gapSelT Q σ P K - gapSelT Q σ P' L) ≤
      cbB (steinerConst m + m * η) α θ δ W D (2 * m * η) +
        θ * (cn * DS) +
        Cσ *
          max (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))
           (d2B θ δ DS W β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η))
             (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))) := by
  have hneK' := hneK
  obtain ⟨z₀, hz₀K, hz₀⟩ := hneK
  set a := -z₀ with ha
  set K₀ := translateCC K a with hK₀
  set L₀ := translateCC L a with hL₀
  set bK := basePoint Q P K with hbK
  set bL := basePoint Q P' L with hbL
  have hfixK := basePoint_fix Q hPP K
  have hfixL := basePoint_fix Q hP'P' L
  have hz₀b : (1 - P) *ᵥ z₀ = bK := by
    rw [(inPlane_iff_compl (P := P) bK z₀).mp hz₀, hfixK]
  have hb0 : basePoint Q P K₀ = 0 := by
    rw [hK₀, basePoint_translate Q hPP, ha, mulVec_neg, hz₀b, ← hbK, add_neg_cancel]
  have h0K : (0 : Fin m → ℝ) ∈ K₀.carrier :=
    ⟨z₀, hz₀K, by show z₀ + a = 0; rw [ha, add_neg_cancel]⟩
  have hbL₀ : basePoint Q P' L₀ = bL + (1 - P') *ᵥ a := basePoint_translate Q hP'P' L a
  have hneL₀ : (sliceSet P' (basePoint Q P' L₀) L₀).Nonempty := by
    rw [hbL₀, hL₀, sliceSet_translate hP'P']; exact hneL.image _
  have hcancel : ∀ x y : Fin m → ℝ, x + a - (y + a) = x - y := fun x y => by abel
  have hRegK₀ : ∀ h, Reg (sliceCCP P 0 K₀ h) := by
    intro h
    have hb0' : (0 : Fin m → ℝ) = bK + (1 - P) *ᵥ a := by
      rw [← hb0, hK₀, basePoint_translate Q hPP]
    have e : sliceCCP P 0 K₀ h = translateCC (sliceCCP P bK K hneK') a := by
      apply CompactConvex.ext'
      show sliceSet P 0 (translateCC K a) = _
      rw [hb0', sliceSet_translate hPP bK K a]; rfl
    rw [e]; exact hReg _ a (hRegK hneK')
  have hRegL₀ : Reg (sliceCCP P' (basePoint Q P' L₀) L₀ hneL₀) := by
    rw [sliceCCP_translate Q hP'P' L a hneL hneL₀]
    exact hReg _ a (hRegL hneL)
  have h := caseB_coreT (α := α) (θ := θ) (W := W) (W' := W') (D := D) (DS := DS) (β := β)
    Q hη σ Reg hReg hσt hσL hσn hPs hPP hP's hP'P' hδ (hausdorff_translate hH a) h0K hb0 hneL₀
    (by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have := hα x hx z₀ hz₀K
      rwa [ha, ← sub_eq_add_neg])
    hθ0 hθ
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; dsimp only; rw [hcancel]; exact hW x hx y hy)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; dsimp only; rw [hcancel]; exact hW' x hx y hy)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; dsimp only; rw [hcancel]; exact hD x hx y hy)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      dsimp only at hxy ⊢
      rw [hcancel]
      exact hDS x hx y hy (by rw [mulVec_add, mulVec_add] at hxy; exact add_right_cancel hxy))
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      dsimp only at hxy ⊢
      rw [hcancel]
      exact hDS' x hx y hy (by rw [mulVec_add, mulVec_add] at hxy; exact add_right_cancel hxy))
    hβ
    (by
      intro y hy hyn
      have hy' : (1 - P) *ᵥ y = y := by
        have := hy; unfold InPlane at this; rwa [sub_zero] at this
      obtain ⟨x, hx, hxe⟩ := hdK (y + bK) (by unfold InPlane; rw [add_sub_cancel_right, hy'])
        (by rw [add_sub_cancel_right]; rwa [sub_zero] at hyn)
      refine ⟨x + a, ⟨x, hx, rfl⟩, ?_⟩
      show (1 - P) *ᵥ (x + a) = y
      have hxe' : (1 - P) *ᵥ x = y + bK := hxe
      rw [mulVec_add, hxe', ha, mulVec_neg, hz₀b]; abel)
    (by
      intro y hy hyn
      rw [hbL₀] at hy hyn
      set y' := y - (1 - P') *ᵥ a with hy'
      have e : y' - bL = y - (bL + (1 - P') *ᵥ a) := by rw [hy']; abel
      obtain ⟨x, hx, hxe⟩ := hdL y' (by unfold InPlane at hy ⊢; rw [e, hy])
        (by rw [e]; exact hyn)
      refine ⟨x + a, ⟨x, hx, rfl⟩, ?_⟩
      show (1 - P') *ᵥ (x + a) = y
      have hxe' : (1 - P') *ᵥ x = y' := hxe
      rw [mulVec_add, hxe', hy']; abel)
    hRegK₀ hRegL₀
  have hsK := gapSelT_translate Q σ hσt hPP K a ⟨z₀, hz₀K, hz₀⟩
  have hsL := gapSelT_translate Q σ hσt hP'P' L a hneL
  rw [hsK, hsL, add_sub_add_right_eq_sub] at h
  exact h

/-- **Theorem 10.4(ii), Case B**, with no normalization of the origin. -/
theorem caseB_general (Q : RationalDesign m η) (hη : 0 ≤ η)
    (hPs : Pᵀ = P) (hPP : P * P = P) (hP's : P'ᵀ = P') (hP'P' : P' * P' = P')
    {K L : CompactConvex m} {δ α θ W W' D DS β : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hneK : (sliceSet P (basePoint Q P K) K).Nonempty)
    (hneL : (sliceSet P' (basePoint Q P' L) L).Nonempty)
    (hα : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm ((P' - P) *ᵥ (x - y)) ≤ α * δ)
    (hθ0 : 0 ≤ θ) (hθ : ∀ v, eucNorm ((P' - P) *ᵥ v) ≤ θ * eucNorm v)
    (hW : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hW' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, eucNorm (P' *ᵥ (x - y)) ≤ W')
    (hD : EucDiamLe K D)
    (hDS : ∀ x ∈ K.carrier, ∀ y ∈ K.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hDS' : ∀ x ∈ L.carrier, ∀ y ∈ L.carrier, (1 - P') *ᵥ x = (1 - P') *ᵥ y →
      eucNorm (x - y) ≤ DS)
    (hβ : 0 < β)
    (hdK : ∀ y, InPlane (1 - P) (basePoint Q P K) y → eucNorm (y - basePoint Q P K) ≤ β →
      y ∈ (matImageCC (1 - P) K).carrier)
    (hdL : ∀ y, InPlane (1 - P') (basePoint Q P' L) y → eucNorm (y - basePoint Q P' L) ≤ β →
      y ∈ (matImageCC (1 - P') L).carrier) :
    eucNorm (gapSel Q P K - gapSel Q P' L) ≤
      cbB (steinerConst m + m * η) α θ δ W D (2 * m * η) +
        θ * ((1 + 2 * m * η) * DS) +
        (steinerConst m + m * η) *
          (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)) +
           d2B θ δ DS W β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η))
             (d1B θ δ DS W' β (cbB (steinerConst m + m * η) α θ δ W D (2 * m * η)))) := by
  rw [gapSel_eq_T, gapSel_eq_T]
  obtain ⟨z₀, hz₀K, -⟩ := id hneK
  obtain ⟨l0, hl0⟩ := L.nonempty
  have hcq : 0 ≤ steinerConst m + m * η :=
    add_nonneg (steinerConst_nonneg m) (mul_nonneg (Nat.cast_nonneg m) hη)
  have hW0 : 0 ≤ W := le_trans (eucNorm_nonneg _) (hW z₀ hz₀K z₀ hz₀K)
  have hW'0 : 0 ≤ W' := le_trans (eucNorm_nonneg _) (hW' l0 hl0 l0 hl0)
  have hD0 : 0 ≤ D := le_trans (eucNorm_nonneg _) (hD z₀ hz₀K z₀ hz₀K)
  have hDS0 : 0 ≤ DS := le_trans (eucNorm_nonneg _) (hDS z₀ hz₀K z₀ hz₀K rfl)
  have hαδ : 0 ≤ α * δ := le_trans (eucNorm_nonneg _) (hα z₀ hz₀K z₀ hz₀K)
  have hCb := cbB_nonneg (e := 2 * m * η) hcq hδ hαδ hθ0 hW0 hD0 (by positivity)
  have hd1 := d1B_nonneg hθ0 hδ hDS0 hW'0 hβ hCb
  have hd2 := d2B_nonneg hθ0 hδ hDS0 hW0 hβ hCb hd1
  refine le_trans ?_ (max_tail_le hcq hd1 hd2)
  exact caseB_generalT Q hη Q.eval (fun _ => True) (Cσ := steinerConst m + m * η)
    (cn := 1 + 2 * m * η) (fun _ _ _ => trivial) Q.eval_translate
    (fun S S' d _ _ hd hH => Q.eval_lipschitz hd hη hH)
    (fun S _ D' hD' hz hdiam => by
      have h1 := Q.eval_sub_steinerPoint_le S hD' hdiam
      have h2 := hz _ (steinerPoint_mem S)
      have h3 := eucNorm_sub_le_trans (Q.eval S) (steinerPoint S) 0
      rw [sub_zero, sub_zero] at h3
      nlinarith)
    hPs hPP hP's hP'P' hδ hH hneK hneL hα hθ0 hθ hW hW' hD hDS hDS' hβ hdK hdL
    (fun _ => trivial) (fun _ => trivial)

end CaseB

section CaseA

/-- **Steiner point of a flattened body.** If `x - P_E x - c₀` is within `R` of `0` on `J` and
`P_E c₀ = 0`, then `|st(P_E J) - P_E st(J)| ≤ c_m R`. -/
theorem steiner_flat {PE : Matrix (Fin m) (Fin m) ℝ} (hPs : PEᵀ = PE) (hPP : PE * PE = PE)
    {J : CompactConvex m} {c₀ : Fin m → ℝ} {R : ℝ} (hR : 0 ≤ R) (hc₀ : PE *ᵥ c₀ = 0)
    (hJ : ∀ x ∈ J.carrier, eucNorm (x - PE *ᵥ x - c₀) ≤ R) :
    eucNorm (steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J) ≤ steinerConst m * R := by
  set J₀ := translateCC (matImageCC PE J) c₀ with hJ₀
  have hH : EucHausdorffLe J J₀ R := by
    constructor
    · intro x hx
      exact ⟨PE *ᵥ x + c₀, ⟨PE *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩, by
        rw [show x - (PE *ᵥ x + c₀) = x - PE *ᵥ x - c₀ by abel]; exact hJ x hx⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by
        show eucNorm (x - (PE *ᵥ x + c₀)) ≤ R
        rw [show x - (PE *ᵥ x + c₀) = x - PE *ᵥ x - c₀ by abel]; exact hJ x hx⟩
  have hlip := steinerPoint_lipschitz hR hH
  rw [hJ₀, steinerPoint_translate] at hlip
  obtain ⟨y, -, hy⟩ := steinerPoint_mem (matImageCC PE J)
  have hfix : PE *ᵥ steinerPoint (matImageCC PE J) = steinerPoint (matImageCC PE J) := by
    have hy' : PE *ᵥ y = steinerPoint (matImageCC PE J) := hy
    rw [← hy', mulVec_mulVec, hPP]
  have e : steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J =
      PE *ᵥ (steinerPoint (matImageCC PE J) + c₀ - steinerPoint J) := by
    rw [mulVec_sub, mulVec_add, hfix, hc₀, add_zero]
  rw [e]
  refine le_trans (eucNorm_proj_le hPs hPP _) ?_
  rw [eucNorm_sub_rev]; exact hlip

/-- **Anisotropic projection discrepancy** (replaces Lemma B.1). -/
theorem steiner_proj_aniso (Pv PE : Matrix (Fin m) (Fin m) ℝ) {J : CompactConvex m}
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ J.carrier) {a : ℝ}
    (ha : ∀ x ∈ J.carrier, eucNorm ((Pv - PE) *ᵥ (x - x₀)) ≤ a) :
    eucNorm (steinerPoint (matImageCC Pv J) - Pv *ᵥ steinerPoint J) ≤
      eucNorm (steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J) +
        (steinerConst m + 1) * a := by
  have ha0 : 0 ≤ a := le_trans (eucNorm_nonneg _) (ha x₀ hx₀)
  set v := (Pv - PE) *ᵥ x₀ with hv
  have hH : EucHausdorffLe (matImageCC Pv J) (translateCC (matImageCC PE J) v) a := by
    have key : ∀ x ∈ J.carrier, eucNorm (Pv *ᵥ x - (PE *ᵥ x + v)) ≤ a := by
      intro x hx
      have e : Pv *ᵥ x - (PE *ᵥ x + v) = (Pv - PE) *ᵥ (x - x₀) := by
        rw [hv, sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub]; abel
      rw [e]; exact ha x hx
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨PE *ᵥ x + v, ⟨PE *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩, key x hx⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Pv *ᵥ x, ⟨x, hx, rfl⟩, key x hx⟩
  have hlip := steinerPoint_lipschitz ha0 hH
  rw [steinerPoint_translate] at hlip
  have hst := ha _ (steinerPoint_mem J)
  have e : steinerPoint (matImageCC Pv J) - Pv *ᵥ steinerPoint J =
      (steinerPoint (matImageCC Pv J) - (steinerPoint (matImageCC PE J) + v)) +
        (steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J) -
        (Pv - PE) *ᵥ (steinerPoint J - x₀) := by
    rw [hv, mulVec_sub, sub_mulVec, sub_mulVec]; abel
  rw [e]
  have t1 := eucNorm_sub_le ((steinerPoint (matImageCC Pv J) -
      (steinerPoint (matImageCC PE J) + v)) +
        (steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J))
    ((Pv - PE) *ᵥ (steinerPoint J - x₀))
  have t2 := eucNorm_add_le (steinerPoint (matImageCC Pv J) -
      (steinerPoint (matImageCC PE J) + v))
    (steinerPoint (matImageCC PE J) - PE *ᵥ steinerPoint J)
  nlinarith

variable {P : Matrix (Fin m) (Fin m) ℝ}

/-- **Steiner proximity of the step, for a general tail** with `|σ(S) - st(S)| ≤ c_p diam(S)`
on a class `Reg` containing the slice. -/
theorem gapSelT_steiner_prox (Q : RationalDesign m η) (σ : CompactConvex m → Fin m → ℝ)
    (Reg : CompactConvex m → Prop) {cp : ℝ}
    (hσp : ∀ S : CompactConvex m, Reg S → ∀ D' : ℝ, 0 ≤ D' → EucDiamLe S D' →
      eucNorm (σ S - steinerPoint S) ≤ cp * D')
    (hPs : Pᵀ = P) (hPP : P * P = P)
    {J : CompactConvex m} {D DS W ε₀ : ℝ} (hD : EucDiamLe J D)
    (hne : (sliceSet P (basePoint Q P J) J).Nonempty)
    (hRegJ : Reg (sliceCCP P (basePoint Q P J) J hne))
    (hDS : ∀ x ∈ J.carrier, ∀ y ∈ J.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hW : ∀ x ∈ J.carrier, ∀ y ∈ J.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hε₀ : eucNorm (steinerPoint (matImageCC (1 - P) J) - (1 - P) *ᵥ steinerPoint J) ≤ ε₀) :
    eucNorm (gapSelT Q σ P J - steinerPoint J) ≤ 2 * m * η * D + ε₀ + cp * DS + W := by
  have hPvs := compl_proj_symm hPs
  have hPvPv := compl_proj_idem hPP
  have hPPv := proj_mul_compl hPP
  have hPvP : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hPP, sub_self]
  obtain ⟨x0, hx0⟩ := J.nonempty
  have hD0 : 0 ≤ D := le_trans (eucNorm_nonneg _) (hD x0 hx0 x0 hx0)
  have hDS0 : 0 ≤ DS := le_trans (eucNorm_nonneg _) (hDS x0 hx0 x0 hx0 rfl)
  set b := basePoint Q P J with hb
  set JV := matImageCC (1 - P) J with hJV
  set S := sliceCCP P b J hne with hS
  have hs : gapSelT Q σ P J = b + P *ᵥ σ S := dif_pos hne
  have hPb : P *ᵥ b = 0 := by
    rw [hb, basePoint, mulVec_mulVec, hPPv, zero_mulVec]
  have hPvb : (1 - P) *ᵥ b = b := by rw [hb, basePoint, mulVec_mulVec, hPvPv]
  have hsplit : ∀ v, v = (1 - P) *ᵥ v + P *ᵥ v := fun v => by
    rw [sub_mulVec, one_mulVec]; abel
  -- V part
  have hdiamJV : EucDiamLe JV D := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    show eucNorm ((1 - P) *ᵥ x - (1 - P) *ᵥ y) ≤ D
    rw [← mulVec_sub]; exact le_trans (eucNorm_proj_le hPvs hPvPv _) (hD x hx y hy)
  have hq1 := Q.eval_sub_steinerPoint_le JV hD0 hdiamJV
  obtain ⟨y1, -, hy1⟩ := steinerPoint_mem JV
  have hfixV : (1 - P) *ᵥ steinerPoint JV = steinerPoint JV := by
    have hy1' : (1 - P) *ᵥ y1 = steinerPoint JV := hy1
    rw [← hy1', mulVec_mulVec, hPvPv]
  have hV : (1 - P) *ᵥ (gapSelT Q σ P J - steinerPoint J) =
      (1 - P) *ᵥ (Q.eval JV - steinerPoint JV) +
        (steinerPoint JV - (1 - P) *ᵥ steinerPoint J) := by
    rw [hs, mulVec_sub, mulVec_add, hPvb, mulVec_mulVec, hPvP, zero_mulVec, add_zero,
      mulVec_sub, hfixV]
    show (1 - P) *ᵥ Q.eval JV - (1 - P) *ᵥ steinerPoint J = _
    abel
  have hVn : eucNorm ((1 - P) *ᵥ (gapSelT Q σ P J - steinerPoint J)) ≤ 2 * m * η * D + ε₀ := by
    rw [hV]
    have t1 := eucNorm_add_le ((1 - P) *ᵥ (Q.eval JV - steinerPoint JV))
      (steinerPoint JV - (1 - P) *ᵥ steinerPoint J)
    have t2 := eucNorm_proj_le hPvs hPvPv (Q.eval JV - steinerPoint JV)
    linarith
  -- F part
  have hdiamS : EucDiamLe S DS := by
    intro x hx y hy
    apply hDS x hx.1 y hy.1
    rw [(inPlane_iff_compl (P := P) b x).mp hx.2, (inPlane_iff_compl (P := P) b y).mp hy.2]
  have hq2 := hσp S hRegJ DS hDS0 hdiamS
  have hstS := steinerPoint_mem S
  have hF : P *ᵥ (gapSelT Q σ P J - steinerPoint J) =
      P *ᵥ (σ S - steinerPoint S) + P *ᵥ (steinerPoint S - steinerPoint J) := by
    rw [hs, ← mulVec_add, mulVec_sub, mulVec_add, hPb, zero_add, mulVec_mulVec, hPP, ← mulVec_sub]
    exact congrArg (fun v => P *ᵥ v) (by abel)
  have hFn : eucNorm (P *ᵥ (gapSelT Q σ P J - steinerPoint J)) ≤ cp * DS + W := by
    rw [hF]
    have t1 := eucNorm_add_le (P *ᵥ (σ S - steinerPoint S))
      (P *ᵥ (steinerPoint S - steinerPoint J))
    have t2 := eucNorm_proj_le hPs hPP (σ S - steinerPoint S)
    have t3 := hW _ hstS.1 _ (steinerPoint_mem J)
    linarith
  have t := eucNorm_add_le ((1 - P) *ᵥ (gapSelT Q σ P J - steinerPoint J))
    (P *ᵥ (gapSelT Q σ P J - steinerPoint J))
  rw [← hsplit] at t
  linarith

/-- **Steiner proximity of the selector.** -/
theorem gapSel_steiner_prox (Q : RationalDesign m η) (hPs : Pᵀ = P) (hPP : P * P = P)
    {J : CompactConvex m} {D DS W ε₀ : ℝ} (hD : EucDiamLe J D)
    (hne : (sliceSet P (basePoint Q P J) J).Nonempty)
    (hDS : ∀ x ∈ J.carrier, ∀ y ∈ J.carrier, (1 - P) *ᵥ x = (1 - P) *ᵥ y → eucNorm (x - y) ≤ DS)
    (hW : ∀ x ∈ J.carrier, ∀ y ∈ J.carrier, eucNorm (P *ᵥ (x - y)) ≤ W)
    (hε₀ : eucNorm (steinerPoint (matImageCC (1 - P) J) - (1 - P) *ᵥ steinerPoint J) ≤ ε₀) :
    eucNorm (gapSel Q P J - steinerPoint J) ≤ 2 * m * η * D + ε₀ + 2 * m * η * DS + W := by
  rw [gapSel_eq_T]
  exact gapSelT_steiner_prox Q Q.eval (fun _ => True) (cp := 2 * m * η)
    (fun S _ D' hD' hdiam => Q.eval_sub_steinerPoint_le S hD' hdiam) hPs hPP hD hne trivial hDS hW hε₀

/-- **Theorem 10.4(ii), Case A.** Steiner proximity on both sides and the Steiner point's
Lipschitz constant. -/
theorem caseA {P P' : Matrix (Fin m) (Fin m) ℝ} (Q : RationalDesign m η) {K L : CompactConvex m}
    {δ εK εL : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hK : eucNorm (gapSel Q P K - steinerPoint K) ≤ εK)
    (hL : eucNorm (gapSel Q P' L - steinerPoint L) ≤ εL) :
    eucNorm (gapSel Q P K - gapSel Q P' L) ≤ εK + steinerConst m * δ + εL := by
  have h := steinerPoint_lipschitz hδ hH
  have e : gapSel Q P K - gapSel Q P' L = (gapSel Q P K - steinerPoint K) +
      (steinerPoint K - steinerPoint L) - (gapSel Q P' L - steinerPoint L) := by abel
  rw [e]
  have t1 := eucNorm_sub_le ((gapSel Q P K - steinerPoint K) + (steinerPoint K - steinerPoint L))
    (gapSel Q P' L - steinerPoint L)
  have t2 := eucNorm_add_le (gapSel Q P K - steinerPoint K) (steinerPoint K - steinerPoint L)
  linarith

/-- **Theorem 10.4(ii), Case A, for the step with a general tail.** -/
theorem caseAT {P P' : Matrix (Fin m) (Fin m) ℝ} (Q : RationalDesign m η)
    (σ : CompactConvex m → Fin m → ℝ) {K L : CompactConvex m}
    {δ εK εL : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hK : eucNorm (gapSelT Q σ P K - steinerPoint K) ≤ εK)
    (hL : eucNorm (gapSelT Q σ P' L - steinerPoint L) ≤ εL) :
    eucNorm (gapSelT Q σ P K - gapSelT Q σ P' L) ≤ εK + steinerConst m * δ + εL := by
  have h := steinerPoint_lipschitz hδ hH
  have e : gapSelT Q σ P K - gapSelT Q σ P' L = (gapSelT Q σ P K - steinerPoint K) +
      (steinerPoint K - steinerPoint L) - (gapSelT Q σ P' L - steinerPoint L) := by abel
  rw [e]
  have t1 := eucNorm_sub_le ((gapSelT Q σ P K - steinerPoint K) + (steinerPoint K - steinerPoint L))
    (gapSelT Q σ P' L - steinerPoint L)
  have t2 := eucNorm_add_le (gapSelT Q σ P K - steinerPoint K) (steinerPoint K - steinerPoint L)
  linarith

end CaseA

section MemberTail

/-! A tail that selects a point of its body (`σ(S) ∈ S`) has `c_n = 1` and `c_p = 1`. -/

lemma member_tail_norm {σ : CompactConvex m → Fin m → ℝ} {S : CompactConvex m}
    (hm : σ S ∈ S.carrier) {D' : ℝ} (hz : ∀ z ∈ S.carrier, eucNorm z ≤ D') :
    eucNorm (σ S) ≤ 1 * D' := by
  rw [one_mul]; exact hz _ hm

lemma member_tail_prox {σ : CompactConvex m → Fin m → ℝ} {S : CompactConvex m}
    (hm : σ S ∈ S.carrier) {D' : ℝ} (hdiam : EucDiamLe S D') :
    eucNorm (σ S - steinerPoint S) ≤ 1 * D' := by
  rw [one_mul]; exact hdiam _ hm _ (steinerPoint_mem S)

end MemberTail

end GapSelectorLipschitz
end DefinableSelector
