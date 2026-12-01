import DefinableSelector.GapSelectorDesign

/-!
# DefinableSelector.GapSelectorTheorem

**Theorem 10.4(ii)** for the selector `designSel` on a general-position regime `GapRegime`.

A body `J` is in the regime when, for some orthogonal `A`, the rotated body satisfies the frame
hypotheses at the selector's own scale `t(J) = c ρ_k(J)` with `R_F ≤ κ ρ`, the base width is
attained up to the factor `1` (`w(e_min) ≤ 2ρ`), `J` lies in a ball of radius `Θ t(J)` about one of
its points, and the selector's slice is nonempty, its base has depth `β₀ ρ_k(J)` and `s(J) ∈ J`
(the conclusions of Theorem 10.4(i), `gapSel_mem_frame`).

The main theorem `designSel_lipschitz` gives `|s(K) - s(L)| ≤ C d_H(K, L)` with an explicit `C`
depending only on the parameters, by the case split of the program note:
* Case B (`δ ≤ κ ρ_K`, or `δ ≤ κ ρ_L` after relabelling): translate both bodies by a point of `K`,
  transfer `K`'s frame to `L` (`frameHyp_transfer`) and apply `caseB_design`;
* Case A (`δ > κ max(ρ_K, ρ_L)`): Steiner proximity on each body (`prox_design`, `proxB_le`).
-/

open Set Finset Matrix

namespace DefinableSelector
namespace GapSelectorTheorem

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign ConeFramePair DesignFrame DesignChange RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorFrame GapSelectorLipschitz GapFrameBounds
  GapFrameLipschitz SelectorScale GapSelectorDesign IntrinsicWidths

variable {k n : ℕ}

section Translate

variable {m : ℕ}

lemma rotCC_translate {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A) (J : CompactConvex m)
    (a : Fin m → ℝ) : rotCC A hA (translateCC J a) = translateCC (rotCC A hA J) (A *ᵥ a) := by
  apply CompactConvex.ext'
  ext p; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨A *ᵥ x, ⟨x, hx, rfl⟩, by
      show A *ᵥ x + A *ᵥ a = (orthEquiv A hA) (x + a)
      rw [orthEquiv_apply, mulVec_add]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x + a, ⟨x, hx, rfl⟩, by
      show (orthEquiv A hA) (x + a) = (orthEquiv A hA) x + A *ᵥ a
      rw [orthEquiv_apply, orthEquiv_apply, mulVec_add]⟩

lemma ewid_translateCC (J : CompactConvex (k + n)) (b : Fin (k + n) → ℝ) (v : Fin k → ℝ) :
    ewid (translateCC J b) v = ewid J v := by
  unfold ewid; rw [cw_translateCC]

lemma refMass_translateCC (J : CompactConvex (k + n)) (b : Fin (k + n) → ℝ) (t : ℝ) :
    refMass (translateCC J b) t = refMass J t := by
  unfold refMass refWeight; simp only [ewid_translateCC]

lemma thinF_translate {J : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (h : ThinF J aF RF) (b : Fin (k + n) → ℝ) : ThinF (translateCC J b) (aF + fP b) RF := by
  rintro _ ⟨x, hx, rfl⟩
  have e : fP (x + b) - (aF + fP b) = fP x - aF := by
    rw [show fP (x + b) = fP x + fP b from rfl]; abel
  rw [e]; exact h x hx

lemma frameHyp_translate {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {J : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF t) (a : Fin (k + n) → ℝ) :
    FrameHyp (rotCC A hA (translateCC J a)) (aF + fP (A *ᵥ a)) ρ RF t := by
  rw [rotCC_translate]
  exact { hk := hF.hk, hn := hF.hn, hρ := hF.hρ,
          hbase := fun v => by rw [ewid_translateCC]; exact hF.hbase v,
          hthin := thinF_translate hF.hthin _, hRF := hF.hRF, ht := hF.ht, htρ := hF.htρ,
          hsmall := hF.hsmall }

variable {R : ℕ} {h ε η : ℝ}

lemma designProj_mul_self (D : GaussDesignData m R h ε) (k : ℕ) (J : CompactConvex m) (t : ℝ) :
    designProj D k J t * designProj D k J t = designProj D k J t := specProj_mul_self _ _

lemma designSel_slice_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (J : CompactConvex m) (a : Fin m → ℝ)
    (hne : (sliceSet (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty) :
    (sliceSet (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
      (basePoint Q (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
        (translateCC J a)) (translateCC J a)).Nonempty := by
  rw [tsel_translate, designProj_translate, basePoint_translate Q (designProj_mul_self D k J _),
    sliceSet_translate (designProj_mul_self D k J _)]
  exact hne.image _

lemma designSel_depth_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (J : CompactConvex m) (a : Fin m → ℝ) {β : ℝ}
    (hd : ∀ y, InPlane (1 - designProj D k J (tsel c k J))
        (basePoint Q (designProj D k J (tsel c k J)) J) y →
      eucNorm (y - basePoint Q (designProj D k J (tsel c k J)) J) ≤ β →
      y ∈ (matImageCC (1 - designProj D k J (tsel c k J)) J).carrier) :
    ∀ y, InPlane (1 - designProj D k (translateCC J a) (tsel c k (translateCC J a)))
        (basePoint Q (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
          (translateCC J a)) y →
      eucNorm (y - basePoint Q (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
          (translateCC J a)) ≤ β →
      y ∈ (matImageCC (1 - designProj D k (translateCC J a) (tsel c k (translateCC J a)))
        (translateCC J a)).carrier := by
  rw [tsel_translate, designProj_translate, basePoint_translate Q (designProj_mul_self D k J _),
    matImageCC_translate]
  set P := designProj D k J (tsel c k J)
  set b := basePoint Q P J
  intro y hy hyb
  have hy' : InPlane (1 - P) b (y - (1 - P) *ᵥ a) := by
    unfold InPlane at hy ⊢
    have e : y - (1 - P) *ᵥ a - b = y - (b + (1 - P) *ᵥ a) := by abel
    rw [e]; exact hy
  have hyb' : eucNorm (y - (1 - P) *ᵥ a - b) ≤ β := by
    have e : y - (1 - P) *ᵥ a - b = y - (b + (1 - P) *ᵥ a) := by abel
    rw [e]; exact hyb
  have hm := hd _ hy' hyb'
  exact ⟨y - (1 - P) *ᵥ a, hm, sub_add_cancel _ _⟩


lemma designSel_reg_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (J : CompactConvex m) (a : Fin m → ℝ) (Reg : CompactConvex m → Prop)
    (hReg : ∀ (S : CompactConvex m) (b : Fin m → ℝ), Reg S → Reg (translateCC S b))
    (hRegJ : ∀ h, Reg (sliceCCP (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J h)) :
    ∀ h, Reg (sliceCCP (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
      (basePoint Q (designProj D k (translateCC J a) (tsel c k (translateCC J a)))
        (translateCC J a)) (translateCC J a) h) := by
  rw [tsel_translate, designProj_translate]
  intro h
  have hPP := designProj_mul_self D k J (tsel c k J)
  have hne : (sliceSet (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty := by
    have h' := h
    rw [basePoint_translate Q hPP, sliceSet_translate hPP] at h'
    exact h'.of_image
  rw [sliceCCP_translate Q hPP J a hne h]
  exact hReg _ a (hRegJ hne)
lemma designSel_mem_translate (D : GaussDesignData m R h ε) (Q : RationalDesign m η) (c : ℝ)
    (k : ℕ) (J : CompactConvex m) (a : Fin m → ℝ)
    (hne : (sliceSet (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty)
    (hm : designSel D Q c k J ∈ J.carrier) :
    designSel D Q c k (translateCC J a) ∈ (translateCC J a).carrier := by
  rw [designSel_translate D Q c k J a hne]
  exact ⟨_, hm, rfl⟩

lemma bound_translate {J : CompactConvex m} {x₀ : Fin m → ℝ} {B : ℝ}
    (hB : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ B) :
    ∀ p ∈ (translateCC J (-x₀)).carrier, eucNorm p ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  show eucNorm (x + -x₀) ≤ B
  rw [← sub_eq_add_neg]; exact hB x hx

lemma diam_of_bound {J : CompactConvex m} {B : ℝ} (hB : ∀ p ∈ J.carrier, eucNorm p ≤ B) :
    EucDiamLe J (2 * B) := by
  intro x hx y hy
  have := eucNorm_sub_le x y
  linarith [hB x hx, hB y hy]

end Translate

section Params

/-- The reference-mass lower bound of `refMass_ge` at ratio `B/t = Θ`. -/
noncomputable def massLB (k : ℕ) (Θ : ℝ) : ℝ := 1 / 2 * (2 / 5 * (1 / (4 * Θ * k))) ^ k

/-- `lipPhi` in ratio form. -/
noncomputable def lipR (a τ Θ : ℝ) : ℝ := ((1 + a) ^ 2 * τ + 2 * Θ) / ((1 + a) ^ 2 - (1 + a))

lemma designErr_ratio (m R : ℕ) (h ε : ℝ) (s : ℕ) {Θ t : ℝ} (ht : 0 < t) :
    designErr m R h ε s (Θ * t) t = designErr m R h ε s Θ 1 := by
  unfold designErr
  rw [show 2 * (s : ℝ) * (Θ * t) / t = 2 * s * Θ / 1 by field_simp; ring]

lemma refMass_ge_ratio {K : CompactConvex (k + n)} (hk : 1 ≤ k) {t Θ : ℝ} (ht : 0 < t)
    (hΘ : 1 ≤ Θ) (hK : ∀ p ∈ K.carrier, eucNorm p ≤ Θ * t) : massLB k Θ ≤ refMass K t := by
  have h := refMass_ge K hk ht (by nlinarith) hK
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rwa [show t / (4 * (Θ * t) * k) = 1 / (4 * Θ * k) by field_simp; ring] at h

lemma lipPhi_ratio {t a τ Θ : ℝ} (ht : 0 < t) :
    lipPhi (t * (1 + a)) (t * (1 + a) ^ 2) τ (Θ * t) = lipR a τ Θ := by
  unfold lipPhi lipR
  rw [show t * (1 + a) ^ 2 * τ + 2 * (Θ * t) = t * ((1 + a) ^ 2 * τ + 2 * Θ) by ring,
    show t * (1 + a) ^ 2 - t * (1 + a) = t * ((1 + a) ^ 2 - (1 + a)) by ring,
    mul_div_mul_left _ _ ht.ne']

lemma lipR_mono {a τ τ' Θ : ℝ} (ha : 0 < a) (hτ : τ ≤ τ') : lipR a τ Θ ≤ lipR a τ' Θ := by
  unfold lipR
  have hd : 0 < (1 + a) ^ 2 - (1 + a) := by nlinarith
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (1 + a)]) hd.le

lemma lam0_mono {c L L' : ℝ} (hc : 0 ≤ c) (hL : L ≤ L') : lam0 c L ≤ lam0 c L' := by
  unfold lam0
  have : (2 + 3 * c) * L ≤ (2 + 3 * c) * L' := mul_le_mul_of_nonneg_left hL (by linarith)
  nlinarith [sq_nonneg c]

/-- The constants of the Case B bound. -/
noncomputable def r1F (k n : ℕ) (c κ κd : ℝ) : ℝ :=
  24 * k * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200

noncomputable def r2F (k n : ℕ) (c κ κd : ℝ) : ℝ :=
  24 * k * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200

noncomputable def c1F (k n : ℕ) : ℝ := 16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)

/-- The parameter conditions of Theorem 10.4(ii). `Θ₂` is the ratio bound for the neighbour. -/
structure GapParams (k n R : ℕ) (h ε η c κ κd Θ β₀ s : ℝ) : Prop where
  hR : 1 ≤ R
  hh : 0 ≤ h
  hε : 0 ≤ ε
  hη : 0 ≤ η
  hc : 0 < c
  hc1 : c ≤ 1
  hκ : 0 < κ
  hκ1 : κ ≤ 1 / 2
  hκd : 0 ≤ κd
  hβ₀ : 0 < β₀
  hΘ : 1 ≤ Θ
  hΘ2 : 1 ≤ (Θ * (1 + κ) + κ / c) / (1 - κ)
  h400 : 400 * (k : ℝ) * κ ≤ c
  hct : c * (1 + 2 * κ) ≤ 51 / 100 * (1 - κ)
  hsm1 : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (10 * κ / c)) ^ 2 ≤ 1 / 4
  hsm2 : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (4 * κ / (c * (1 - κ)))) ^ 2 ≤ 1 / 4
  hσ1 : (k : ℝ) * (2 * κ / c) * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100
  hσ2 : (k : ℝ) * (4 * κ / (c * (1 - κ))) *
    (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100
  hE1 : designErr (k + n) R h ε k Θ 1 * (1 + Θ) ≤ massLB k Θ / 1000
  hE2 : designErr (k + n) R h ε k ((Θ * (1 + κ) + κ / c) / (1 - κ)) 1 *
    (1 + (Θ * (1 + κ) + κ / c) / (1 - κ)) ≤ massLB k ((Θ * (1 + κ) + κ / c) / (1 - κ)) / 1000
  hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R) (lipR (1 / (200 * k)) (10 * κ / c) Θ) * h *
    (1 + Θ) ≤ massLB k Θ / 1000
  hBE1 : Θ * designErr (k + n) R h ε k Θ 1 ≤ κd * massLB k Θ / 1000
  hBE2 : (Θ * (1 + κ) + κ / c) / (1 - κ) *
      designErr (k + n) R h ε k ((Θ * (1 + κ) + κ / c) / (1 - κ)) 1 ≤
    κd * massLB k ((Θ * (1 + κ) + κ / c) / (1 - κ)) / 1000
  hs1 : (24 * k * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 ≤ s
  hs2 : (24 * k * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200) / (2 * (1 - κ)) ≤ s
  hθκ : κ * thetaF s (r1F k n c κ κd) 1 (c1F k n) ≤ 1

/-- Design conditions from the ratio conditions, for a body in the ball of radius `Θ t`. -/
lemma design_conds {R : ℕ} {h ε κd : ℝ} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {J : CompactConvex (k + n)} (hk : 1 ≤ k) {t Θ : ℝ} (ht : 0 < t)
    (hΘ : 1 ≤ Θ) (hJ : ∀ p ∈ J.carrier, eucNorm p ≤ Θ * t)
    (hE : designErr (k + n) R h ε k Θ 1 * (1 + Θ) ≤ massLB k Θ / 1000)
    (hBE : Θ * designErr (k + n) R h ε k Θ 1 ≤ κd * massLB k Θ / 1000) (hκd : 0 ≤ κd) :
    designErr (k + n) R h ε k (Θ * t) t * (1 + Θ * t / t) ≤ refMass (rotCC A hA J) t / 1000 ∧
    Θ * t * designErr (k + n) R h ε k (Θ * t) t ≤ κd * (t * refMass (rotCC A hA J) t) / 1000 := by
  have hM := refMass_ge_ratio hk ht hΘ (rotCC_bound hA hJ)
  rw [designErr_ratio _ _ _ _ _ ht, show Θ * t / t = Θ by field_simp]
  refine ⟨hE.trans (by linarith), ?_⟩
  have e : Θ * t * designErr (k + n) R h ε k Θ 1 = t * (Θ * designErr (k + n) R h ε k Θ 1) := by
    ring
  rw [e]
  have h1 : t * (Θ * designErr (k + n) R h ε k Θ 1) ≤ t * (κd * massLB k Θ / 1000) :=
    mul_le_mul_of_nonneg_left hBE ht.le
  have h2 : κd * massLB k Θ ≤ κd * refMass (rotCC A hA J) t := mul_le_mul_of_nonneg_left hM hκd
  nlinarith

/-- The mesh condition of `designFrame_change_rot` from its ratio form. -/
lemma mesh_cond {R : ℕ} {h : ℝ} {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hA : IsOrthMat A) {J : CompactConvex (k + n)} (hk : 1 ≤ k) {t Θ τ τ₀ : ℝ} (ht : 0 < t)
    (hΘ : 1 ≤ Θ) (hJ : ∀ p ∈ J.carrier, eucNorm p ≤ Θ * t) (hh : 0 ≤ h) (hττ : τ ≤ τ₀)
    (hΛ : lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R) (lipR (1 / (200 * k)) τ₀ Θ) * h *
      (1 + Θ) ≤ massLB k Θ / 1000) :
    lam0 (Real.sqrt ((k + n : ℕ) : ℝ) * R)
      (lipPhi (t * (1 + 1 / (200 * k))) (t * (1 + 1 / (200 * k)) ^ 2) τ (Θ * t)) *
        h * (1 + Θ * t / t) ≤ refMass (rotCC A hA J) t / 1000 := by
  have hM := refMass_ge_ratio hk ht hΘ (rotCC_bound hA hJ)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lipPhi_ratio ht, show Θ * t / t = Θ by field_simp]
  have h1 := lam0_mono (c := Real.sqrt ((k + n : ℕ) : ℝ) * R) (by positivity)
    (lipR_mono (a := 1 / (200 * k)) (Θ := Θ) (by positivity) hττ)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hh)
    (by linarith : (0 : ℝ) ≤ 1 + Θ)
  linarith

end Params

section Homog

lemma lipB_homog (cq α θ W W' D e DS β : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    lipB cq α (θ / ρ) (W * ρ) (W' * ρ) (D * ρ) e (DS * ρ) (β * ρ) =
      lipB cq α θ W W' D e DS β := by
  unfold lipB d2L d1B cbB
  field_simp
  ring

lemma lipB_mono {cq α α' θ θ' W W₂ W' W₂' D D' e DS DS' β β' : ℝ} (hcq : 0 ≤ cq)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e)
    (hDS : 0 ≤ DS) (hβ' : 0 < β') (hαα : α ≤ α') (hθθ : θ ≤ θ') (hWW : W ≤ W₂)
    (hWW' : W' ≤ W₂') (hDD : D ≤ D') (hDSS : DS ≤ DS') (hββ : β' ≤ β) :
    lipB cq α θ W W' D e DS β ≤ lipB cq α' θ' W₂ W₂' D' e DS' β' := by
  have := hα.trans hαα; have := hθ.trans hθθ; have := hW.trans hWW; have := hW'.trans hWW'
  have := hD.trans hDD; have := hDS.trans hDSS; have := hβ'.trans_le hββ
  unfold lipB d2L d1B cbB
  gcongr

lemma lipBT_homog (cq Cσ cn α θ W W' D e DS β ε : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    lipBT cq Cσ cn α (θ / ρ) (W * ρ) (W' * ρ) (D * ρ) e (DS * ρ) (β * ρ) ε =
      lipBT cq Cσ cn α θ W W' D e DS β ε := by
  have h1 : d1B (θ / ρ) 1 (DS * ρ) (W' * ρ) (β * ρ) (cbB cq α (θ / ρ) 1 (W * ρ) (D * ρ) e) =
      d1B θ 1 DS W' β (cbB cq α θ 1 W D e) := by
    unfold d1B cbB; field_simp; ring
  have h0 : cbB cq α (θ / ρ) 1 (W * ρ) (D * ρ) e = cbB cq α θ 1 W D e := by
    unfold cbB; field_simp; ring
  unfold lipBT
  rw [h1, h0]
  have h2 : d2E (θ / ρ) (DS * ρ) (W * ρ) (β * ρ) (cbB cq α θ 1 W D e)
      (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)) ε =
      d2E θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)) ε := by
    unfold d2E; field_simp; ring
  rw [h2, show θ / ρ * (cn * (DS * ρ)) = θ * (cn * DS) by field_simp; ring]

lemma lipBT_mono {cq Cσ cn α α' θ θ' W W₂ W' W₂' D D' e DS DS' β β' ε : ℝ} (hcq : 0 ≤ cq)
    (hCσ : 0 ≤ Cσ) (hcn : 0 ≤ cn)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e)
    (hDS : 0 ≤ DS) (hβ' : 0 < β') (hαα : α ≤ α') (hθθ : θ ≤ θ') (hWW : W ≤ W₂)
    (hWW' : W' ≤ W₂') (hDD : D ≤ D') (hDSS : DS ≤ DS') (hββ : β' ≤ β) (hε : 0 ≤ ε) :
    lipBT cq Cσ cn α θ W W' D e DS β ε ≤ lipBT cq Cσ cn α' θ' W₂ W₂' D' e DS' β' ε := by
  have := hα.trans hαα; have := hθ.trans hθθ; have := hW.trans hWW; have := hW'.trans hWW'
  have := hD.trans hDD; have := hDS.trans hDSS; have := hβ'.trans_le hββ
  unfold lipBT d2E d1B cbB
  gcongr

lemma accA_homog' (s r ρ₀ RF : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ₀ ≠ 0) :
    accA s (r * ρ) (ρ₀ * ρ) (RF * ρ) = accA s r ρ₀ RF * ρ := by
  unfold accA; field_simp; ring

lemma accA_le {s r r' ρ ρ' RF RF' : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hRF : 0 ≤ RF) (hρ' : 0 < ρ')
    (hrr : r ≤ r') (hRR : RF ≤ RF') (hρρ : ρ' ≤ ρ) : accA s r ρ RF ≤ accA s r' ρ' RF' := by
  have := hr.trans hrr
  unfold accA
  gcongr

lemma alphaF_le {s r r₁ ρ RF κ c₁ : ℝ} (hs : 0 ≤ s) (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hRF : 0 ≤ RF) (hrr : r ≤ r₁ * ρ) (hRR : RF ≤ κ * ρ) :
    alphaF s r ρ RF c₁ ≤ alphaF s r₁ 1 κ c₁ := by
  have e : alphaF s r₁ 1 κ c₁ = (1 + s) * c₁ + (1 + 2 * s * (1 + s)) * (c₁ / (2 * ρ)) *
      (2 * (κ * ρ) + r₁ * ρ) := by unfold alphaF; field_simp; ring
  rw [e]; unfold alphaF
  gcongr

lemma thetaF_le {s r r₁ ρ c₁ : ℝ} (hs : 0 ≤ s) (hc₁ : 0 ≤ c₁) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hrr : r ≤ r₁ * ρ) : thetaF s r ρ c₁ ≤ thetaF s r₁ 1 c₁ / ρ := by
  have e : thetaF s r₁ 1 c₁ / ρ = (1 + s) * (c₁ / (2 * ρ)) + (1 + 2 * s * (1 + s)) *
      (c₁ / (2 * ρ)) * (1 + r₁ * ρ / (2 * ρ)) := by unfold thetaF; field_simp; ring
  rw [e]; unfold thetaF
  gcongr

end Homog

section Regime

variable {R : ℕ} {h ε η : ℝ}

/-- The slice and depth fields of the regime (they do not involve the tail). -/
structure GapCore (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c β₀ : ℝ) (J : CompactConvex (k + n)) : Prop where
  ne : (sliceSet (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty
  depth : ∀ y, InPlane (1 - designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) y →
    eucNorm (y - basePoint Q (designProj D k J (tsel c k J)) J) ≤ β₀ * rho J k →
    y ∈ (matImageCC (1 - designProj D k J (tsel c k J)) J).carrier

/-- The general-position regime of Theorem 10.4 for the selector `designSel D Q c`. -/
structure GapRegime (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c κ Θ β₀ : ℝ) (J : CompactConvex (k + n)) : Prop where
  frame : ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
      (ρ RF : ℝ) (x₀ : Fin (k + n) → ℝ) (emin : Fin k → ℝ),
    FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
      ewid (rotCC A hA J) emin ≤ 2 * ρ ∧ ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J
  ne : (sliceSet (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty
  depth : ∀ y, InPlane (1 - designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) y →
    eucNorm (y - basePoint Q (designProj D k J (tsel c k J)) J) ≤ β₀ * rho J k →
    y ∈ (matImageCC (1 - designProj D k J (tsel c k J)) J).carrier
  mem : designSel D Q c k J ∈ J.carrier

/-- `ρ ≤ ρ_k(J) ≤ (1 + κ) ρ` in the regime. -/
lemma GapRegime.core {D : GaussDesignData (k + n) R h ε} {Q : RationalDesign (k + n) η}
    {c κ Θ β₀ : ℝ} {J : CompactConvex (k + n)} (hJ : GapRegime D Q c κ Θ β₀ J) :
    GapCore D Q c β₀ J := ⟨hJ.ne, hJ.depth⟩

/-- The regime without the membership field (for the step with a general tail). -/
structure GapRegime0 (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c κ Θ β₀ : ℝ) (J : CompactConvex (k + n)) : Prop where
  frame : ∃ (A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hA : IsOrthMat A) (aF : Fin n → ℝ)
      (ρ RF : ℝ) (x₀ : Fin (k + n) → ℝ) (emin : Fin k → ℝ),
    FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
      ewid (rotCC A hA J) emin ≤ 2 * ρ ∧ ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J
  core : GapCore D Q c β₀ J

lemma GapRegime.zero {D : GaussDesignData (k + n) R h ε} {Q : RationalDesign (k + n) η}
    {c κ Θ β₀ : ℝ} {J : CompactConvex (k + n)} (hJ : GapRegime D Q c κ Θ β₀ J) :
    GapRegime0 D Q c κ Θ β₀ J := ⟨hJ.frame, hJ.core⟩

lemma rho_window {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A)
    {J : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t κ : ℝ} {emin : Fin k → ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF t) (hRFκ : RF ≤ κ * ρ) (hemin : eucNorm emin = 1)
    (hw : ewid (rotCC A hA J) emin ≤ 2 * ρ) : ρ ≤ rho J k ∧ rho J k ≤ (1 + κ) * ρ := by
  refine ⟨rho_ge_of_base hA hF.hk hF.hbase, ?_⟩
  have := rho_le_of_thin hA hF.hthin hF.hRF hemin hw
  linarith

/-- **The Case B constant** (independent of the bodies). -/
noncomputable def CB (k n : ℕ) (η c κ κd Θ β₀ s : ℝ) : ℝ :=
  lipB (steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η) (alphaF s (r1F k n c κ κd) 1 κ (c1F k n))
    (thetaF s (r1F k n c κ κd) 1 (c1F k n)) (2 * κ + accA s (r1F k n c κ κd) 1 κ)
    (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) (2 * Θ * (c * (1 + κ)))
    (2 * ((k + n : ℕ) : ℝ) * η) ((1 + s) * (2 * (2 * κ))) (β₀ * (1 - κ))

/-- The Case B regime constant with a general tail. -/
noncomputable def CBT (k n : ℕ) (η Cσ cn c κ κd Θ β₀ s : ℝ) : ℝ :=
  lipBT (steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η) Cσ cn
    (alphaF s (r1F k n c κ κd) 1 κ (c1F k n))
    (thetaF s (r1F k n c κ κd) 1 (c1F k n)) (2 * κ + accA s (r1F k n c κ κd) 1 κ)
    (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) (2 * Θ * (c * (1 + κ)))
    (2 * ((k + n : ℕ) : ℝ) * η) ((1 + s) * (2 * (2 * κ))) (β₀ * (1 - κ))
    (κ * thetaF s (r1F k n c κ κd) 1 (c1F k n))

lemma ratio_le {x X t T : ℝ} (hX : 0 ≤ X) (hT : 0 < T) (hxX : x ≤ X) (hTt : T ≤ t) :
    x / t ≤ X / T := by
  have ht : 0 < t := hT.trans_le hTt
  rw [div_le_div_iff₀ ht hT]
  nlinarith

lemma small_mono {n k : ℕ} {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X)
    (hX : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * X) ^ 2 ≤ 1 / 4) :
    (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * x) ^ 2 ≤ 1 / 4 := by
  have h0 : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by positivity
  have h1 : 2 * ((k + 2 : ℕ) : ℝ) * x ≤ 2 * ((k + 2 : ℕ) : ℝ) * X :=
    mul_le_mul_of_nonneg_left hxX h0
  have h2 := pow_le_pow_left₀ (mul_nonneg h0 hx) h1 2
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

lemma sigma_mono {k n : ℕ} {x X : ℝ} (hxX : x ≤ X)
    (hX : (k : ℝ) * X * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100) :
    (k : ℝ) * x * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 := mul_le_mul_of_nonneg_left hxX h0
  have h2 := mul_le_mul_of_nonneg_right h1
    (by positivity : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2)
  linarith

end Regime

section CaseBRegime

variable {R : ℕ} {h ε η : ℝ}

set_option maxHeartbeats 4000000 in
/-- **Theorem 10.4(ii), Case B, on the regime** (`δ ≤ κ ρ_K`). -/
theorem caseB_regime (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {K L : CompactConvex (k + n)} (hK : GapRegime D Q c κ Θ β₀ K)
    (hL : GapRegime D Q c κ Θ β₀ L)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρ RF : ℝ} {x₀ : Fin (k + n) → ℝ} {emin : Fin k → ℝ}
    (hFK : FrameHyp (rotCC A hA K) aF ρ RF (tsel c k K)) (hRFκ : RF ≤ κ * ρ)
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA K) emin ≤ 2 * ρ)
    (hx₀ : ∀ p ∈ K.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k K)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) (hδκ : δ ≤ κ * ρ) :
    eucNorm (designSel D Q c k K - designSel D Q c k L) ≤ CB k n η c κ κd Θ β₀ s * δ := by
  -- basic facts
  have hk := hFK.hk
  have hρ := hFK.hρ
  have hRF := hFK.hRF
  have hc := hP.hc
  have hκ := hP.hκ
  have hκ1 := hP.hκ1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hρlo, hρhi⟩ := rho_window hA hFK hRFκ hemin hw
  have hrr := abs_rho_sub_le hH hk (by omega : k ≤ k + n)
  have hrL1 := (abs_le.mp hrr).1
  have hrL2 := (abs_le.mp hrr).2
  set t := tsel c k K with htd
  set t' := tsel c k L with ht'd
  have hte : t = c * rho K k := rfl
  have ht'e : t' = c * rho L k := rfl
  have hκρ : 0 ≤ κ * ρ := by positivity
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hρlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]; exact mul_le_mul_of_nonneg_left hρhi hc.le
  have hrhoL_lo : (1 - κ) * ρ ≤ rho L k := by linarith
  have hrhoL_hi : rho L k ≤ (1 + 2 * κ) * ρ := by linarith
  have ht'_lo : c * (1 - κ) * ρ ≤ t' := by
    rw [ht'e, mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_lo hc.le
  have ht'_hi : t' ≤ c * (1 + 2 * κ) * ρ := by
    rw [ht'e, mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_hi hc.le
  have h1κ : 0 < 1 - κ := by linarith
  have hcρ : 0 < c * ρ := mul_pos hc hρ
  have ht : 0 < t := hcρ.trans_le ht_lo
  have hT' : 0 < c * (1 - κ) * ρ := by positivity
  have ht' : 0 < t' := hT'.trans_le ht'_lo
  have htt' : |t - t'| ≤ δ := by
    rw [hte, ht'e, ← mul_sub, abs_mul, abs_of_pos hc]
    calc c * |rho K k - rho L k| ≤ 1 * δ := mul_le_mul hP.hc1 hrr (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  -- translation by -x₀
  set K₀ := translateCC K (-x₀) with hK₀
  set L₀ := translateCC L (-x₀) with hL₀
  have htK₀ : tsel c k K₀ = t := tsel_translate c k K (-x₀)
  have htL₀ : tsel c k L₀ = t' := tsel_translate c k L (-x₀)
  have hFK₀ := frameHyp_translate hA hFK (-x₀)
  have hH₀ : EucHausdorffLe K₀ L₀ δ := hausdorff_translate hH (-x₀)
  have hHr := rotCC_hausdorff hA hH₀
  have hK₀B : ∀ p ∈ K₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  set Θ₂ := (Θ * (1 + κ) + κ / c) / (1 - κ) with hΘ₂
  have hL₀B : ∀ p ∈ L₀.carrier, eucNorm p ≤ Θ₂ * t' := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hH₀.2 p hp
    have h1 := hK₀B q hq
    have h2 : eucNorm p ≤ eucNorm q + eucNorm (q - p) := by
      have := eucNorm_add_le q (p - q)
      rw [show q + (p - q) = p by abel, ← eucNorm_neg (p - q), neg_sub] at this; exact this
    have hΘ₂t : Θ₂ * (c * (1 - κ) * ρ) = Θ * c * (1 + κ) * ρ + κ * ρ := by
      rw [hΘ₂]; field_simp; ring
    have h3 : Θ₂ * (c * (1 - κ) * ρ) ≤ Θ₂ * t' :=
      mul_le_mul_of_nonneg_left ht'_lo (by linarith [hP.hΘ2])
    have h4 : Θ * t ≤ Θ * (c * (1 + κ) * ρ) := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ])
    linarith only [h1, h2, hqp, h3, h4, hΘ₂t, hδκ]
  -- the transferred frame
  have htρ' : t' ≤ 51 / 100 * (ρ - δ) := by
    have h1 : c * (1 + 2 * κ) * ρ ≤ 51 / 100 * (1 - κ) * ρ :=
      mul_le_mul_of_nonneg_right hP.hct hρ.le
    linarith only [h1, ht'_hi, hδκ]
  have hq1 : 2 * (RF + δ) / t' ≤ 4 * κ / (c * (1 - κ)) := by
    have := ratio_le (x := 2 * (RF + δ)) (X := 4 * κ * ρ) (by positivity) hT' (by linarith)
      ht'_lo
    rwa [show 4 * κ * ρ / (c * (1 - κ) * ρ) = 4 * κ / (c * (1 - κ)) by field_simp; ring] at this
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) hcρ (by linarith) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hq3 : 5 * (δ + RF) / t ≤ 10 * κ / c := by
    have := ratio_le (x := 5 * (δ + RF)) (X := 10 * κ * ρ) (by positivity) hcρ (by linarith)
      ht_lo
    rwa [show 10 * κ * ρ / (c * ρ) = 10 * κ / c by field_simp; ring] at this
  have hFL₀ := frameHyp_transfer hFK₀ hHr hδ ht' htρ'
    (small_mono (by positivity) hq1 hP.hsm2)
  have hσK := sigma_mono hq2 hP.hσ1
  have hσL := sigma_mono hq1 hP.hσ2
  -- design conditions
  obtain ⟨hEK, hBEK⟩ := design_conds hA hk ht hP.hΘ hK₀B hP.hE1 hP.hBE1 hP.hκd
  obtain ⟨hEL, hBEL⟩ := design_conds hA hk ht' hP.hΘ2 hL₀B hP.hE2 hP.hBE2 hP.hκd
  have hΛ := mesh_cond hA (J := K₀) (R := R) hk ht hP.hΘ hK₀B hP.hh hq3 hP.hΛ
  -- the pair hypothesis
  have hPT : PairTilt (rotCC A hA K₀) (rotCC A hA L₀) (aF + fP (A *ᵥ -x₀)) ρ RF δ t t' :=
    { hk := hk, hρ := hρ, hbase := hFK₀.hbase, hthin := hFK₀.hthin, hH := hHr, hδ := hδ,
      hRF := hRF, ht := ht, htt' := htt',
      hδt := by
        have h1 := mul_le_mul_of_nonneg_left hδκ (by positivity : (0 : ℝ) ≤ 400 * k)
        have h2 := mul_le_mul_of_nonneg_right hP.h400 hρ.le
        linarith only [h1, h2, ht_lo],
      hRFt := by
        have h1 := mul_le_mul_of_nonneg_left hRFκ (by positivity : (0 : ℝ) ≤ 400 * k)
        have h2 := mul_le_mul_of_nonneg_right hP.h400 hρ.le
        linarith only [h1, h2, ht_lo],
      htρ := hFK₀.htρ, hn := hFK₀.hn,
      hsmall := small_mono (by positivity) hq3 hP.hsm1 }
  -- accuracy constants
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  have hrK : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤ r1F k n c κ κd * ρ := by
    unfold r1F
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 : κd * t / 200 ≤ κd * (c * (1 + κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + κd * (c * (1 + κ) * ρ) / 200 := by ring
    rw [e]; linarith
  have hrL : 24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200 ≤ r2F k n c κ κd * ρ := by
    unfold r2F
    have h1 := mul_le_mul_of_nonneg_left (show RF + δ ≤ 2 * κ * ρ by linarith) hsq
    have h2 : κd * t' / 200 ≤ κd * (c * (1 + 2 * κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht'_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (2 * κ * ρ) + κd * (c * (1 + 2 * κ) * ρ) / 200 := by ring
    rw [e]; linarith
  have hr0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 := by
    have := hP.hκd; positivity
  have hr0' : 0 ≤ 24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200 := by
    have := hP.hκd; positivity
  have hsK : (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) / (2 * ρ) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hP.hs1 (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 * (2 * ρ) =
        r1F k n c κ κd * ρ := by unfold r1F; field_simp; ring
    linarith
  have hsL : (24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200) / (2 * (ρ - δ)) ≤ s := by
    have hρδ : (1 - κ) * ρ ≤ ρ - δ := by linarith only [hδκ, show (1 - κ) * ρ = ρ - κ * ρ by ring]
    have hpos : 0 < 2 * ((1 - κ) * ρ) := by positivity
    have h0 : 0 ≤ s := le_trans (by have := hP.hκd; positivity) hP.hs2
    calc _ ≤ r2F k n c κ κd * ρ / (2 * ((1 - κ) * ρ)) :=
          ratio_le (by unfold r2F; have := hP.hκd; positivity) hpos hrL (by linarith)
      _ = (24 * k * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200) /
            (2 * (1 - κ)) := by unfold r2F; field_simp; ring
      _ ≤ s := hP.hs2
  have hs0 : 0 ≤ s := le_trans (div_nonneg hr0 (by linarith)) hsK
  -- slice and depth constants
  have hDSK : (1 + s) * (2 * RF) ≤ (1 + s) * (2 * (2 * κ * ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hDSL : (1 + s) * (2 * (RF + δ)) ≤ (1 + s) * (2 * (2 * κ * ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hβ : 0 < β₀ * (1 - κ) * ρ := by have := hP.hβ₀; positivity
  have hD := diam_of_bound hK₀B
  -- membership facts after translation
  have hneK₀ := designSel_slice_translate D Q c k K (-x₀) hK.ne
  have hneL₀ := designSel_slice_translate D Q c k L (-x₀) hL.ne
  have hdK₀ := designSel_depth_translate D Q c k K (-x₀) hK.depth
  have hdL₀ := designSel_depth_translate D Q c k L (-x₀) hL.depth
  rw [htK₀] at hneK₀ hdK₀
  rw [htL₀] at hneL₀ hdL₀
  have hβK : β₀ * (1 - κ) * ρ ≤ β₀ * rho K k := by
    have h1 := mul_le_mul_of_nonneg_left hρlo hP.hβ₀.le
    have h2 : 0 ≤ β₀ * κ * ρ := by have := hP.hβ₀; positivity
    linarith only [h1, h2, show β₀ * (1 - κ) * ρ = β₀ * ρ - β₀ * κ * ρ by ring]
  have hβL : β₀ * (1 - κ) * ρ ≤ β₀ * rho L k := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_lo hP.hβ₀.le
  have hdK₀' : ∀ y, InPlane (1 - designProj D k K₀ t) (basePoint Q (designProj D k K₀ t) K₀) y →
      eucNorm (y - basePoint Q (designProj D k K₀ t) K₀) ≤ β₀ * (1 - κ) * ρ →
      y ∈ (matImageCC (1 - designProj D k K₀ t) K₀).carrier :=
    fun y hy hyb => hdK₀ y hy (hyb.trans hβK)
  have hdL₀' : ∀ y, InPlane (1 - designProj D k L₀ t') (basePoint Q (designProj D k L₀ t') L₀) y →
      eucNorm (y - basePoint Q (designProj D k L₀ t') L₀) ≤ β₀ * (1 - κ) * ρ →
      y ∈ (matImageCC (1 - designProj D k L₀ t') L₀).carrier :=
    fun y hy hyb => hdL₀ y hy (hyb.trans hβL)
  -- Case B at design level
  have hc₁ : 0 ≤ c1F k n := by unfold c1F; positivity
  have hθ := thetaF_le hs0 hc₁ hρ hr0 hrK
  have hθ0 : 0 ≤ thetaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ (c1F k n) := by
    unfold thetaF; positivity
  have hθδ : thetaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ
      (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) * δ ≤ 1 := by
    have h1 := mul_le_mul hθ hδκ hδ (by have := hθ0.trans hθ; exact this)
    have e : thetaF s (r1F k n c κ κd) 1 (c1F k n) / ρ * (κ * ρ) =
        κ * thetaF s (r1F k n c κ κd) 1 (c1F k n) := by field_simp; ring
    have h2 := hP.hθκ
    exact (h1.trans (le_of_eq e)).trans h2
  have hmain := caseB_design_small hP.hR hP.hh hP.hε D Q hP.hη hA hFK₀ hσK hK₀B hEK hFL₀ hσL hL₀B
    hEL hPT hΛ hP.hκd hBEK hBEL hsK hsL hH₀ hD hDSK hDSL hβ hneK₀ hneL₀ hdK₀' hdL₀' hθδ
  -- back to K and L
  have eK : designSel D Q c k K₀ = designSel D Q c k K + -x₀ :=
    designSel_translate D Q c k K (-x₀) hK.ne
  have eL : designSel D Q c k L₀ = designSel D Q c k L + -x₀ :=
    designSel_translate D Q c k L (-x₀) hL.ne
  have e0 : designSel D Q c k K - designSel D Q c k L =
      gapSel Q (designProj D k K₀ t) K₀ - gapSel Q (designProj D k L₀ t') L₀ := by
    have h1 : designSel D Q c k K₀ = gapSel Q (designProj D k K₀ t) K₀ := by
      unfold designSel; rw [htK₀]
    have h2 : designSel D Q c k L₀ = gapSel Q (designProj D k L₀ t') L₀ := by
      unfold designSel; rw [htL₀]
    rw [← h1, ← h2, eK, eL]; abel
  rw [e0]
  refine hmain.trans ?_
  rw [mul_comm (CB k n η c κ κd Θ β₀ s) δ]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  have ec : (16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) = c1F k n := rfl
  rw [ec]
  have hρδ : (1 - κ) * ρ ≤ ρ - δ := by
    linarith only [hδκ, show (1 - κ) * ρ = ρ - κ * ρ by ring]
  have hα := alphaF_le hs0 hc₁ hρ hr0 hRF hrK hRFκ
  have hW : 2 * RF + accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF ≤
      (2 * κ + accA s (r1F k n c κ κd) 1 κ) * ρ := by
    have h1 := accA_le hs0 hr0 hRF (ρ' := 1 * ρ) (by rw [one_mul]; exact hρ) hrK hRFκ
      (le_of_eq (one_mul ρ))
    rw [accA_homog' s _ 1 κ hρ one_ne_zero] at h1
    linarith only [h1, hRFκ, show (2 * κ + accA s (r1F k n c κ κd) 1 κ) * ρ =
      2 * (κ * ρ) + accA s (r1F k n c κ κd) 1 κ * ρ by ring]
  have hW' : 2 * (RF + δ) + accA s (24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200)
      (ρ - δ) (RF + δ) ≤ (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) * ρ := by
    have h1 := accA_le hs0 hr0' (by linarith) (ρ' := (1 - κ) * ρ) (by positivity) hrL
      (show RF + δ ≤ 2 * κ * ρ by linarith) hρδ
    rw [accA_homog' s _ (1 - κ) (2 * κ) hρ h1κ.ne'] at h1
    linarith only [h1, hRFκ, hδκ, show (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) * ρ
      = 2 * (2 * κ * ρ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) * ρ by ring]
  have hDm : 2 * (Θ * t) ≤ 2 * Θ * (c * (1 + κ)) * ρ := by
    have := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ] : (0 : ℝ) ≤ 2 * Θ)
    linarith only [this, show 2 * Θ * (c * (1 + κ) * ρ) = 2 * Θ * (c * (1 + κ)) * ρ by ring,
      show 2 * (Θ * t) = 2 * Θ * t by ring]
  have hα0 : 0 ≤ alphaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF (c1F k n) := by
    unfold alphaF; positivity
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hP.hη)
  have hacc1 := accA_nonneg hs0 hr0 hρ hRF
  have hacc2 := accA_nonneg hs0 hr0' (show 0 < ρ - δ by linarith) (show 0 ≤ RF + δ by linarith)
  have hβ' : 0 < β₀ * (1 - κ) * ρ := hβ
  have hL1 := lipB_mono (β := β₀ * (1 - κ) * ρ) (β' := β₀ * (1 - κ) * ρ)
    (e := 2 * ((k + n : ℕ) : ℝ) * η) hcq hα0 hθ0
    (by linarith) (by linarith) (by have := hP.hΘ; positivity) (by have := hP.hη; positivity)
    (by positivity) hβ' hα hθ hW hW' hDm
    (le_of_eq (show (1 + s) * (2 * (2 * κ * ρ)) = (1 + s) * (2 * (2 * κ)) * ρ by ring)) le_rfl
  rw [show β₀ * (1 - κ) * ρ = β₀ * (1 - κ) * ρ from rfl,
    lipB_homog _ _ _ _ _ _ _ _ _ hρ (by have := hP.hβ₀; positivity)] at hL1
  unfold lipFrame CB
  exact hL1

set_option maxHeartbeats 4000000 in
/-- **Theorem 10.4(ii), Case B, on the regime, general tail** (`δ ≤ κ ρ_K`). -/
theorem caseB_regimeT (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (Reg : CompactConvex (k + n) → Prop)
    {Cσ cn : ℝ} (hCσ : 0 ≤ Cσ) (hcn : 0 ≤ cn)
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), σ (translateCC S a) = σ S + a)
    (hσLip : ∀ (S S' : CompactConvex (k + n)) (d : ℝ), Reg S → Reg S' → 0 ≤ d →
      EucHausdorffLe S S' d → eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' →
      (∀ z ∈ S.carrier, eucNorm z ≤ D') → EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {K L : CompactConvex (k + n)} (hK : GapCore D Q c β₀ K)
    (hL : GapCore D Q c β₀ L)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρ RF : ℝ} {x₀ : Fin (k + n) → ℝ} {emin : Fin k → ℝ}
    (hFK : FrameHyp (rotCC A hA K) aF ρ RF (tsel c k K)) (hRFκ : RF ≤ κ * ρ)
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA K) emin ≤ 2 * ρ)
    (hx₀ : ∀ p ∈ K.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k K)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) (hδκ : δ ≤ κ * ρ)
    (hRegK : ∀ h, Reg (sliceCCP (designProj D k K (tsel c k K))
      (basePoint Q (designProj D k K (tsel c k K)) K) K h))
    (hRegL : ∀ h, Reg (sliceCCP (designProj D k L (tsel c k L))
      (basePoint Q (designProj D k L (tsel c k L)) L) L h)) :
    eucNorm (designSelT D Q σ c k K - designSelT D Q σ c k L) ≤
      CBT k n η Cσ cn c κ κd Θ β₀ s * δ := by
  -- basic facts
  have hk := hFK.hk
  have hρ := hFK.hρ
  have hRF := hFK.hRF
  have hc := hP.hc
  have hκ := hP.hκ
  have hκ1 := hP.hκ1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hρlo, hρhi⟩ := rho_window hA hFK hRFκ hemin hw
  have hrr := abs_rho_sub_le hH hk (by omega : k ≤ k + n)
  have hrL1 := (abs_le.mp hrr).1
  have hrL2 := (abs_le.mp hrr).2
  set t := tsel c k K with htd
  set t' := tsel c k L with ht'd
  have hte : t = c * rho K k := rfl
  have ht'e : t' = c * rho L k := rfl
  have hκρ : 0 ≤ κ * ρ := by positivity
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hρlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]; exact mul_le_mul_of_nonneg_left hρhi hc.le
  have hrhoL_lo : (1 - κ) * ρ ≤ rho L k := by linarith
  have hrhoL_hi : rho L k ≤ (1 + 2 * κ) * ρ := by linarith
  have ht'_lo : c * (1 - κ) * ρ ≤ t' := by
    rw [ht'e, mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_lo hc.le
  have ht'_hi : t' ≤ c * (1 + 2 * κ) * ρ := by
    rw [ht'e, mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_hi hc.le
  have h1κ : 0 < 1 - κ := by linarith
  have hcρ : 0 < c * ρ := mul_pos hc hρ
  have ht : 0 < t := hcρ.trans_le ht_lo
  have hT' : 0 < c * (1 - κ) * ρ := by positivity
  have ht' : 0 < t' := hT'.trans_le ht'_lo
  have htt' : |t - t'| ≤ δ := by
    rw [hte, ht'e, ← mul_sub, abs_mul, abs_of_pos hc]
    calc c * |rho K k - rho L k| ≤ 1 * δ := mul_le_mul hP.hc1 hrr (abs_nonneg _) zero_le_one
      _ = δ := one_mul δ
  -- translation by -x₀
  set K₀ := translateCC K (-x₀) with hK₀
  set L₀ := translateCC L (-x₀) with hL₀
  have htK₀ : tsel c k K₀ = t := tsel_translate c k K (-x₀)
  have htL₀ : tsel c k L₀ = t' := tsel_translate c k L (-x₀)
  have hFK₀ := frameHyp_translate hA hFK (-x₀)
  have hH₀ : EucHausdorffLe K₀ L₀ δ := hausdorff_translate hH (-x₀)
  have hHr := rotCC_hausdorff hA hH₀
  have hK₀B : ∀ p ∈ K₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  set Θ₂ := (Θ * (1 + κ) + κ / c) / (1 - κ) with hΘ₂
  have hL₀B : ∀ p ∈ L₀.carrier, eucNorm p ≤ Θ₂ * t' := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hH₀.2 p hp
    have h1 := hK₀B q hq
    have h2 : eucNorm p ≤ eucNorm q + eucNorm (q - p) := by
      have := eucNorm_add_le q (p - q)
      rw [show q + (p - q) = p by abel, ← eucNorm_neg (p - q), neg_sub] at this; exact this
    have hΘ₂t : Θ₂ * (c * (1 - κ) * ρ) = Θ * c * (1 + κ) * ρ + κ * ρ := by
      rw [hΘ₂]; field_simp; ring
    have h3 : Θ₂ * (c * (1 - κ) * ρ) ≤ Θ₂ * t' :=
      mul_le_mul_of_nonneg_left ht'_lo (by linarith [hP.hΘ2])
    have h4 : Θ * t ≤ Θ * (c * (1 + κ) * ρ) := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ])
    linarith only [h1, h2, hqp, h3, h4, hΘ₂t, hδκ]
  -- the transferred frame
  have htρ' : t' ≤ 51 / 100 * (ρ - δ) := by
    have h1 : c * (1 + 2 * κ) * ρ ≤ 51 / 100 * (1 - κ) * ρ :=
      mul_le_mul_of_nonneg_right hP.hct hρ.le
    linarith only [h1, ht'_hi, hδκ]
  have hq1 : 2 * (RF + δ) / t' ≤ 4 * κ / (c * (1 - κ)) := by
    have := ratio_le (x := 2 * (RF + δ)) (X := 4 * κ * ρ) (by positivity) hT' (by linarith)
      ht'_lo
    rwa [show 4 * κ * ρ / (c * (1 - κ) * ρ) = 4 * κ / (c * (1 - κ)) by field_simp; ring] at this
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) hcρ (by linarith) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hq3 : 5 * (δ + RF) / t ≤ 10 * κ / c := by
    have := ratio_le (x := 5 * (δ + RF)) (X := 10 * κ * ρ) (by positivity) hcρ (by linarith)
      ht_lo
    rwa [show 10 * κ * ρ / (c * ρ) = 10 * κ / c by field_simp; ring] at this
  have hFL₀ := frameHyp_transfer hFK₀ hHr hδ ht' htρ'
    (small_mono (by positivity) hq1 hP.hsm2)
  have hσK := sigma_mono hq2 hP.hσ1
  have hσL := sigma_mono hq1 hP.hσ2
  -- design conditions
  obtain ⟨hEK, hBEK⟩ := design_conds hA hk ht hP.hΘ hK₀B hP.hE1 hP.hBE1 hP.hκd
  obtain ⟨hEL, hBEL⟩ := design_conds hA hk ht' hP.hΘ2 hL₀B hP.hE2 hP.hBE2 hP.hκd
  have hΛ := mesh_cond hA (J := K₀) (R := R) hk ht hP.hΘ hK₀B hP.hh hq3 hP.hΛ
  -- the pair hypothesis
  have hPT : PairTilt (rotCC A hA K₀) (rotCC A hA L₀) (aF + fP (A *ᵥ -x₀)) ρ RF δ t t' :=
    { hk := hk, hρ := hρ, hbase := hFK₀.hbase, hthin := hFK₀.hthin, hH := hHr, hδ := hδ,
      hRF := hRF, ht := ht, htt' := htt',
      hδt := by
        have h1 := mul_le_mul_of_nonneg_left hδκ (by positivity : (0 : ℝ) ≤ 400 * k)
        have h2 := mul_le_mul_of_nonneg_right hP.h400 hρ.le
        linarith only [h1, h2, ht_lo],
      hRFt := by
        have h1 := mul_le_mul_of_nonneg_left hRFκ (by positivity : (0 : ℝ) ≤ 400 * k)
        have h2 := mul_le_mul_of_nonneg_right hP.h400 hρ.le
        linarith only [h1, h2, ht_lo],
      htρ := hFK₀.htρ, hn := hFK₀.hn,
      hsmall := small_mono (by positivity) hq3 hP.hsm1 }
  -- accuracy constants
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  have hrK : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤ r1F k n c κ κd * ρ := by
    unfold r1F
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 : κd * t / 200 ≤ κd * (c * (1 + κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + κd * (c * (1 + κ) * ρ) / 200 := by ring
    rw [e]; linarith
  have hrL : 24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200 ≤ r2F k n c κ κd * ρ := by
    unfold r2F
    have h1 := mul_le_mul_of_nonneg_left (show RF + δ ≤ 2 * κ * ρ by linarith) hsq
    have h2 : κd * t' / 200 ≤ κd * (c * (1 + 2 * κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht'_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (2 * κ * ρ) + κd * (c * (1 + 2 * κ) * ρ) / 200 := by ring
    rw [e]; linarith
  have hr0 : 0 ≤ 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 := by
    have := hP.hκd; positivity
  have hr0' : 0 ≤ 24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200 := by
    have := hP.hκd; positivity
  have hsK : (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) / (2 * ρ) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hP.hs1 (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 * (2 * ρ) =
        r1F k n c κ κd * ρ := by unfold r1F; field_simp; ring
    linarith
  have hsL : (24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200) / (2 * (ρ - δ)) ≤ s := by
    have hρδ : (1 - κ) * ρ ≤ ρ - δ := by linarith only [hδκ, show (1 - κ) * ρ = ρ - κ * ρ by ring]
    have hpos : 0 < 2 * ((1 - κ) * ρ) := by positivity
    have h0 : 0 ≤ s := le_trans (by have := hP.hκd; positivity) hP.hs2
    calc _ ≤ r2F k n c κ κd * ρ / (2 * ((1 - κ) * ρ)) :=
          ratio_le (by unfold r2F; have := hP.hκd; positivity) hpos hrL (by linarith)
      _ = (24 * k * Real.sqrt (n + 2) * (2 * κ) + κd * (c * (1 + 2 * κ)) / 200) /
            (2 * (1 - κ)) := by unfold r2F; field_simp; ring
      _ ≤ s := hP.hs2
  have hs0 : 0 ≤ s := le_trans (div_nonneg hr0 (by linarith)) hsK
  -- slice and depth constants
  have hDSK : (1 + s) * (2 * RF) ≤ (1 + s) * (2 * (2 * κ * ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hDSL : (1 + s) * (2 * (RF + δ)) ≤ (1 + s) * (2 * (2 * κ * ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hβ : 0 < β₀ * (1 - κ) * ρ := by have := hP.hβ₀; positivity
  have hD := diam_of_bound hK₀B
  -- membership facts after translation
  have hneK₀ := designSel_slice_translate D Q c k K (-x₀) hK.ne
  have hneL₀ := designSel_slice_translate D Q c k L (-x₀) hL.ne
  have hdK₀ := designSel_depth_translate D Q c k K (-x₀) hK.depth
  have hdL₀ := designSel_depth_translate D Q c k L (-x₀) hL.depth
  have hRegK₀ := designSel_reg_translate D Q c k K (-x₀) Reg hReg hRegK
  have hRegL₀ := designSel_reg_translate D Q c k L (-x₀) Reg hReg hRegL
  rw [htK₀] at hneK₀ hdK₀ hRegK₀
  rw [htL₀] at hneL₀ hdL₀ hRegL₀
  have hβK : β₀ * (1 - κ) * ρ ≤ β₀ * rho K k := by
    have h1 := mul_le_mul_of_nonneg_left hρlo hP.hβ₀.le
    have h2 : 0 ≤ β₀ * κ * ρ := by have := hP.hβ₀; positivity
    linarith only [h1, h2, show β₀ * (1 - κ) * ρ = β₀ * ρ - β₀ * κ * ρ by ring]
  have hβL : β₀ * (1 - κ) * ρ ≤ β₀ * rho L k := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrhoL_lo hP.hβ₀.le
  have hdK₀' : ∀ y, InPlane (1 - designProj D k K₀ t) (basePoint Q (designProj D k K₀ t) K₀) y →
      eucNorm (y - basePoint Q (designProj D k K₀ t) K₀) ≤ β₀ * (1 - κ) * ρ →
      y ∈ (matImageCC (1 - designProj D k K₀ t) K₀).carrier :=
    fun y hy hyb => hdK₀ y hy (hyb.trans hβK)
  have hdL₀' : ∀ y, InPlane (1 - designProj D k L₀ t') (basePoint Q (designProj D k L₀ t') L₀) y →
      eucNorm (y - basePoint Q (designProj D k L₀ t') L₀) ≤ β₀ * (1 - κ) * ρ →
      y ∈ (matImageCC (1 - designProj D k L₀ t') L₀).carrier :=
    fun y hy hyb => hdL₀ y hy (hyb.trans hβL)
  -- Case B at design level
  have hc₁ : 0 ≤ c1F k n := by unfold c1F; positivity
  have hθ := thetaF_le hs0 hc₁ hρ hr0 hrK
  have hθ0 : 0 ≤ thetaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ (c1F k n) := by
    unfold thetaF; positivity
  have hθδ : thetaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ
      (16 * k * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) * δ ≤
        κ * thetaF s (r1F k n c κ κd) 1 (c1F k n) := by
    have h1 := mul_le_mul hθ hδκ hδ (by have := hθ0.trans hθ; exact this)
    have e : thetaF s (r1F k n c κ κd) 1 (c1F k n) / ρ * (κ * ρ) =
        κ * thetaF s (r1F k n c κ κd) 1 (c1F k n) := by field_simp; ring
    exact h1.trans (le_of_eq e)
  have hmain := caseB_design_smallT hP.hR hP.hh hP.hε D Q hP.hη σ Reg hCσ hReg hσt hσLip hσn hA
    hFK₀ hσK hK₀B hEK hFL₀ hσL hL₀B
    hEL hPT hΛ hP.hκd hBEK hBEL hsK hsL hH₀ hD hDSK hDSL hβ hneK₀ hneL₀ hdK₀' hdL₀' hθδ
    hRegK₀ hRegL₀
  -- back to K and L
  have eK : designSelT D Q σ c k K₀ = designSelT D Q σ c k K + -x₀ :=
    designSelT_translate D Q σ hσt c k K (-x₀) hK.ne
  have eL : designSelT D Q σ c k L₀ = designSelT D Q σ c k L + -x₀ :=
    designSelT_translate D Q σ hσt c k L (-x₀) hL.ne
  have e0 : designSelT D Q σ c k K - designSelT D Q σ c k L =
      gapSelT Q σ (designProj D k K₀ t) K₀ - gapSelT Q σ (designProj D k L₀ t') L₀ := by
    have h1 : designSelT D Q σ c k K₀ = gapSelT Q σ (designProj D k K₀ t) K₀ := by
      unfold designSelT; rw [htK₀]
    have h2 : designSelT D Q σ c k L₀ = gapSelT Q σ (designProj D k L₀ t') L₀ := by
      unfold designSelT; rw [htL₀]
    rw [← h1, ← h2, eK, eL]; abel
  rw [e0]
  refine hmain.trans ?_
  rw [mul_comm (CBT k n η Cσ cn c κ κd Θ β₀ s) δ]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  have ec : (16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)) = c1F k n := rfl
  rw [ec]
  have hρδ : (1 - κ) * ρ ≤ ρ - δ := by
    linarith only [hδκ, show (1 - κ) * ρ = ρ - κ * ρ by ring]
  have hα := alphaF_le hs0 hc₁ hρ hr0 hRF hrK hRFκ
  have hW : 2 * RF + accA s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF ≤
      (2 * κ + accA s (r1F k n c κ κd) 1 κ) * ρ := by
    have h1 := accA_le hs0 hr0 hRF (ρ' := 1 * ρ) (by rw [one_mul]; exact hρ) hrK hRFκ
      (le_of_eq (one_mul ρ))
    rw [accA_homog' s _ 1 κ hρ one_ne_zero] at h1
    linarith only [h1, hRFκ, show (2 * κ + accA s (r1F k n c κ κd) 1 κ) * ρ =
      2 * (κ * ρ) + accA s (r1F k n c κ κd) 1 κ * ρ by ring]
  have hW' : 2 * (RF + δ) + accA s (24 * k * Real.sqrt (n + 2) * (RF + δ) + κd * t' / 200)
      (ρ - δ) (RF + δ) ≤ (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) * ρ := by
    have h1 := accA_le hs0 hr0' (by linarith) (ρ' := (1 - κ) * ρ) (by positivity) hrL
      (show RF + δ ≤ 2 * κ * ρ by linarith) hρδ
    rw [accA_homog' s _ (1 - κ) (2 * κ) hρ h1κ.ne'] at h1
    linarith only [h1, hRFκ, hδκ, show (2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ)) * ρ
      = 2 * (2 * κ * ρ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) * ρ by ring]
  have hDm : 2 * (Θ * t) ≤ 2 * Θ * (c * (1 + κ)) * ρ := by
    have := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ] : (0 : ℝ) ≤ 2 * Θ)
    linarith only [this, show 2 * Θ * (c * (1 + κ) * ρ) = 2 * Θ * (c * (1 + κ)) * ρ by ring,
      show 2 * (Θ * t) = 2 * Θ * t by ring]
  have hα0 : 0 ≤ alphaF s (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) ρ RF (c1F k n) := by
    unfold alphaF; positivity
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hP.hη)
  have hacc1 := accA_nonneg hs0 hr0 hρ hRF
  have hacc2 := accA_nonneg hs0 hr0' (show 0 < ρ - δ by linarith) (show 0 ≤ RF + δ by linarith)
  have hβ' : 0 < β₀ * (1 - κ) * ρ := hβ
  have hεθ : 0 ≤ κ * thetaF s (r1F k n c κ κd) 1 (c1F k n) := by
    have := hP.hκ
    have : 0 ≤ thetaF s (r1F k n c κ κd) 1 (c1F k n) := by
      have := hP.hκd
      have : 0 ≤ r1F k n c κ κd := by unfold r1F; positivity
      unfold thetaF; positivity
    positivity
  have hL1 := lipBT_mono (β := β₀ * (1 - κ) * ρ) (β' := β₀ * (1 - κ) * ρ)
    (e := 2 * ((k + n : ℕ) : ℝ) * η) (ε := κ * thetaF s (r1F k n c κ κd) 1 (c1F k n))
    hcq hCσ hcn hα0 hθ0
    (by linarith) (by linarith) (by have := hP.hΘ; positivity) (by have := hP.hη; positivity)
    (by positivity) hβ' hα hθ hW hW' hDm
    (le_of_eq (show (1 + s) * (2 * (2 * κ * ρ)) = (1 + s) * (2 * (2 * κ)) * ρ by ring)) le_rfl hεθ
  rw [show β₀ * (1 - κ) * ρ = β₀ * (1 - κ) * ρ from rfl,
    lipBT_homog _ _ _ _ _ _ _ _ _ _ _ _ hρ (by have := hP.hβ₀; positivity)] at hL1
  unfold lipFrameT CBT
  exact hL1

end CaseBRegime

section Final

variable {R : ℕ} {h ε η : ℝ}

lemma s_nonneg {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s) : 0 ≤ s := by
  refine le_trans ?_ hP.hs1
  have := hP.hκ; have := hP.hc; have := hP.hκd; positivity

lemma proxA_nonneg {m : ℕ} {η s κ κd Λ : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (hκ : 0 < κ)
    (hκd : 0 ≤ κd) (hΛ : 0 ≤ Λ) : 0 ≤ proxA m k n η s κ κd Λ := by
  unfold proxA proxB
  have hc := steinerConst_nonneg m
  have ha := accA_nonneg hs (show 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd / 200 by
    positivity) one_pos hκ.le
  positivity

lemma CB_nonneg {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s) :
    0 ≤ CB k n η c κ κd Θ β₀ s := by
  have hs := s_nonneg hP
  have hκ0 := hP.hκ; have := hP.hc; have := hP.hκd; have := hP.hη; have := hP.hβ₀
  have hΘ : 0 ≤ Θ := by linarith [hP.hΘ]
  have h1κ : 0 < 1 - κ := by linarith [hP.hκ1]
  have hr1 : 0 ≤ r1F k n c κ κd := by unfold r1F; positivity
  have hr2 : 0 ≤ r2F k n c κ κd := by unfold r2F; positivity
  have hc₁ : 0 ≤ c1F k n := by unfold c1F; positivity
  have hθ : 0 ≤ thetaF s (r1F k n c κ κd) 1 (c1F k n) := by unfold thetaF; positivity
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (by positivity)
  have hα : 0 ≤ alphaF s (r1F k n c κ κd) 1 κ (c1F k n) := by unfold alphaF; positivity
  have hW : 0 ≤ 2 * κ + accA s (r1F k n c κ κd) 1 κ := by
    have := accA_nonneg hs hr1 one_pos hκ0.le; positivity
  have hW' : 0 ≤ 2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) := by
    have := accA_nonneg hs hr2 h1κ (by positivity : (0 : ℝ) ≤ 2 * κ); positivity
  have hL := lipB_nonneg hcq hα hθ hW hW'
    (by positivity : (0 : ℝ) ≤ 2 * Θ * (c * (1 + κ))) (by positivity : (0 : ℝ) ≤ 2 * ((k + n : ℕ) : ℝ) * η)
    (by positivity : (0 : ℝ) ≤ (1 + s) * (2 * (2 * κ))) (by positivity : (0 : ℝ) < β₀ * (1 - κ))
  unfold CB; exact hL

set_option maxHeartbeats 2000000 in
/-- **Theorem 10.4(ii), Case A, on the regime**: `|s(J) - st(J)| ≤ (proxA/κ) δ` when `κ ρ < δ`. -/
theorem prox_regime (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {J : CompactConvex (k + n)} (hJ : GapRegime D Q c κ Θ β₀ J)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρ RF : ℝ} {x₀ : Fin (k + n) → ℝ} {emin : Fin k → ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J)) (hRFκ : RF ≤ κ * ρ)
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA J) emin ≤ 2 * ρ)
    (hx₀ : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) {δ : ℝ} (hδκ : κ * ρ < δ) :
    eucNorm (designSel D Q c k J - steinerPoint J) ≤
      proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ * δ := by
  have hk := hF.hk
  have hρ := hF.hρ
  have hRF := hF.hRF
  have hc := hP.hc
  have hκ := hP.hκ
  obtain ⟨hρlo, hρhi⟩ := rho_window hA hF hRFκ hemin hw
  set t := tsel c k J with htd
  have hte : t = c * rho J k := rfl
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hρlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]; exact mul_le_mul_of_nonneg_left hρhi hc.le
  have ht : 0 < t := (mul_pos hc hρ).trans_le ht_lo
  set J₀ := translateCC J (-x₀) with hJ₀
  have htJ₀ : tsel c k J₀ = t := tsel_translate c k J (-x₀)
  have hFJ₀ := frameHyp_translate hA hF (-x₀)
  have hJ₀B : ∀ p ∈ J₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  obtain ⟨hE, hBE⟩ := design_conds hA hk ht hP.hΘ hJ₀B hP.hE1 hP.hBE1 hP.hκd
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) (mul_pos hc hρ)
      (by linarith only [hRFκ]) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hσ := sigma_mono hq2 hP.hσ1
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  have hrK : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤ r1F k n c κ κd * ρ := by
    unfold r1F
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 : κd * t / 200 ≤ κd * (c * (1 + κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + κd * (c * (1 + κ) * ρ) / 200 := by ring
    rw [e]; linarith only [h1, h2]
  have hsK : (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) / (2 * ρ) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hP.hs1 (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 * (2 * ρ) =
        r1F k n c κ κd * ρ := by unfold r1F; field_simp; ring
    linarith only [h1, e, hrK]
  have hne₀ := designSel_slice_translate D Q c k J (-x₀) hJ.ne
  rw [htJ₀] at hne₀
  have hprox := prox_design hP.hR hP.hh hP.hε D Q hA hFJ₀ hσ hJ₀B hE hP.hκd hBE hsK
    (diam_of_bound hJ₀B) hne₀
  have hDm : 2 * (Θ * t) ≤ 2 * (Θ * (c * (1 + κ))) * ρ := by
    have := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ] : (0 : ℝ) ≤ 2 * Θ)
    linarith only [this, show 2 * Θ * (c * (1 + κ) * ρ) = 2 * (Θ * (c * (1 + κ))) * ρ by ring,
      show 2 * (Θ * t) = 2 * Θ * t by ring]
  have hle := proxB_le (m := k + n) (k := k) (n := n) (Λ := Θ * (c * (1 + κ))) hP.hη
    (s_nonneg hP) hκ hP.hκd hρ hRF hRFκ ht.le (by linarith only [hF.htρ, hρ])
    (by have := hP.hΘ; positivity) hDm hδκ
  have e1 : designSel D Q c k J₀ = designSel D Q c k J + -x₀ :=
    designSel_translate D Q c k J (-x₀) hJ.ne
  have e2 : steinerPoint J₀ = steinerPoint J + -x₀ := steinerPoint_translate J (-x₀)
  have e3 : designSel D Q c k J₀ = gapSel Q (designProj D k J₀ t) J₀ := by
    unfold designSel; rw [htJ₀]
  have e : designSel D Q c k J - steinerPoint J =
      gapSel Q (designProj D k J₀ t) J₀ - steinerPoint J₀ := by
    rw [← e3, e1, e2]; abel
  rw [e]
  exact hprox.trans hle

/-- **Theorem 10.4(ii)** for the selector `designSel` on the general-position regime:
`|s(K) - s(L)| ≤ (C_B + 2 C_A/κ + c_m) d_H(K, L)`, the constant depending only on the
parameters. -/
theorem designSel_lipschitz (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {K L : CompactConvex (k + n)} (hK : GapRegime D Q c κ Θ β₀ K)
    (hL : GapRegime D Q c κ Θ β₀ L) {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) :
    eucNorm (designSel D Q c k K - designSel D Q c k L) ≤
      (CB k n η c κ κd Θ β₀ s + 2 * (proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ) +
        steinerConst (k + n)) * δ := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, hFK, hRFK, heK, hwK, hxK⟩ := hK.frame
  obtain ⟨A', hA', aF', ρ', RF', x₀', emin', hFL, hRFL, heL, hwL, hxL⟩ := hL.frame
  have hκ := hP.hκ
  have hCB := CB_nonneg hP
  have hPA : 0 ≤ proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ :=
    div_nonneg (proxA_nonneg hP.hη (s_nonneg hP) hκ hP.hκd
      (by have := hP.hΘ; have := hP.hc; positivity)) hκ.le
  have hcm := steinerConst_nonneg (k + n)
  have hextra : 0 ≤ (2 * (proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ) +
      steinerConst (k + n)) * δ := by positivity
  by_cases h1 : δ ≤ κ * ρ
  · have := caseB_regime D Q hP hK hL hA hFK hRFK heK hwK hxK hδ hH h1
    nlinarith
  by_cases h2 : δ ≤ κ * ρ'
  · have := caseB_regime D Q hP hL hK hA' hFL hRFL heL hwL hxL hδ hH.symm h2
    rw [eucNorm_sub_rev] at this
    nlinarith
  push_neg at h1 h2
  have pK := prox_regime D Q hP hK hA hFK hRFK heK hwK hxK h1
  have pL := prox_regime D Q hP hL hA' hFL hRFL heL hwL hxL h2
  have hA2 : eucNorm (designSel D Q c k K - designSel D Q c k L) ≤
      proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ * δ + steinerConst (k + n) * δ +
        proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ * δ := caseA Q hδ hH pK pL
  have hCBδ : 0 ≤ CB k n η c κ κd Θ β₀ s * δ := mul_nonneg hCB hδ
  have e : (CB k n η c κ κd Θ β₀ s + 2 * (proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ) +
      steinerConst (k + n)) * δ = CB k n η c κ κd Θ β₀ s * δ +
      proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ * δ + steinerConst (k + n) * δ +
      proxA (k + n) k n η s κ κd (Θ * (c * (1 + κ))) / κ * δ := by ring
  rw [e]; linarith only [hA2, hCBδ]

lemma proxAT_nonneg {m : ℕ} {η cp s κ κd Λ : ℝ} (hη : 0 ≤ η) (hcp : 0 ≤ cp) (hs : 0 ≤ s)
    (hκ : 0 < κ) (hκd : 0 ≤ κd) (hΛ : 0 ≤ Λ) : 0 ≤ proxAT m k n η cp s κ κd Λ := by
  have ha := accA_nonneg hs (show 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd / 200 by
    positivity) one_pos hκ.le
  have hc := steinerConst_nonneg m
  unfold proxAT proxBT
  positivity

lemma CBT_nonneg {c κ κd Θ β₀ s Cσ cn : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hCσ : 0 ≤ Cσ) (hcn : 0 ≤ cn) : 0 ≤ CBT k n η Cσ cn c κ κd Θ β₀ s := by
  have hs := s_nonneg hP
  have hκ0 := hP.hκ; have := hP.hc; have := hP.hκd; have := hP.hη; have := hP.hβ₀
  have hΘ : 0 ≤ Θ := by linarith [hP.hΘ]
  have h1κ : 0 < 1 - κ := by linarith [hP.hκ1]
  have hr1 : 0 ≤ r1F k n c κ κd := by unfold r1F; positivity
  have hr2 : 0 ≤ r2F k n c κ κd := by unfold r2F; positivity
  have hc₁ : 0 ≤ c1F k n := by unfold c1F; positivity
  have hθ : 0 ≤ thetaF s (r1F k n c κ κd) 1 (c1F k n) := by unfold thetaF; positivity
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (by positivity)
  have hα : 0 ≤ alphaF s (r1F k n c κ κd) 1 κ (c1F k n) := by unfold alphaF; positivity
  have hW : 0 ≤ 2 * κ + accA s (r1F k n c κ κd) 1 κ := by
    have := accA_nonneg hs hr1 one_pos hκ0.le; positivity
  have hW' : 0 ≤ 2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) := by
    have := accA_nonneg hs hr2 h1κ (by positivity : (0 : ℝ) ≤ 2 * κ); positivity
  have hL := lipBT_nonneg hcq hCσ hcn hα hθ hW hW'
    (by positivity : (0 : ℝ) ≤ 2 * Θ * (c * (1 + κ))) (by positivity : (0 : ℝ) ≤ 2 * ((k + n : ℕ) : ℝ) * η)
    (by positivity : (0 : ℝ) ≤ (1 + s) * (2 * (2 * κ))) (by positivity : (0 : ℝ) < β₀ * (1 - κ))
    (mul_nonneg hκ0.le hθ)
  unfold CBT; exact hL

set_option maxHeartbeats 2000000 in
/-- **Theorem 10.4(ii), Case A, on the regime, general tail.** -/
theorem prox_regimeT (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (Reg : CompactConvex (k + n) → Prop)
    {cp : ℝ} (hcp : 0 ≤ cp)
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), σ (translateCC S a) = σ S + a)
    (hσp : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' → EucDiamLe S D' →
      eucNorm (σ S - steinerPoint S) ≤ cp * D')
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {J : CompactConvex (k + n)} (hJ : GapCore D Q c β₀ J)
    {A : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hA : IsOrthMat A) {aF : Fin n → ℝ}
    {ρ RF : ℝ} {x₀ : Fin (k + n) → ℝ} {emin : Fin k → ℝ}
    (hF : FrameHyp (rotCC A hA J) aF ρ RF (tsel c k J)) (hRFκ : RF ≤ κ * ρ)
    (hemin : eucNorm emin = 1) (hw : ewid (rotCC A hA J) emin ≤ 2 * ρ)
    (hx₀ : ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) {δ : ℝ} (hδκ : κ * ρ < δ)
    (hRegJ : ∀ h, Reg (sliceCCP (designProj D k J (tsel c k J))
      (basePoint Q (designProj D k J (tsel c k J)) J) J h)) :
    eucNorm (designSelT D Q σ c k J - steinerPoint J) ≤
      proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ * δ := by
  have hk := hF.hk
  have hρ := hF.hρ
  have hRF := hF.hRF
  have hc := hP.hc
  have hκ := hP.hκ
  obtain ⟨hρlo, hρhi⟩ := rho_window hA hF hRFκ hemin hw
  set t := tsel c k J with htd
  have hte : t = c * rho J k := rfl
  have ht_lo : c * ρ ≤ t := by rw [hte]; exact mul_le_mul_of_nonneg_left hρlo hc.le
  have ht_hi : t ≤ c * (1 + κ) * ρ := by
    rw [hte, mul_assoc]; exact mul_le_mul_of_nonneg_left hρhi hc.le
  have ht : 0 < t := (mul_pos hc hρ).trans_le ht_lo
  set J₀ := translateCC J (-x₀) with hJ₀
  have htJ₀ : tsel c k J₀ = t := tsel_translate c k J (-x₀)
  have hFJ₀ := frameHyp_translate hA hF (-x₀)
  have hJ₀B : ∀ p ∈ J₀.carrier, eucNorm p ≤ Θ * t := bound_translate hx₀
  obtain ⟨hE, hBE⟩ := design_conds hA hk ht hP.hΘ hJ₀B hP.hE1 hP.hBE1 hP.hκd
  have hq2 : 2 * RF / t ≤ 2 * κ / c := by
    have := ratio_le (x := 2 * RF) (X := 2 * κ * ρ) (by positivity) (mul_pos hc hρ)
      (by linarith only [hRFκ]) ht_lo
    rwa [show 2 * κ * ρ / (c * ρ) = 2 * κ / c by field_simp; ring] at this
  have hσ := sigma_mono hq2 hP.hσ1
  have hsq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
  have hrK : 24 * k * Real.sqrt (n + 2) * RF + κd * t / 200 ≤ r1F k n c κ κd * ρ := by
    unfold r1F
    have h1 := mul_le_mul_of_nonneg_left hRFκ hsq
    have h2 : κd * t / 200 ≤ κd * (c * (1 + κ) * ρ) / 200 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_hi hP.hκd) (by norm_num)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) * ρ =
        24 * k * Real.sqrt (n + 2) * (κ * ρ) + κd * (c * (1 + κ) * ρ) / 200 := by ring
    rw [e]; linarith only [h1, h2]
  have hsK : (24 * k * Real.sqrt (n + 2) * RF + κd * t / 200) / (2 * ρ) ≤ s := by
    rw [div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_right hP.hs1 (by linarith : (0 : ℝ) ≤ 2 * ρ)
    have e : (24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd * (c * (1 + κ)) / 200) / 2 * (2 * ρ) =
        r1F k n c κ κd * ρ := by unfold r1F; field_simp; ring
    linarith only [h1, e, hrK]
  have hne₀ := designSel_slice_translate D Q c k J (-x₀) hJ.ne
  have hRegJ₀ := designSel_reg_translate D Q c k J (-x₀) Reg hReg hRegJ
  rw [htJ₀] at hne₀ hRegJ₀
  have hprox := prox_designT hP.hR hP.hh hP.hε D Q σ Reg hσp hA hFJ₀ hσ hJ₀B hE hP.hκd hBE hsK
    (diam_of_bound hJ₀B) hne₀ hRegJ₀
  have hDm : 2 * (Θ * t) ≤ 2 * (Θ * (c * (1 + κ))) * ρ := by
    have := mul_le_mul_of_nonneg_left ht_hi (by linarith [hP.hΘ] : (0 : ℝ) ≤ 2 * Θ)
    linarith only [this, show 2 * Θ * (c * (1 + κ) * ρ) = 2 * (Θ * (c * (1 + κ))) * ρ by ring,
      show 2 * (Θ * t) = 2 * Θ * t by ring]
  have hle := proxBT_le (m := k + n) (k := k) (n := n) (Λ := Θ * (c * (1 + κ))) hP.hη hcp
    (s_nonneg hP) hκ hP.hκd hρ hRF hRFκ ht.le (by linarith only [hF.htρ, hρ])
    (by have := hP.hΘ; positivity) hDm hδκ
  have e1 : designSelT D Q σ c k J₀ = designSelT D Q σ c k J + -x₀ :=
    designSelT_translate D Q σ hσt c k J (-x₀) hJ.ne
  have e2 : steinerPoint J₀ = steinerPoint J + -x₀ := steinerPoint_translate J (-x₀)
  have e3 : designSelT D Q σ c k J₀ = gapSelT Q σ (designProj D k J₀ t) J₀ := by
    unfold designSelT; rw [htJ₀]
  have e : designSelT D Q σ c k J - steinerPoint J =
      gapSelT Q σ (designProj D k J₀ t) J₀ - steinerPoint J₀ := by
    rw [← e3, e1, e2]; abel
  rw [e]
  exact hprox.trans hle

/-- **Theorem 10.4(ii) for the step with a general tail**: on `GapRegime0`, with both slices
in the tail's class `Reg`, `|s_σ(K) - s_σ(L)| ≤ (C_B(C_σ, c_n) + 2 C_A(c_p)/κ + c_m) d_H(K, L)`. -/
theorem designSelT_lipschitz (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (σ : CompactConvex (k + n) → Fin (k + n) → ℝ) (Reg : CompactConvex (k + n) → Prop)
    {Cσ cn cp : ℝ} (hCσ : 0 ≤ Cσ) (hcn : 0 ≤ cn) (hcp : 0 ≤ cp)
    (hReg : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), Reg S → Reg (translateCC S a))
    (hσt : ∀ (S : CompactConvex (k + n)) (a : Fin (k + n) → ℝ), σ (translateCC S a) = σ S + a)
    (hσLip : ∀ (S S' : CompactConvex (k + n)) (d : ℝ), Reg S → Reg S' → 0 ≤ d →
      EucHausdorffLe S S' d → eucNorm (σ S - σ S') ≤ Cσ * d)
    (hσn : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' →
      (∀ z ∈ S.carrier, eucNorm z ≤ D') → EucDiamLe S D' → eucNorm (σ S) ≤ cn * D')
    (hσp : ∀ S : CompactConvex (k + n), Reg S → ∀ D' : ℝ, 0 ≤ D' → EucDiamLe S D' →
      eucNorm (σ S - steinerPoint S) ≤ cp * D')
    {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    {K L : CompactConvex (k + n)} (hK : GapRegime0 D Q c κ Θ β₀ K)
    (hL : GapRegime0 D Q c κ Θ β₀ L) {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ)
    (hRegK : ∀ h, Reg (sliceCCP (designProj D k K (tsel c k K))
      (basePoint Q (designProj D k K (tsel c k K)) K) K h))
    (hRegL : ∀ h, Reg (sliceCCP (designProj D k L (tsel c k L))
      (basePoint Q (designProj D k L (tsel c k L)) L) L h)) :
    eucNorm (designSelT D Q σ c k K - designSelT D Q σ c k L) ≤
      (CBT k n η Cσ cn c κ κd Θ β₀ s +
        2 * (proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ) +
        steinerConst (k + n)) * δ := by
  obtain ⟨A, hA, aF, ρ, RF, x₀, emin, hFK, hRFK, heK, hwK, hxK⟩ := hK.frame
  obtain ⟨A', hA', aF', ρ', RF', x₀', emin', hFL, hRFL, heL, hwL, hxL⟩ := hL.frame
  have hκ := hP.hκ
  have hCB := CBT_nonneg hP hCσ hcn
  have hPA : 0 ≤ proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ :=
    div_nonneg (proxAT_nonneg hP.hη hcp (s_nonneg hP) hκ hP.hκd
      (by have := hP.hΘ; have := hP.hc; positivity)) hκ.le
  have hcm := steinerConst_nonneg (k + n)
  have hextra : 0 ≤ (2 * (proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ) +
      steinerConst (k + n)) * δ := by positivity
  by_cases h1 : δ ≤ κ * ρ
  · have := caseB_regimeT D Q σ Reg hCσ hcn hReg hσt hσLip hσn hP hK.core hL.core hA hFK hRFK heK
      hwK hxK hδ hH h1 hRegK hRegL
    nlinarith
  by_cases h2 : δ ≤ κ * ρ'
  · have := caseB_regimeT D Q σ Reg hCσ hcn hReg hσt hσLip hσn hP hL.core hK.core hA' hFL hRFL heL
      hwL hxL hδ hH.symm h2 hRegL hRegK
    rw [eucNorm_sub_rev] at this
    nlinarith
  push_neg at h1 h2
  have pK := prox_regimeT D Q σ Reg hcp hReg hσt hσp hP hK.core hA hFK hRFK heK hwK hxK h1 hRegK
  have pL := prox_regimeT D Q σ Reg hcp hReg hσt hσp hP hL.core hA' hFL hRFL heL hwL hxL h2 hRegL
  have hA2 : eucNorm (designSelT D Q σ c k K - designSelT D Q σ c k L) ≤
      proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ * δ + steinerConst (k + n) * δ +
        proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ * δ := caseAT Q σ hδ hH pK pL
  have hCBδ : 0 ≤ CBT k n η Cσ cn c κ κd Θ β₀ s * δ := mul_nonneg hCB hδ
  have e : (CBT k n η Cσ cn c κ κd Θ β₀ s + 2 * (proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ) +
      steinerConst (k + n)) * δ = CBT k n η Cσ cn c κ κd Θ β₀ s * δ +
      proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ * δ + steinerConst (k + n) * δ +
      proxAT (k + n) k n η cp s κ κd (Θ * (c * (1 + κ))) / κ * δ := by ring
  rw [e]; linarith only [hA2, hCBδ]

end Final

section Dimension

/-- The dimension-only Case B bound, in terms of `cq` and `α`. -/
noncomputable def Lstar (cq α : ℝ) : ℝ :=
  (cq * (α + 1) + α + 2) + 2 +
    cq * ((cq * (α + 1) + α + 6) + 2 * (2 + (cq * (α + 1) + α + 6) + (cq * (α + 1) + α + 2)))

lemma lipB_le_Lstar {cq α θ W W' D e DS β : ℝ} (hcq : 0 ≤ cq) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hW' : 0 ≤ W') (hD : 0 ≤ D) (he : 0 ≤ e) (hDS : 0 ≤ DS) (hβ : 0 < β)
    (h1 : θ * W ≤ 1) (h2 : θ * (e * D) ≤ 1) (h3 : θ * DS ≤ 1) (h4 : W ≤ β) (h5 : W' ≤ β)
    (h6 : e ≤ 1) : lipB cq α θ W W' D e DS β ≤ Lstar cq α := by
  have hWβ : W / β ≤ 1 := (div_le_one hβ).mpr h4
  have hW'β : W' / β ≤ 1 := (div_le_one hβ).mpr h5
  have hWβ0 : 0 ≤ W / β := div_nonneg hW hβ.le
  have hW'β0 : 0 ≤ W' / β := div_nonneg hW' hβ.le
  set C0 := cq * (α + 1) + α + 2 with hC0
  have hCb : cbB cq α θ 1 W D e ≤ C0 := by
    unfold cbB
    have : θ * (W + e * D) = θ * W + θ * (e * D) := by ring
    rw [hC0, this]; nlinarith
  have hCb0 : 0 ≤ cbB cq α θ 1 W D e := by unfold cbB; positivity
  have hd1 : d1B θ 1 DS W' β (cbB cq α θ 1 W D e) ≤ C0 + 4 := by
    unfold d1B
    rw [mul_div_assoc]
    have hX : 0 ≤ cbB cq α θ 1 W D e + 1 + θ * DS := by positivity
    have := mul_le_mul_of_nonneg_left hW'β hX
    linarith
  have hd10 : 0 ≤ d1B θ 1 DS W' β (cbB cq α θ 1 W D e) := by unfold d1B; positivity
  have hd2 : d2L θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e)) ≤
      2 * (2 + (C0 + 4) + C0) := by
    unfold d2L
    rw [mul_div_assoc]
    have hX : 0 ≤ 1 + θ * DS + d1B θ 1 DS W' β (cbB cq α θ 1 W D e) + cbB cq α θ 1 W D e := by
      positivity
    have := mul_le_mul_of_nonneg_left hWβ hX
    linarith
  have hDSe : θ * ((1 + e) * DS) ≤ 2 := by
    have : θ * ((1 + e) * DS) = θ * DS + e * (θ * DS) := by ring
    rw [this]; nlinarith
  unfold lipB Lstar
  rw [← hC0]
  have h7 : cq * (d1B θ 1 DS W' β (cbB cq α θ 1 W D e) +
      d2L θ DS W β (cbB cq α θ 1 W D e) (d1B θ 1 DS W' β (cbB cq α θ 1 W D e))) ≤
      cq * ((C0 + 4) + 2 * (2 + (C0 + 4) + C0)) := mul_le_mul_of_nonneg_left (by linarith) hcq
  have e8 : C0 + 4 = cq * (α + 1) + α + 6 := by rw [hC0]; ring
  rw [e8] at h7
  linarith

lemma Lstar_mono {cq cq' α α' : ℝ} (hcq : 0 ≤ cq) (hα : 0 ≤ α) (h1 : cq ≤ cq') (h2 : α ≤ α') :
    Lstar cq α ≤ Lstar cq' α' := by
  have := hcq.trans h1; have := hα.trans h2
  unfold Lstar; gcongr

/-- The Case A factor `a₀` with `accA ≤ a₀ κ`. -/
noncomputable def a0F (k n : ℕ) : ℝ := 2 * (24 * k * Real.sqrt (n + 2) + 1 / 200) + 5

/-- **The dimension-only constant** of Theorem 10.4(ii). -/
noncomputable def Kdim (k n : ℕ) : ℝ :=
  Lstar (steinerConst (k + n) + 1) (9 / 2 * c1F k n) +
    2 * (1 + steinerConst (k + n) + (steinerConst (k + n) + 2) * a0F k n + 4 + 2) +
    steinerConst (k + n)

lemma accA_le_a0 {s κ κd : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 < κ) (hκd : 0 ≤ κd)
    (hκdκ : κd ≤ κ) (hr1 : 24 * k * Real.sqrt (n + 2) * κ + κd / 200 ≤ 1) :
    accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ ≤ a0F k n * κ := by
  unfold accA a0F
  set r := 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κd / 200 with hr
  have hr0 : 0 ≤ r := by positivity
  have hrκ : r ≤ (24 * k * Real.sqrt (n + 2) + 1 / 200) * κ := by
    rw [hr]; nlinarith
  have hq : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) + 1 / 200 := by positivity
  have h1 : (1 + s) * r ≤ 2 * ((24 * k * Real.sqrt (n + 2) + 1 / 200) * κ) :=
    mul_le_mul (by linarith) hrκ hr0 (by norm_num)
  have h2 : (1 + 2 * s * (1 + s)) * (r / (2 * 1)) * (2 * κ) ≤ 5 * κ := by
    have e : (1 + 2 * s * (1 + s)) * (r / (2 * 1)) * (2 * κ) = (1 + 2 * s * (1 + s)) * r * κ := by
      ring
    rw [e]
    have h3 : (1 + 2 * s * (1 + s)) * r ≤ 5 * 1 :=
      mul_le_mul (by nlinarith) hr1 hr0 (by norm_num)
    nlinarith
  nlinarith

/-- The Case A constant is dimension-only under `κ_d ≤ κ`, `4 m η Λ ≤ κ`, `2 m η ≤ 1`. -/
lemma proxA_le {m : ℕ} {η s κ κd Λ : ℝ} (hη : 0 ≤ η) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 < κ)
    (hκd : 0 ≤ κd) (hκdκ : κd ≤ κ) (hr1 : 24 * k * Real.sqrt (n + 2) * κ + κd / 200 ≤ 1)
    (hΛ : 2 * (m : ℝ) * η * (2 * Λ) ≤ κ) (hmη : 2 * (m : ℝ) * η ≤ 1) :
    proxA m k n η s κ κd Λ / κ ≤
      1 + steinerConst m + (steinerConst m + 2) * a0F k n + 4 + 2 := by
  have ha := accA_le_a0 (k := k) (n := n) hs hs1 hκ hκd hκdκ hr1
  have hc := steinerConst_nonneg m
  rw [div_le_iff₀ hκ]
  unfold proxA proxB
  set a := accA s (24 * k * Real.sqrt (n + 2) * κ + κd / 200) 1 κ
  have h1 : 2 * (m : ℝ) * η * ((1 + s) * (2 * κ)) ≤ 1 * (2 * (2 * κ)) :=
    mul_le_mul hmη (by nlinarith) (by positivity) zero_le_one
  have h2 : (steinerConst m + 1) * a ≤ (steinerConst m + 1) * (a0F k n * κ) :=
    mul_le_mul_of_nonneg_left ha (by linarith)
  have e : (1 + steinerConst m + (steinerConst m + 2) * a0F k n + 4 + 2) * κ =
      κ + steinerConst m * κ + (steinerConst m + 1) * (a0F k n * κ) + 4 * κ + 2 * κ +
        a0F k n * κ := by ring
  rw [e]
  nlinarith

end Dimension

section DimensionTheorem

variable {R : ℕ} {h ε η : ℝ}

/-- Smallness conditions making the Theorem 10.4(ii) constant depend on `k, n` only. -/
structure GapSmall (k n : ℕ) (η c κ κd Θ β₀ s : ℝ) : Prop where
  hs : s ≤ 1
  hκdκ : κd ≤ κ
  hr1 : 24 * k * Real.sqrt (n + 2) * κ + κd / 200 ≤ 1
  hα : 2 * κ + r1F k n c κ κd ≤ 1
  hηΛ : 2 * ((k + n : ℕ) : ℝ) * η * (2 * (Θ * (c * (1 + κ)))) ≤ κ
  hmη : 2 * ((k + n : ℕ) : ℝ) * η ≤ 1
  hS1 : thetaF s (r1F k n c κ κd) 1 (c1F k n) * (2 * κ + accA s (r1F k n c κ κd) 1 κ) ≤ 1
  hS2 : thetaF s (r1F k n c κ κd) 1 (c1F k n) *
    (2 * ((k + n : ℕ) : ℝ) * η * (2 * Θ * (c * (1 + κ)))) ≤ 1
  hS3 : thetaF s (r1F k n c κ κd) 1 (c1F k n) * ((1 + s) * (2 * (2 * κ))) ≤ 1
  hS4 : 2 * κ + accA s (r1F k n c κ κd) 1 κ ≤ β₀ * (1 - κ)
  hS5 : 2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) ≤ β₀ * (1 - κ)

lemma CB_le_dim {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hS : GapSmall k n η c κ κd Θ β₀ s) :
    CB k n η c κ κd Θ β₀ s ≤ Lstar (steinerConst (k + n) + 1) (9 / 2 * c1F k n) := by
  have hs := s_nonneg hP
  have hκ0 := hP.hκ; have := hP.hc; have := hP.hκd; have := hP.hη; have := hP.hβ₀
  have hΘ : 0 ≤ Θ := by linarith [hP.hΘ]
  have h1κ : 0 < 1 - κ := by linarith [hP.hκ1]
  have hr1 : 0 ≤ r1F k n c κ κd := by unfold r1F; positivity
  have hr2 : 0 ≤ r2F k n c κ κd := by unfold r2F; positivity
  have hc₁ : 0 ≤ c1F k n := by unfold c1F; positivity
  have hθ : 0 ≤ thetaF s (r1F k n c κ κd) 1 (c1F k n) := by unfold thetaF; positivity
  have hcq : 0 ≤ steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η :=
    add_nonneg (steinerConst_nonneg _) (by positivity)
  have hα : 0 ≤ alphaF s (r1F k n c κ κd) 1 κ (c1F k n) := by unfold alphaF; positivity
  have hW : 0 ≤ 2 * κ + accA s (r1F k n c κ κd) 1 κ := by
    have := accA_nonneg hs hr1 one_pos hκ0.le; positivity
  have hW' : 0 ≤ 2 * (2 * κ) + accA s (r2F k n c κ κd) (1 - κ) (2 * κ) := by
    have := accA_nonneg hs hr2 h1κ (by positivity : (0 : ℝ) ≤ 2 * κ); positivity
  have hL := lipB_le_Lstar hcq hα hθ hW hW' (by positivity : (0 : ℝ) ≤ 2 * Θ * (c * (1 + κ)))
    (by positivity : (0 : ℝ) ≤ 2 * ((k + n : ℕ) : ℝ) * η)
    (by positivity : (0 : ℝ) ≤ (1 + s) * (2 * (2 * κ))) (by positivity : (0 : ℝ) < β₀ * (1 - κ))
    hS.hS1 hS.hS2 hS.hS3 hS.hS4 hS.hS5 hS.hmη
  have hcq1 : steinerConst (k + n) + ((k + n : ℕ) : ℝ) * η ≤ steinerConst (k + n) + 1 := by
    linarith [hS.hmη, show (0 : ℝ) ≤ ((k + n : ℕ) : ℝ) * η by positivity]
  have hα1 : alphaF s (r1F k n c κ κd) 1 κ (c1F k n) ≤ 9 / 2 * c1F k n := by
    unfold alphaF
    have h1 : (1 + s) * c1F k n ≤ 2 * c1F k n := mul_le_mul_of_nonneg_right (by linarith [hS.hs]) hc₁
    have h2 : (1 + 2 * s * (1 + s)) * (c1F k n / (2 * 1)) * (2 * κ + r1F k n c κ κd) ≤
        5 * (c1F k n / 2) * 1 := by
      have h3 : 1 + 2 * s * (1 + s) ≤ 5 := by nlinarith [hS.hs]
      have h4 : c1F k n / (2 * 1) = c1F k n / 2 := by norm_num
      rw [h4]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) hS.hα
        (by positivity) (by positivity)
    linarith
  unfold CB
  exact hL.trans (Lstar_mono hcq hα hcq1 hα1)

/-- **Theorem 10.4(ii) with a dimension-only constant.** Under the parameter conditions and the
smallness conditions, `|s(K) - s(L)| ≤ Kdim(k, n) · d_H(K, L)` on the general-position regime;
`Kdim` depends only on `k` and `n` (through `c_m`, the frame-change constant and `√(n+2)`), not on
`Θ`, `β₀`, the bodies or the design. -/
theorem designSel_lipschitz_dim (D : GaussDesignData (k + n) R h ε)
    (Q : RationalDesign (k + n) η) {c κ κd Θ β₀ s : ℝ} (hP : GapParams k n R h ε η c κ κd Θ β₀ s)
    (hS : GapSmall k n η c κ κd Θ β₀ s)
    {K L : CompactConvex (k + n)} (hK : GapRegime D Q c κ Θ β₀ K)
    (hL : GapRegime D Q c κ Θ β₀ L) {δ : ℝ} (hδ : 0 ≤ δ) (hH : EucHausdorffLe K L δ) :
    eucNorm (designSel D Q c k K - designSel D Q c k L) ≤ Kdim k n * δ := by
  refine (designSel_lipschitz D Q hP hK hL hδ hH).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  have h1 := CB_le_dim hP hS
  have h2 := proxA_le (m := k + n) (k := k) (n := n) (Λ := Θ * (c * (1 + κ))) hP.hη (s_nonneg hP)
    hS.hs hP.hκ hP.hκd hS.hκdκ hS.hr1 hS.hηΛ hS.hmη
  unfold Kdim
  linarith

end DimensionTheorem

end GapSelectorTheorem
end DefinableSelector
