import DefinableSelector.StepFamilies

/-!
# The regime predicates and the step selector along definable families

* `dpred_isOrthMat`, `dpred_frameHyp`, `dfn_ewid`, `dpred_ball`: orthogonality, the frame
  hypothesis `ConeFrame.FrameHyp`, base widths and ball containment;
* `dpred_gapCore`, `dpred_gapRegime0`: the regime of the Theorem 10.4 step
  (`GapSelectorTheorem.GapRegime0`; rotated bodies are linear images, `rotCC_eq_matImageCC`);
* `dpred_stepReg`: the step class `GapRecursion.StepReg` for a definable tail class;
* `seldef_stepSel`: the step selector `GapRecursion.stepSel` with a definable tail and class.
-/

open Set Finset FirstOrder FirstOrder.Language Module Matrix

namespace DefinableSelector
namespace RegimeDefinable

open RealDefinability FrameAlignedDefinable WidthDefinable SpectralDefinable StepFamilies
  EuclideanGeometry SpectralGraph ConeFrame ConeFrameDesign RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorLipschitz SelectorScale GapSelectorDesign
  GapSelectorTheorem GapRecursion IntrinsicWidths

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

/-! ### Quantifiers over vectors, reals and matrices -/

section Quant

variable {α : Type} [Finite α]

lemma DPred.exists_vec' {β : Type} [Finite β] {P : (α → ℝ) → (β → ℝ) → Prop}
    (h : DPred L A (fun z : α ⊕ β → ℝ => P (fun a => z (Sum.inl a)) (fun b => z (Sum.inr b)))) :
    DPred L A (fun t => ∃ x : β → ℝ, P t x) :=
  h.exists.congr fun _ => Iff.rfl

lemma DPred.exists_real' {P : (α → ℝ) → ℝ → Prop}
    (h : DPred L A (fun z : α ⊕ Unit → ℝ => P (fun a => z (Sum.inl a)) (z (Sum.inr ())))) :
    DPred L A (fun t => ∃ r : ℝ, P t r) :=
  h.exists.congr fun _ => ⟨fun ⟨w, hw⟩ => ⟨w (), hw⟩, fun ⟨r, hr⟩ => ⟨fun _ => r, hr⟩⟩

lemma DPred.exists_mat' {a b : ℕ} {P : (α → ℝ) → Matrix (Fin a) (Fin b) ℝ → Prop}
    (h : DPred L A (fun z : α ⊕ (Fin a × Fin b) → ℝ =>
      P (fun x => z (Sum.inl x)) (fun i j => z (Sum.inr (i, j))))) :
    DPred L A (fun t => ∃ M, P t M) :=
  h.exists.congr fun _ => ⟨fun ⟨_, hw⟩ => ⟨_, hw⟩, fun ⟨M, hM⟩ => ⟨fun p => M p.1 p.2, hM⟩⟩

end Quant

/-! ### Orthogonality, frames, balls -/

lemma isOrthMat_iff' {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsOrthMat M ↔ (∀ i j, ∑ l, M l i * M l j = (1 : Matrix (Fin N) (Fin N) ℝ) i j) ∧
      (∀ i j, ∑ l, M i l * M j l = (1 : Matrix (Fin N) (Fin N) ℝ) i j) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => by rw [← h1]; simp [Matrix.mul_apply],
      fun i j => by rw [← h2]; simp [Matrix.mul_apply]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Matrix.ext fun i j => by rw [← h1 i j]; simp [Matrix.mul_apply],
      Matrix.ext fun i j => by rw [← h2 i j]; simp [Matrix.mul_apply]⟩

lemma frameHyp_iff {k n : ℕ} {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ} :
    FrameHyp K aF ρ RF t ↔ 1 ≤ k ∧ 1 ≤ n ∧ 0 < ρ ∧ (∀ v, 2 * ρ * eucNorm v ≤ ewid K v) ∧
      ThinF K aF RF ∧ 0 ≤ RF ∧ 0 < t ∧ t ≤ 51 / 100 * ρ ∧
      (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * RF / t)) ^ 2 ≤ 1 / 4 :=
  ⟨fun h => ⟨h.hk, h.hn, h.hρ, h.hbase, h.hthin, h.hRF, h.ht, h.htρ, h.hsmall⟩,
    fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

lemma inPlane_iff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z x : Fin N → ℝ) :
    InPlane M z x ↔ ∀ i, ∑ l, M i l * (x l - z l) = x i - z i := by
  unfold InPlane; rw [funext_iff]; rfl

section Pred

variable (hF : FieldDef L A)
include hF

variable {β : Type} [Fintype β]

omit [Fintype β] in
lemma dpred_isOrthMat [Finite β] {N : ℕ} {M : Fin N → Fin N → (β → ℝ) → ℝ}
    (hM : ∀ a b, DFn L A (M a b)) : DPred L A (fun z => IsOrthMat (fun a b => M a b z)) :=
  ((DPred.forall_fin fun i => DPred.forall_fin fun j => dpred_eq_fn
      (DFn.sum hF univ fun l _ => DFn.mul hF (hM l i) (hM l j)) (dfn_one_apply hF i j)).and
    (DPred.forall_fin fun i => DPred.forall_fin fun j => dpred_eq_fn
      (DFn.sum hF univ fun l _ => DFn.mul hF (hM i l) (hM j l)) (dfn_one_apply hF i j))).congr
    fun _ => (isOrthMat_iff' _).symm

/-- Base widths `w_P(v) = w_K(v, 0)` at a definable direction. -/
lemma dfn_ewid {k n : ℕ} {G : (β → ℝ) → CompactConvex (k + n)} (hG : DFamG L A G)
    {v : Fin k → (β → ℝ) → ℝ} (hv : ∀ j, DFn L A (v j)) :
    DFn L A (fun s => ewid (G s) (fun j => v j s)) :=
  (dfn_cw_at hF hG (fun i => dfn_append_zero hF hv i)).congr fun _ => rfl

/-- Containment in a ball. -/
lemma dpred_ball {N : ℕ} {G : (β → ℝ) → CompactConvex N} (hG : DFamG L A G)
    {x₀ : Fin N → (β → ℝ) → ℝ} (hx : ∀ i, DFn L A (x₀ i)) {r : (β → ℝ) → ℝ} (hr : DFn L A r) :
    DPred L A (fun s => ∀ p ∈ (G s).carrier, eucNorm (p - fun i => x₀ i s) ≤ r s) :=
  ((dpred_mem_at hG (fun b => dfn_var (Sum.inl b)) (fun i => dfn_var (Sum.inr i))).imp
    (dpred_le_fn hF (dfn_eucNorm hF fun i => DFn.sub hF (dfn_var (Sum.inr i))
      ((hx i).comp_vars Sum.inl)) (hr.comp_vars Sum.inl))).forall.congr fun _ => Iff.rfl

/-- **The frame hypothesis** along a definable family. -/
theorem dpred_frameHyp {k n : ℕ} {G : (β → ℝ) → CompactConvex (k + n)} (hG : DFamG L A G)
    {aF : Fin n → (β → ℝ) → ℝ} (haF : ∀ j, DFn L A (aF j))
    {ρ RF τ : (β → ℝ) → ℝ} (hρ : DFn L A ρ) (hRF : DFn L A RF) (hτ : DFn L A τ) :
    DPred L A (fun s => FrameHyp (G s) (fun j => aF j s) (ρ s) (RF s) (τ s)) := by
  have hpos : ∀ {f : (β → ℝ) → ℝ}, DFn L A f → DPred L A (fun s => 0 < f s) := fun hf =>
    (dpred_le_fn hF hf (dfn_zero hF)).not.congr fun _ => not_le
  have hbase : DPred L A (fun s => ∀ v : Fin k → ℝ, 2 * ρ s * eucNorm v ≤ ewid (G s) v) :=
    (dpred_le_fn hF (DFn.mul hF (DFn.mul hF (dconst_of_eq hF 2 (by norm_num) _)
      (hρ.comp_vars Sum.inl))
      (dfn_eucNorm hF fun j => dfn_var (Sum.inr j)))
        (dfn_ewid hF (hG.comp (β := β ⊕ Fin k) (φ := fun b z => z (Sum.inl b))
          fun b => dfn_var _) (v := fun j z => z (Sum.inr j)) fun j => dfn_var _)).forall.congr
      fun _ => Iff.rfl
  have hthin : DPred L A (fun s => ThinF (G s) (fun j => aF j s) (RF s)) :=
    ((dpred_mem_at hG (fun b => dfn_var (Sum.inl b)) (fun i => dfn_var (Sum.inr i))).imp
      (dpred_le_fn hF (dfn_eucNorm hF fun j => DFn.sub hF (dfn_var (Sum.inr (Fin.natAdd k j)))
        ((haF j).comp_vars Sum.inl)) (hRF.comp_vars Sum.inl))).forall.congr fun _ => Iff.rfl
  have hx : DFn L A (fun s => 2 * ((k + 2 : ℕ) : ℝ) * (2 * RF s / τ s)) :=
    DFn.mul hF (dconst_of_eq hF (2 * (k + 2)) (by push_cast; ring) _)
      (DFn.div hF (DFn.mul hF (dconst_of_eq hF 2 (by norm_num) _) hRF) hτ)
  have hsmall : DPred L A (fun s =>
      (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * RF s / τ s)) ^ 2 ≤ 1 / 4) :=
    dpred_le_fn hF (DFn.mul hF (dconst_nat hF n _)
      ((DFn.mul hF hx hx).congr fun _ => (sq _).symm))
      (dconst_of_eq hF (1 / 4) (by norm_num) _)
  exact ((dpred_const_prop (1 ≤ k)).and ((dpred_const_prop (1 ≤ n)).and ((hpos hρ).and
    (hbase.and (hthin.and ((dpred_le_fn hF (dfn_zero hF) hRF).and ((hpos hτ).and
      ((dpred_le_fn hF hτ (DFn.mul hF (dconst_of_eq hF (51 / 100) (by norm_num) _) hρ)).and
        hsmall)))))))).congr
    fun _ => frameHyp_iff.symm

end Pred

/-! ### The regime -/

section Regime

variable {α : Type} [Fintype α] {k n R : ℕ} {h ε η : ℝ} {F : (α → ℝ) → CompactConvex (k + n)}

lemma gapCore_iff (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c β₀ : ℝ) (J : CompactConvex (k + n)) :
    GapCore D Q c β₀ J ↔ (sliceSet (designProj D k J (tsel c k J))
        (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty ∧
      ∀ y, InPlane (1 - designProj D k J (tsel c k J))
          (basePoint Q (designProj D k J (tsel c k J)) J) y →
        eucNorm (y - basePoint Q (designProj D k J (tsel c k J)) J) ≤ β₀ * rho J k →
        y ∈ (matImageCC (1 - designProj D k J (tsel c k J)) J).carrier :=
  ⟨fun h => ⟨h.ne, h.depth⟩, fun h => ⟨h.1, h.2⟩⟩

lemma gapRegime0_iff (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c κ Θ β₀ : ℝ) (J : CompactConvex (k + n)) :
    GapRegime0 D Q c κ Θ β₀ J ↔
      (∃ M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ, IsOrthMat M ∧ ∃ aF : Fin n → ℝ, ∃ ρ : ℝ,
        ∃ RF : ℝ, ∃ x₀ : Fin (k + n) → ℝ, ∃ emin : Fin k → ℝ,
        FrameHyp (matImageCC M J) aF ρ RF (tsel c k J) ∧ RF ≤ κ * ρ ∧ eucNorm emin = 1 ∧
          ewid (matImageCC M J) emin ≤ 2 * ρ ∧
          ∀ p ∈ J.carrier, eucNorm (p - x₀) ≤ Θ * tsel c k J) ∧ GapCore D Q c β₀ J := by
  constructor
  · rintro ⟨⟨M, hM, aF, ρ, RF, x₀, emin, h1, h2, h3, h4, h5⟩, hcore⟩
    rw [rotCC_eq_matImageCC hM] at h1 h4
    exact ⟨⟨M, hM, aF, ρ, RF, x₀, emin, h1, h2, h3, h4, h5⟩, hcore⟩
  · rintro ⟨⟨M, hM, aF, ρ, RF, x₀, emin, h1, h2, h3, h4, h5⟩, hcore⟩
    rw [← rotCC_eq_matImageCC hM] at h1 h4
    exact ⟨⟨M, hM, aF, ρ, RF, x₀, emin, h1, h2, h3, h4, h5⟩, hcore⟩

lemma stepReg_iff (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    (c κ Θ β₀ : ℝ) (Reg : CompactConvex (k + n) → Prop) (J : CompactConvex (k + n)) :
    StepReg D Q c κ Θ β₀ Reg J ↔ GapRegime0 D Q c κ Θ β₀ J ∧
      ((sliceSet (designProj D k J (tsel c k J))
        (basePoint Q (designProj D k J (tsel c k J)) J) J).Nonempty →
        Reg (sliceOr (designProj D k J (tsel c k J))
          (basePoint Q (designProj D k J (tsel c k J)) J) J)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hne => by rw [sliceOr_eq hne]; exact h2 hne⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun hne => by have := h2 hne; rwa [sliceOr_eq hne] at this⟩

variable (hF : FieldDef L A)
include hF

/-- **The slice and depth fields of the regime.** -/
theorem dpred_gapCore (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c β₀ : ℝ} (hc : DConst L A c) (hβ : DConst L A β₀) (hFam : DFamG L A F) :
    DPred L A (fun t => GapCore D Q c β₀ (F t)) := by
  have hP := fun a b => dfn_designProj hF D k hFam (dfn_tsel hF hc k hFam) a b
  have hb := fun i => dfn_basePoint hF Q hFam hP i
  have hne := dpred_slice_ne hF hFam hP hb
  have hQ : ∀ a b, DFn L A (fun t => (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) a b -
      designProj D k (F t) (tsel c k (F t)) a b) :=
    fun a b => DFn.sub hF (dfn_one_apply hF a b) (hP a b)
  have hIm := dfamG_matImage hF hFam hQ
  have hIP := DPred.forall_fin (α := α ⊕ Fin (k + n)) fun i => dpred_eq_fn
    (DFn.sum hF univ fun l _ => DFn.mul hF ((hQ i l).comp_vars Sum.inl)
      (DFn.sub hF (dfn_var (Sum.inr l)) ((hb l).comp_vars Sum.inl)))
    (DFn.sub hF (dfn_var (Sum.inr i)) ((hb i).comp_vars Sum.inl))
  have hN := dpred_le_fn hF (dfn_eucNorm hF fun i => DFn.sub hF (dfn_var (Sum.inr i))
      ((hb i).comp_vars Sum.inl))
    (DFn.mul hF (hβ _) ((dfn_rho hF hFam k).comp_vars Sum.inl))
  have hM := dpred_mem_at hIm (fun a => dfn_var (Sum.inl a)) (fun i => dfn_var (Sum.inr i))
  refine (hne.and (hIP.imp (hN.imp hM)).forall).congr fun t => ?_
  rw [gapCore_iff]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  rw [inPlane_iff]
  exact Iff.rfl

/-- **The regime of the Theorem 10.4 step** along a definable family. -/
theorem dpred_gapRegime0 (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ Θ β₀ : ℝ} (hc : DConst L A c) (hκ : DConst L A κ) (hΘ : DConst L A Θ)
    (hβ : DConst L A β₀) (hFam : DFamG L A F) :
    DPred L A (fun t => GapRegime0 D Q c κ Θ β₀ (F t)) := by
  have hframe : DPred L A (fun t => ∃ M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ, IsOrthMat M ∧
      ∃ aF : Fin n → ℝ, ∃ ρ : ℝ, ∃ RF : ℝ, ∃ x₀ : Fin (k + n) → ℝ, ∃ emin : Fin k → ℝ,
        FrameHyp (matImageCC M (F t)) aF ρ RF (tsel c k (F t)) ∧ RF ≤ κ * ρ ∧
          eucNorm emin = 1 ∧ ewid (matImageCC M (F t)) emin ≤ 2 * ρ ∧
          ∀ p ∈ (F t).carrier, eucNorm (p - x₀) ≤ Θ * tsel c k (F t)) := by
    refine DPred.exists_mat' (DPred.and (dpred_isOrthMat hF fun a b => dfn_var _) ?_)
    refine DPred.exists_vec' (DPred.exists_real' (DPred.exists_real' ?_))
    refine DPred.exists_vec' (DPred.exists_vec' ?_)
    beta_reduce
    have hF6 := hFam.comp (β := (((((α ⊕ (Fin (k + n) × Fin (k + n))) ⊕ Fin n) ⊕ Unit) ⊕ Unit) ⊕
        Fin (k + n)) ⊕ Fin k)
      (φ := fun a z => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))))))
      fun a => dfn_var _
    have hG := dfamG_matImage hF hF6
      (P := fun a b z => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (a, b))))))))
      fun a b => dfn_var _
    have hρ := dfn_var (L := L) (A := A) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))) :
      (((((α ⊕ (Fin (k + n) × Fin (k + n))) ⊕ Fin n) ⊕ Unit) ⊕ Unit) ⊕ Fin (k + n)) ⊕ Fin k)
    have hRF := dfn_var (L := L) (A := A) (Sum.inl (Sum.inl (Sum.inr ())) :
      (((((α ⊕ (Fin (k + n) × Fin (k + n))) ⊕ Fin n) ⊕ Unit) ⊕ Unit) ⊕ Fin (k + n)) ⊕ Fin k)
    have ht := dfn_tsel hF hc k hF6
    exact (dpred_frameHyp hF hG (aF := fun j z => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr j)))))) (fun j => dfn_var _) hρ hRF ht).and
      ((dpred_le_fn hF hRF (DFn.mul hF (hκ _) hρ)).and
      ((dpred_eq_fn (dfn_eucNorm hF (f := fun i z => z (Sum.inr i)) fun i => dfn_var _)
        (dfn_one hF)).and
      ((dpred_le_fn hF (dfn_ewid hF hG (v := fun i z => z (Sum.inr i)) fun i => dfn_var _)
        (DFn.mul hF (dconst_of_eq hF 2 (by norm_num) _) hρ)).and
      (dpred_ball hF hF6 (x₀ := fun i z => z (Sum.inl (Sum.inr i))) (fun i => dfn_var _)
        (DFn.mul hF (hΘ _) ht)))))
  exact (hframe.and (dpred_gapCore hF D Q hc hβ hFam)).congr fun t =>
    (gapRegime0_iff D Q c κ Θ β₀ (F t)).symm

/-- **The step class** for a definable tail class. -/
theorem dpred_stepReg (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {c κ Θ β₀ : ℝ} (hc : DConst L A c) (hκ : DConst L A κ) (hΘ : DConst L A Θ)
    (hβ : DConst L A β₀) {Reg : CompactConvex (k + n) → Prop} (hReg : RegDef L A Reg)
    (hFam : DFamG L A F) : DPred L A (fun t => StepReg D Q c κ Θ β₀ Reg (F t)) := by
  have hP := fun a b => dfn_designProj hF D k hFam (dfn_tsel hF hc k hFam) a b
  have hb := fun i => dfn_basePoint hF Q hFam hP i
  refine ((dpred_gapRegime0 hF D Q hc hκ hΘ hβ hFam).and ((dpred_slice_ne hF hFam hP hb).imp
    (hReg α _ (dfamG_sliceOr hF hFam hP hb)))).congr fun t => ?_
  rw [stepReg_iff]

/-- **The step selector** with a definable tail and a definable tail class. -/
theorem seldef_stepSel (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η)
    {σ : CompactConvex (k + n) → Fin (k + n) → ℝ} (hσ : SelDef L A σ) {c κ Θ β₀ : ℝ}
    (hc : DConst L A c) (hκ : DConst L A κ) (hΘ : DConst L A Θ) (hβ : DConst L A β₀)
    {Reg : CompactConvex (k + n) → Prop} (hReg : RegDef L A Reg) :
    SelDef L A (stepSel D Q σ c κ Θ β₀ Reg) := by
  classical
  intro β _ G hG i
  refine (DFn.ite (dpred_stepReg hF D Q hc hκ hΘ hβ hReg hG)
    (seldef_designSelT hF D Q hσ hc k β G hG i) (dfn_eval hF Q hG i)).congr fun t => ?_
  unfold stepSel
  split_ifs <;> rfl

end Regime

end RegimeDefinable
end DefinableSelector
