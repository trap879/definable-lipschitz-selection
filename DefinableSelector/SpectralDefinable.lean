import DefinableSelector.WidthDefinable
import DefinableSelector.ConeFrameAccuracy

/-!
# Spectral projectors are definable

`SpectralGraph.specProj M θ` is the orthogonal projector onto the span of the eigenvectors of `M`
with eigenvalues above `θ`, defined through a supremum of eigenspaces over all real `μ > θ`.

* `mem_specSub_iff`: a vector lies in `specSub M θ` iff it is a sum of `m` eigenvectors with
  eigenvalues above `θ` (a spanning independent subset of the eigenvectors has at most `m`
  elements; it is padded with zero vectors). No symmetry of `M` is needed.
* `specProj_apply_eq_iff`: the entries of `specProj M θ` are characterized by the two projector
  equations on `specSub M θ` and its orthogonal complement (uniqueness `IsDotProj.unique`).
* `dfn_specProj`: for `A`-definable matrix entries and threshold, every entry of the spectral
  projector is `A`-definable. `dfn_topRayleigh`: the largest Rayleigh quotient is definable.
-/

open Set Finset FirstOrder FirstOrder.Language Module Matrix

namespace DefinableSelector
namespace SpectralDefinable

open RealDefinability FrameAlignedDefinable WidthDefinable EuclideanGeometry SpectralGraph

universe u v

variable {m : ℕ}

/-! ### The spectral subspace in first-order terms -/

/-- Eigenvectors with eigenvalue above `θ` (with the zero vector). -/
def eigAbove (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) : Set (Fin m → ℝ) :=
  {v | ∃ μ, θ < μ ∧ M *ᵥ v = μ • v}

lemma specSub_eq_span (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    specSub M θ = Submodule.span ℝ (eigAbove M θ) := by
  apply le_antisymm
  · exact specSub_le fun μ hμ v hv => Submodule.subset_span ⟨μ, hμ, hv⟩
  · rw [Submodule.span_le]
    rintro v ⟨μ, hμ, hv⟩
    exact eigvec_mem_specSub hμ hv

/-- **The spectral subspace as sums of `m` eigenvectors.** -/
theorem mem_specSub_iff (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) (x : Fin m → ℝ) :
    x ∈ specSub M θ ↔ ∃ (μ : Fin m → ℝ) (V : Fin m → Fin m → ℝ),
      (∀ k, θ < μ k ∧ M *ᵥ V k = μ k • V k) ∧ x = ∑ k, V k := by
  classical
  constructor
  · intro hx
    rw [specSub_eq_span] at hx
    obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent ℝ (eigAbove M θ)
    haveI : Fintype b := hli.setFinite.fintype
    have hcard : Fintype.card b ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]
      have := hli.fintype_card_le_finrank
      rwa [Module.finrank_fin_fun] at this
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
    rw [← hspan] at hx
    have hx' : x ∈ Submodule.span ℝ (Set.range ((↑) : b → Fin m → ℝ)) := by
      rwa [Subtype.range_coe]
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hx'
    have hμ : ∀ s : b, ∃ μ, θ < μ ∧ M *ᵥ (s : Fin m → ℝ) = μ • (s : Fin m → ℝ) :=
      fun s => hbS s.2
    choose μs hμs using hμ
    let V : Fin m → Fin m → ℝ := fun k => ∑ s, if f s = k then c s • (s : Fin m → ℝ) else 0
    let μ : Fin m → ℝ := fun k => if h : ∃ s, f s = k then μs h.choose else θ + 1
    refine ⟨μ, V, fun k => ?_, ?_⟩
    · by_cases h : ∃ s, f s = k
      · have hV : V k = c h.choose • (h.choose : Fin m → ℝ) := by
          show (∑ s, _) = _
          rw [Finset.sum_eq_single h.choose]
          · rw [if_pos h.choose_spec]
          · intro s _ hs
            rw [if_neg]
            intro hfs
            exact hs (f.injective (hfs.trans h.choose_spec.symm))
          · intro hn; exact absurd (Finset.mem_univ _) hn
        have hμk : μ k = μs h.choose := dif_pos h
        refine ⟨hμk ▸ (hμs _).1, ?_⟩
        rw [hV, hμk, mulVec_smul, (hμs _).2, smul_comm]
      · have hV : V k = 0 := by
          show (∑ s, _) = _
          exact Finset.sum_eq_zero fun s _ => if_neg fun hs => h ⟨s, hs⟩
        have hμk : μ k = θ + 1 := dif_neg h
        refine ⟨by rw [hμk]; linarith, ?_⟩
        rw [hV, mulVec_zero, smul_zero]
    · rw [← hc]
      show _ = ∑ k, ∑ s, _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq]
      simp
  · rintro ⟨μ, V, hV, rfl⟩
    rw [specSub_eq_span]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨μ k, hV k⟩

/-- `mem_specSub_iff` in coordinates: `μ_k = w (inl k)`, `(V_k)_l = w (inr (k, l))`. -/
lemma mem_specSub_iff' (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) (x : Fin m → ℝ) :
    x ∈ specSub M θ ↔ ∃ w : Fin m ⊕ (Fin m × Fin m) → ℝ,
      (∀ k, ¬ w (Sum.inl k) ≤ θ ∧
        ∀ i, ∑ l, M i l * w (Sum.inr (k, l)) = w (Sum.inl k) * w (Sum.inr (k, i))) ∧
      ∀ i, x i = ∑ k, w (Sum.inr (k, i)) := by
  rw [mem_specSub_iff]
  constructor
  · rintro ⟨μ, V, hV, rfl⟩
    refine ⟨Sum.elim μ (fun p => V p.1 p.2), fun k => ⟨not_le.mpr (hV k).1, fun i => ?_⟩,
      fun i => by simp [Finset.sum_apply]⟩
    have := congrFun (hV k).2 i
    simpa [Matrix.mulVec, dotProduct] using this
  · rintro ⟨w, hw, hx⟩
    refine ⟨fun k => w (Sum.inl k), fun k l => w (Sum.inr (k, l)),
      fun k => ⟨not_le.mp (hw k).1, funext fun i => ?_⟩, funext fun i => ?_⟩
    · simpa [Matrix.mulVec, dotProduct] using (hw k).2 i
    · rw [hx i, Finset.sum_apply]

/-- The entries of the spectral projector through the projector equations. -/
lemma specProj_apply_eq_iff (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) (i j : Fin m) (y : ℝ) :
    specProj M θ i j = y ↔ ∃ P : Fin m × Fin m → ℝ,
      (∀ z : Fin m → ℝ, z ∈ specSub M θ → ∀ i', ∑ l, P (i', l) * z l = z i') ∧
      (∀ z : Fin m → ℝ, (∀ w : Fin m → ℝ, w ∈ specSub M θ → dot z w = 0) →
        ∀ i', ∑ l, P (i', l) * z l = 0) ∧ P (i, j) = y := by
  have hproj := dotProj_isDotProj (specSub M θ)
  constructor
  · rintro rfl
    refine ⟨fun p => specProj M θ p.1 p.2, fun z hz i' => ?_, fun z hz i' => ?_, rfl⟩
    · exact congrFun (hproj.1 z hz) i'
    · exact congrFun (hproj.2 z hz) i'
  · rintro ⟨P, h1, h2, rfl⟩
    have hP : IsDotProj (specSub M θ) (fun a b => P (a, b)) :=
      ⟨fun z hz => funext fun i' => h1 z hz i', fun z hz => funext fun i' => h2 z hz i'⟩
    have := hproj.unique hP
    exact congrFun (congrFun this i) j

/-! ### Definability -/

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

variable (hF : FieldDef L A)
include hF

/-- Membership in `specSub M θ`, with the entries of `M` at `inl (inl ·)`, `θ` at
`inl (inr ())` and the vector at `inr ·`. -/
theorem dpred_mem_specSub :
    DPred L A (fun z : ((Fin m × Fin m) ⊕ Unit) ⊕ Fin m → ℝ =>
      (fun i => z (Sum.inr i)) ∈
        specSub (fun a b => z (Sum.inl (Sum.inl (a, b)))) (z (Sum.inl (Sum.inr ())))) := by
  have hcond : DPred L A (fun w : (((Fin m × Fin m) ⊕ Unit) ⊕ Fin m) ⊕
      (Fin m ⊕ (Fin m × Fin m)) → ℝ =>
      (∀ k, ¬ w (Sum.inr (Sum.inl k)) ≤ w (Sum.inl (Sum.inl (Sum.inr ()))) ∧
        ∀ i, ∑ l, w (Sum.inl (Sum.inl (Sum.inl (i, l)))) * w (Sum.inr (Sum.inr (k, l))) =
          w (Sum.inr (Sum.inl k)) * w (Sum.inr (Sum.inr (k, i)))) ∧
      ∀ i, w (Sum.inl (Sum.inr i)) = ∑ k, w (Sum.inr (Sum.inr (k, i)))) := by
    refine (DPred.forall_fin fun k => (dpred_le hF _ _).not.and (DPred.forall_fin fun i => ?_)).and
      (DPred.forall_fin fun i => ?_)
    · exact dpred_eq_fn (DFn.sum hF univ fun l _ => DFn.mul hF (dfn_var _) (dfn_var _))
        (DFn.mul hF (dfn_var _) (dfn_var _))
    · exact dpred_eq_fn (dfn_var _) (DFn.sum hF univ fun k _ => dfn_var _)
  exact hcond.exists.congr fun z => (mem_specSub_iff' _ _ _).symm

/-- **Spectral projectors are definable** (base layout: entries of `M` at `inl ·`, `θ` at
`inr ()`). -/
theorem dfn_specProj_base (i j : Fin m) :
    DFn L A (fun v : (Fin m × Fin m) ⊕ Unit → ℝ =>
      specProj (fun a b => v (Sum.inl (a, b))) (v (Sum.inr ())) i j) := by
  have hmem := dpred_mem_specSub hF (m := m)
  -- layout `((Option γ ⊕ P) ⊕ z)`
  have hC1 : DPred L A (fun w : (Option ((Fin m × Fin m) ⊕ Unit) ⊕ (Fin m × Fin m)) ⊕ Fin m → ℝ =>
      (fun i => w (Sum.inr i)) ∈ specSub (fun a b => w (Sum.inl (Sum.inl (some (Sum.inl (a, b))))))
          (w (Sum.inl (Sum.inl (some (Sum.inr ()))))) →
        ∀ i', ∑ l, w (Sum.inl (Sum.inr (i', l))) * w (Sum.inr l) = w (Sum.inr i')) :=
    ((hmem.comp (Sum.map (fun g => Sum.inl (some g)) id)).congr fun _ => Iff.rfl).imp
      (DPred.forall_fin fun i' => dpred_eq_fn
        (DFn.sum hF univ fun l _ => DFn.mul hF (dfn_var _) (dfn_var _)) (dfn_var _))
  -- layout `(((Option γ ⊕ P) ⊕ z) ⊕ w)`
  have hOrth : DPred L A (fun w : ((Option ((Fin m × Fin m) ⊕ Unit) ⊕ (Fin m × Fin m)) ⊕ Fin m) ⊕
      Fin m → ℝ =>
      (fun i => w (Sum.inr i)) ∈
          specSub (fun a b => w (Sum.inl (Sum.inl (Sum.inl (some (Sum.inl (a, b)))))))
            (w (Sum.inl (Sum.inl (Sum.inl (some (Sum.inr ())))))) →
        dot (fun i => w (Sum.inl (Sum.inr i))) (fun i => w (Sum.inr i)) = 0) :=
    ((hmem.comp (Sum.map (fun g => Sum.inl (Sum.inl (some g))) id)).congr fun _ => Iff.rfl).imp
      (dpred_eq_fn (dfn_dot hF (fun _ => dfn_var _) (fun _ => dfn_var _)) (dfn_zero hF))
  have hC2 : DPred L A (fun w : (Option ((Fin m × Fin m) ⊕ Unit) ⊕ (Fin m × Fin m)) ⊕ Fin m → ℝ =>
      (∀ x : Fin m → ℝ, (fun i => x i) ∈
          specSub (fun a b => w (Sum.inl (Sum.inl (some (Sum.inl (a, b))))))
            (w (Sum.inl (Sum.inl (some (Sum.inr ()))))) →
        dot (fun i => w (Sum.inr i)) (fun i => x i) = 0) →
        ∀ i', ∑ l, w (Sum.inl (Sum.inr (i', l))) * w (Sum.inr l) = 0) :=
    (hOrth.forall.congr fun _ => Iff.rfl).imp
      (DPred.forall_fin fun i' => dpred_eq_fn
        (DFn.sum hF univ fun l _ => DFn.mul hF (dfn_var _) (dfn_var _)) (dfn_zero hF))
  have hC3 : DPred L A (fun w : Option ((Fin m × Fin m) ⊕ Unit) ⊕ (Fin m × Fin m) → ℝ =>
      w (Sum.inr (i, j)) = w (Sum.inl none)) := dpred_eq _ _
  refine ((hC1.forall.and hC2.forall).and hC3).exists.congr fun v => ?_
  rw [specProj_apply_eq_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, and_assoc]

/-- **Spectral projectors of definable matrices are definable.** -/
theorem dfn_specProj {α : Type} [Finite α] {M : Fin m → Fin m → (α → ℝ) → ℝ}
    (hM : ∀ a b, DFn L A (M a b)) {θ : (α → ℝ) → ℝ} (hθ : DFn L A θ) (i j : Fin m) :
    DFn L A (fun t => specProj (fun a b => M a b t) (θ t) i j) := by
  have hφ : ∀ c : (Fin m × Fin m) ⊕ Unit, DFn L A (fun t : α → ℝ =>
      Sum.elim (fun p : Fin m × Fin m => M p.1 p.2 t) (fun _ => θ t) c) := by
    intro c
    cases c with
    | inl p => exact hM p.1 p.2
    | inr _ => exact hθ
  exact (DFn.comp (dfn_specProj_base hF i j) hφ).congr fun _ => rfl

/-- **The largest Rayleigh quotient of a definable matrix is definable.** -/
theorem dfn_topRayleigh {α : Type} [Fintype α] {M : Fin m → Fin m → (α → ℝ) → ℝ}
    (hM : ∀ a b, DFn L A (M a b)) :
    DFn L A (fun t => ConeFrameAccuracy.topRayleigh (fun a b => M a b t)) := by
  have hP : DPred L A (fun w : Option α ⊕ Fin m → ℝ =>
      eucNormSq (fun i => w (Sum.inr i)) = 1 ∧
        dot (fun i => ∑ l, M i l (fun a => w (Sum.inl (some a))) * w (Sum.inr l))
          (fun i => w (Sum.inr i)) = w (Sum.inl none)) :=
    (dpred_eq_fn (dfn_eucNormSq hF fun _ => dfn_var _) (dfn_one hF)).and
      (dpred_eq_fn (dfn_dot hF (fun i => DFn.sum hF univ fun l _ =>
        DFn.mul hF ((hM i l).comp_vars fun a => Sum.inl (some a)) (dfn_var _))
          fun _ => dfn_var _) (dfn_var _))
  refine (dfn_sSup_setOf hF (P := fun t r => ∃ z : Fin m → ℝ, eucNormSq z = 1 ∧
    dot ((fun a b => M a b t) *ᵥ z) z = r) (hP.exists.congr fun _ => Iff.rfl)).congr fun t => ?_
  rfl

end SpectralDefinable
end DefinableSelector
