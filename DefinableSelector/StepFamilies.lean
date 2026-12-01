import DefinableSelector.SpectralDefinable
import DefinableSelector.GapRecursion

/-!
# The single-gap step along definable families

For a family `F` of compact convex bodies whose total set is `A`-definable (`DFamG`):

* `dpred_mem_at`: membership at definable parameters and points;
* `dfamG_matImage`: linear images by definable matrices are definable families;
* `sliceOr`, `dfamG_sliceOr`: the slice `K ∩ (b + range P)` (the body itself when the slice is
  empty) is a definable family, and its nonemptiness is definable (`dpred_slice_ne`);
* `dfn_eval`, `dfn_basePoint`: the rational design point and the base point `(1 - P) q(π K)`;
* `SelDef`, `RegDef`: selectors and classes that preserve definability along families;
* `dfn_gapSelT`: the single-gap step `b(K) + P σ(S(K))` with a tail `σ` satisfying `SelDef`;
* `dfn_designMatrix`, `dfn_frameThreshold`, `dfn_designProj`, `dfn_tsel`: the design cone-moment
  matrix, its threshold, the spectral frame projector and the scale `c ρ_k`;
* `seldef_designSelT`: the step `designSelT` with a `SelDef` tail is `SelDef`.

Real constants enter through `DConst` hypotheses on the constants used.
-/

open Set Finset FirstOrder FirstOrder.Language Module Matrix

namespace DefinableSelector
namespace StepFamilies

open RealDefinability FrameAlignedDefinable WidthDefinable SpectralDefinable EuclideanGeometry
  SpectralGraph ConeFrame ConeFrameAccuracy ConeFrameDesign RotatedFrame RationalDesigns
  SubspaceSteiner SingleGapSelector GapSelectorLipschitz SelectorScale GapSelectorDesign
  IntrinsicWidths

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

variable (L A) in
/-- A selector that maps definable families to definable functions. -/
def SelDef {N : ℕ} (σ : CompactConvex N → Fin N → ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (F : (α → ℝ) → CompactConvex N), DFamG L A F →
    ∀ i, DFn L A (fun t => σ (F t) i)

variable (L A) in
/-- A class of bodies that is definable along definable families. -/
def RegDef {N : ℕ} (Reg : CompactConvex N → Prop) : Prop :=
  ∀ (α : Type) [Fintype α] (F : (α → ℝ) → CompactConvex N), DFamG L A F →
    DPred L A (fun t => Reg (F t))

/-! ### Generic real functions -/

section Real

variable {α : Type} [Fintype α] (hF : FieldDef L A)
include hF

lemma DFn.sqrt {f : (α → ℝ) → ℝ} (hf : DFn L A f) : DFn L A (fun v => Real.sqrt (f v)) := by
  have hf' : DFn L A (fun v : Option α → ℝ => f (fun a => v (some a))) := hf.comp_vars some
  refine (((dpred_le_fn hF (dfn_zero hF) hf').and ((dpred_le_fn hF (dfn_zero hF) (dfn_var none)).and
      (dpred_eq_fn (DFn.mul hF (dfn_var none) (dfn_var none)) hf'))).or
    ((dpred_le_fn hF (dfn_zero hF) hf').not.and
      (dpred_eq_fn (dfn_var none) (dfn_zero hF)))).congr fun v => ?_
  show _ ↔ Real.sqrt (f fun a => v (some a)) = v none
  constructor
  · rintro (⟨_, hy, hyy⟩ | ⟨hx, hy⟩)
    · rw [← hyy, Real.sqrt_mul_self hy]
    · rw [hy, Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hx))]
  · intro h
    by_cases hx : 0 ≤ f fun a => v (some a)
    · exact Or.inl ⟨hx, h ▸ Real.sqrt_nonneg _, h ▸ Real.mul_self_sqrt hx⟩
    · exact Or.inr ⟨hx, by rw [← h, Real.sqrt_eq_zero_of_nonpos (le_of_lt (not_le.mp hx))]⟩

omit [Fintype α] in
lemma DConst.sqrt {c : ℝ} (hc : DConst L A c) : DConst L A (Real.sqrt c) := fun β _ => by
  haveI := Fintype.ofFinite β
  exact DFn.sqrt hF (hc β)

lemma dfn_eucNorm {m : ℕ} {f : Fin m → (α → ℝ) → ℝ} (hf : ∀ k, DFn L A (f k)) :
    DFn L A (fun v => eucNorm (fun k => f k v)) :=
  DFn.sqrt hF (dfn_eucNormSq hF hf)

omit [Fintype α] in
lemma dfn_one_apply {N : ℕ} (a c : Fin N) :
    DFn L A (fun _ : α → ℝ => (1 : Matrix (Fin N) (Fin N) ℝ) a c) := by
  by_cases h : a = c
  · exact (dfn_one hF).congr fun _ => by rw [h, Matrix.one_apply_eq]
  · exact (dfn_zero hF).congr fun _ => by rw [Matrix.one_apply_ne h]

omit [Fintype α] in
lemma dfn_append_zero {k n : ℕ} {f : Fin k → (α → ℝ) → ℝ} (hf : ∀ j, DFn L A (f j))
    (i : Fin (k + n)) : DFn L A (fun z => Fin.append (fun j => f j z) (0 : Fin n → ℝ) i) := by
  induction i using Fin.addCases with
  | left j => exact (hf j).congr fun z => by rw [Fin.append_left]
  | right j => exact (dfn_zero hF).congr fun z => by rw [Fin.append_right]; rfl

end Real

/-! ### Families -/

section Family

variable {α : Type} [Fintype α] {N : ℕ} {F : (α → ℝ) → CompactConvex N}

omit [Fintype α] in
/-- Membership at definable parameters and points. -/
lemma dpred_mem_at [Finite α] {γ : Type} [Finite γ] (hFam : DFamG L A F)
    {φ : α → (γ → ℝ) → ℝ} (hφ : ∀ a, DFn L A (φ a)) {g : Fin N → (γ → ℝ) → ℝ}
    (hg : ∀ i, DFn L A (g i)) :
    DPred L A (fun z => (fun i => g i z) ∈ (F (fun a => φ a z)).carrier) := by
  haveI : Fintype α := Fintype.ofFinite α
  have hψ : ∀ c : α ⊕ Fin N, DFn L A (fun z : γ → ℝ =>
      Sum.elim (fun a => φ a z) (fun i => g i z) c) := by
    intro c
    cases c with
    | inl a => exact hφ a
    | inr i => exact hg i
  exact (DPred.subst hFam hψ).congr fun _ => Iff.rfl

lemma rotCC_eq_matImageCC {A' : Matrix (Fin N) (Fin N) ℝ} (hA : IsOrthMat A') (K : CompactConvex N) :
    rotCC A' hA K = matImageCC A' K :=
  CompactConvex.ext' (Set.ext fun _ => mem_rotCC hA K)

lemma mem_sliceSet_iff (P : Matrix (Fin N) (Fin N) ℝ) (b x : Fin N → ℝ) (K : CompactConvex N) :
    x ∈ sliceSet P b K ↔ x ∈ K.carrier ∧ ∀ i, ∑ l, P i l * (x l - b l) = x i - b i := by
  show x ∈ K.carrier ∧ P *ᵥ (x - b) = x - b ↔ _
  rw [funext_iff]
  rfl

open Classical in
/-- The slice, or the body itself when the slice is empty. -/
noncomputable def sliceOr (P : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (K : CompactConvex N) :
    CompactConvex N :=
  if h : (sliceSet P b K).Nonempty then sliceCCP P b K h else K

lemma mem_sliceOr (P : Matrix (Fin N) (Fin N) ℝ) (b x : Fin N → ℝ) (K : CompactConvex N) :
    x ∈ (sliceOr P b K).carrier ↔ ((sliceSet P b K).Nonempty ∧ x ∈ sliceSet P b K) ∨
      (¬ (sliceSet P b K).Nonempty ∧ x ∈ K.carrier) := by
  unfold sliceOr
  split_ifs with h
  · exact ⟨fun hx => Or.inl ⟨h, hx⟩, fun hx => hx.elim (fun h' => h'.2) (fun h' => absurd h h'.1)⟩
  · exact ⟨fun hx => Or.inr ⟨h, hx⟩, fun hx => hx.elim (fun h' => absurd h'.1 h) (fun h' => h'.2)⟩

lemma sliceOr_eq {P : Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ} {K : CompactConvex N}
    (h : (sliceSet P b K).Nonempty) : sliceOr P b K = sliceCCP P b K h := by
  unfold sliceOr; rw [dif_pos h]

variable (hF : FieldDef L A)
include hF

/-- **Linear images by definable matrices.** -/
theorem dfamG_matImage (hFam : DFamG L A F) {P : Fin N → Fin N → (α → ℝ) → ℝ}
    (hP : ∀ a b, DFn L A (P a b)) :
    DFamG L A (fun t => matImageCC (fun a b => P a b t) (F t)) := by
  have h : DPred L A (fun z : (α ⊕ Fin N) ⊕ Fin N → ℝ =>
      (fun i => z (Sum.inr i)) ∈ (F (fun a => z (Sum.inl (Sum.inl a)))).carrier ∧
      ∀ i, ∑ l, P i l (fun a => z (Sum.inl (Sum.inl a))) * z (Sum.inr l) =
        z (Sum.inl (Sum.inr i))) :=
    (dpred_mem_at hFam (fun a => dfn_var _) (fun i => dfn_var _)).and
      (DPred.forall_fin fun i => dpred_eq_fn (DFn.sum hF univ fun l _ =>
        DFn.mul hF ((hP i l).comp_vars fun a => Sum.inl (Sum.inl a)) (dfn_var _)) (dfn_var _))
  refine h.exists.congr fun v => ?_
  show _ ↔ ∃ x, x ∈ (F _).carrier ∧ _ = _
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, funext hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, fun i => congrFun hy i⟩

omit [Fintype α] in
/-- Membership in a slice at definable parameters, projector, base point and point. -/
lemma dpred_mem_sliceSet [Finite α] {γ : Type} [Fintype γ] (hFam : DFamG L A F)
    {φ : α → (γ → ℝ) → ℝ} (hφ : ∀ a, DFn L A (φ a)) {P : Fin N → Fin N → (γ → ℝ) → ℝ}
    (hP : ∀ a c, DFn L A (P a c)) {b : Fin N → (γ → ℝ) → ℝ} (hb : ∀ i, DFn L A (b i))
    {g : Fin N → (γ → ℝ) → ℝ} (hg : ∀ i, DFn L A (g i)) :
    DPred L A (fun z => (fun i => g i z) ∈
      sliceSet (fun a c => P a c z) (fun i => b i z) (F (fun a => φ a z))) := by
  refine ((dpred_mem_at hFam hφ hg).and (DPred.forall_fin fun i => dpred_eq_fn
    (DFn.sum hF univ fun l _ => DFn.mul hF (hP i l) (DFn.sub hF (hg l) (hb l)))
      (DFn.sub hF (hg i) (hb i)))).congr fun z => ?_
  exact (mem_sliceSet_iff _ _ _ _).symm

/-- Nonemptiness of a slice. -/
theorem dpred_slice_ne (hFam : DFamG L A F) {P : Fin N → Fin N → (α → ℝ) → ℝ}
    (hP : ∀ a c, DFn L A (P a c)) {b : Fin N → (α → ℝ) → ℝ} (hb : ∀ i, DFn L A (b i)) :
    DPred L A (fun t => (sliceSet (fun a c => P a c t) (fun i => b i t) (F t)).Nonempty) :=
  (dpred_mem_sliceSet hF hFam (fun a => dfn_var (Sum.inl a))
    (fun a c => (hP a c).comp_vars Sum.inl) (fun i => (hb i).comp_vars Sum.inl)
    (fun i => dfn_var (Sum.inr i))).exists.congr fun _ =>
      ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩

/-- **Slices form a definable family.** -/
theorem dfamG_sliceOr (hFam : DFamG L A F) {P : Fin N → Fin N → (α → ℝ) → ℝ}
    (hP : ∀ a c, DFn L A (P a c)) {b : Fin N → (α → ℝ) → ℝ} (hb : ∀ i, DFn L A (b i)) :
    DFamG L A (fun t => sliceOr (fun a c => P a c t) (fun i => b i t) (F t)) := by
  have hne := (dpred_slice_ne hF hFam hP hb).comp (Sum.inl : α → α ⊕ Fin N)
  have hs := dpred_mem_sliceSet hF hFam (fun a => dfn_var (Sum.inl a))
    (fun a c => (hP a c).comp_vars Sum.inl) (fun i => (hb i).comp_vars Sum.inl)
    (fun i => dfn_var (Sum.inr i))
  refine ((hne.and hs).or (hne.not.and hFam)).congr fun v => ?_
  exact (mem_sliceOr _ _ _ _).symm

/-- **The rational design point** of a definable family. -/
theorem dfn_eval {η : ℝ} (Q : RationalDesign N η) (hFam : DFamG L A F) (i : Fin N) :
    DFn L A (fun t => Q.eval (F t) i) := by
  refine (DFn.sum hF univ fun j _ => DFn.mul hF (DFn.mul hF (dfn_ratCast hF (Q.w j))
    (dfn_supp_at hF hFam (fun k => dfn_ratCast hF (Q.u j k)))) (dfn_ratCast hF (Q.u j i))).congr
      fun t => ?_
  rw [RationalDesign.eval_apply]
  rfl

theorem seldef_eval {η : ℝ} (Q : RationalDesign N η) : SelDef L A Q.eval :=
  fun _ _ _ hFam i => dfn_eval hF Q hFam i

/-- **The base point** `(1 - P) q((1 - P) K)`. -/
theorem dfn_basePoint {η : ℝ} (Q : RationalDesign N η) (hFam : DFamG L A F)
    {P : Fin N → Fin N → (α → ℝ) → ℝ} (hP : ∀ a c, DFn L A (P a c)) (i : Fin N) :
    DFn L A (fun t => basePoint Q (fun a c => P a c t) (F t) i) := by
  have hQ : ∀ a c, DFn L A (fun t => (1 : Matrix (Fin N) (Fin N) ℝ) a c - P a c t) :=
    fun a c => DFn.sub hF (dfn_one_apply hF a c) (hP a c)
  have hG := dfamG_matImage hF hFam hQ
  refine (DFn.sum hF univ fun l _ => DFn.mul hF (hQ i l) (dfn_eval hF Q hG l)).congr fun t => ?_
  rfl

omit [L.Structure ℝ] hF in
open Classical in
lemma gapSelT_eq {η : ℝ} (Q : RationalDesign N η) (σ : CompactConvex N → Fin N → ℝ)
    (P : Matrix (Fin N) (Fin N) ℝ) (K : CompactConvex N) :
    gapSelT Q σ P K = if (sliceSet P (basePoint Q P K) K).Nonempty then
      basePoint Q P K + P *ᵥ σ (sliceOr P (basePoint Q P K) K) else basePoint Q P K := by
  unfold gapSelT
  split_ifs with h
  · rw [sliceOr_eq h]
  · rfl

/-- **The single-gap step with a definable tail.** -/
theorem dfn_gapSelT {η : ℝ} (Q : RationalDesign N η) {σ : CompactConvex N → Fin N → ℝ}
    (hσ : SelDef L A σ) (hFam : DFamG L A F) {P : Fin N → Fin N → (α → ℝ) → ℝ}
    (hP : ∀ a c, DFn L A (P a c)) (i : Fin N) :
    DFn L A (fun t => gapSelT Q σ (fun a c => P a c t) (F t) i) := by
  classical
  have hb := fun l => dfn_basePoint hF Q hFam hP l
  have hne := dpred_slice_ne hF hFam hP hb
  have hG := dfamG_sliceOr hF hFam hP hb
  have hs := fun l => hσ α _ hG l
  refine (DFn.ite hne (DFn.add hF (hb i) (DFn.sum hF univ fun l _ => DFn.mul hF (hP i l) (hs l)))
    (hb i)).congr fun t => ?_
  rw [gapSelT_eq]
  split_ifs <;> rfl

/-! ### The design frame projector -/

lemma dfn_coneWeight {β : Type} [Fintype β] (s : ℕ) {f : (β → ℝ) → ℝ} (hf : DFn L A f) :
    DFn L A (fun v => coneWeight s (f v)) :=
  DFn.min hF (dfn_one hF) (DFn.max hF (dfn_zero hF)
    (DFn.mul hF (dfn_natCast hF s) (DFn.sub hF (dfn_one hF) hf)))

/-- The design cone-moment matrix at a definable scale. -/
theorem dfn_designMatrix {R : ℕ} {h ε : ℝ} (D : GaussDesignData N R h ε) (s : ℕ)
    (hFam : DFamG L A F) {τ : (α → ℝ) → ℝ} (hτ : DFn L A τ) (i j : Fin N) :
    DFn L A (fun t => designMatrix D s (F t) (τ t) i j) := by
  refine (DFn.sum hF univ fun l _ => DFn.mul hF (dfn_ratCast hF (D.w l)) (DFn.mul hF
    (dfn_coneWeight hF s (DFn.div hF (dfn_cw_at hF hFam (fun k => dfn_ratCast hF (D.z l k))) hτ))
    (DFn.mul hF (dfn_ratCast hF (D.z l i)) (dfn_ratCast hF (D.z l j))))).congr fun t => ?_
  rfl

/-- The scale `t(K) = c ρ_k(K)`. -/
theorem dfn_tsel {c : ℝ} (hc : DConst L A c) (k : ℕ) (hFam : DFamG L A F) :
    DFn L A (fun t => tsel c k (F t)) :=
  DFn.mul hF (hc α) (dfn_rho hF hFam k)

/-- **The spectral frame projector** of the design matrix at a definable scale. -/
theorem dfn_designProj {R : ℕ} {h ε : ℝ} (D : GaussDesignData N R h ε) (k : ℕ)
    (hFam : DFamG L A F) {τ : (α → ℝ) → ℝ} (hτ : DFn L A τ) (i j : Fin N) :
    DFn L A (fun t => designProj D k (F t) (τ t) i j) := by
  have hM := fun a b => dfn_designMatrix hF D k hFam hτ a b
  have hθ : DFn L A (fun t => frameThreshold (designMatrix D k (F t) (τ t))) :=
    (DFn.div hF (dfn_topRayleigh hF hM) (dfn_natCast hF 2)).congr fun t => by
      simp only [frameThreshold]; norm_num
  exact (dfn_specProj hF hM hθ i j).congr fun t => rfl

/-- **The Theorem 10.4 step with a definable tail.** -/
theorem seldef_designSelT {R : ℕ} {h ε η : ℝ}
    (D : GaussDesignData N R h ε) (Q : RationalDesign N η) {σ : CompactConvex N → Fin N → ℝ}
    (hσ : SelDef L A σ) {c : ℝ} (hc : DConst L A c) (k : ℕ) : SelDef L A (designSelT D Q σ c k) := by
  intro β _ G hG i
  exact dfn_gapSelT hF Q hσ hG (fun a b => dfn_designProj hF D k hG (dfn_tsel hF hc k hG) a b) i

end Family

end StepFamilies
end DefinableSelector
