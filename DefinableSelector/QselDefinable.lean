import DefinableSelector.RegimeDefinable
import DefinableSelector.DesignSelector

/-!
# The Steiner-free selector `Qsel` is definable

`DesignSelector.Qsel` (`steinerFree_selector`: translation equivariance, membership and a
Hausdorff–Lipschitz bound `C ≤ 10¹⁹ m²¹` on every compact convex body) is built from rational design points,
min–max widths, cut weights, design cone-moment matrices, spectral frame projectors, slices,
coordinate relabellings and the sandwich classes `Sand`. This module proves:

* `sand_iff`, `regdef_sand`: `Sand N d Λ` (sequences `ℕ → ℝ` reduced to `N` values each) is
  definable along definable families;
* `dfamG_transport`, `seldef_tailT`, `regdef_regT`, `seldef_stepAt`, `seldef_stepQ`: the level
  steps in the coordinates of `ℝ^m`;
* `dfn_wt`: the level weights;
* `seldef_Qsel`: every `Qsel m Q e Λ` maps definable families to definable functions;
* `dconst_params`: the fatness bounds, thresholds and level constants are definable from `Λ`;
* `qsel_definable`, `qsel_semialgebraic`: for every language `L` on `ℝ` with field operations
  definable over `A`, every family `F` definable over `A` and every `A`-definable `Λ`, each
  coordinate of `t ↦ Qsel m Q e Λ (F t)` is definable over `A`; in the semialgebraic structure
  (`Language.ring`) with rational `Λ` this holds for every `A`, `∅` included;
* `steinerFree_selector_definable`, `exists_semialgebraic_steinerFree_selector`: the selector of
  `steinerFree_selector` is a translation-equivariant Hausdorff–Lipschitz selector of all compact
  convex bodies, with constant at most `10¹⁹ m²¹`, that is semialgebraic along semialgebraic
  families.

No parameters are needed. Every constant of `Qsel m Q e Λ` is definable from `Λ`
(`dconst_params`): the design points and the level constants `κ_j`, `β_j` are rational, and the
other constants are built from them, `√m` and `Λ` by field operations and `max`. So for rational
`Λ` the selector is definable over any parameter set over which the family is, `∅` included.
-/

open Set Finset FirstOrder FirstOrder.Language Module Matrix

namespace DefinableSelector
namespace QselDefinable

open RealDefinability FrameAlignedDefinable WidthDefinable SpectralDefinable StepFamilies
  RegimeDefinable EuclideanGeometry RotatedFrame SliceSandwich LevelClass LevelSelector
  GapRecursion GlueLipschitz DesignSelector MinMaxWidth RationalDesigns SingleGapSelector

universe u v

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {A : Set ℝ}

/-! ### The sandwiched classes -/

/-- **`Sand` with finitely many widths.** -/
lemma sand_iff (N d : ℕ) (Λ : ℝ) (S : CompactConvex N) :
    Sand N d Λ S ↔ ∃ M : Matrix (Fin N) (Fin N) ℝ, IsOrthMat M ∧ ∃ c : Fin N → ℝ,
      ∃ lo : Fin N → ℝ, ∃ hi : Fin N → ℝ,
      Antitone lo ∧ Antitone hi ∧ (∀ i, 0 ≤ lo i) ∧ (∀ i, lo i ≤ hi i) ∧
      (∀ i, hi i ≤ Λ * lo i) ∧ (∀ i : Fin N, d ≤ (i : ℕ) → hi i = 0) ∧
      (∀ y : Fin N → ℝ, (∀ i, |y i| ≤ lo i) → c + y ∈ (matImageCC M S).carrier) ∧
      (∀ z ∈ (matImageCC M S).carrier, ∀ i, |(z - c) i| ≤ hi i) := by
  constructor
  · rintro ⟨M, hM, c, lo, hi, h1, h2, h3, h4, h5, h6, hSW⟩
    unfold SW at hSW
    rw [rotCC_eq_matImageCC hM] at hSW
    exact ⟨M, hM, c, fun i => lo i, fun i => hi i, fun a b hab => h1 hab, fun a b hab => h2 hab,
      fun i => h3 i, fun i => h4 i, fun i => h5 i, fun i hi => h6 i hi, hSW.1, hSW.2⟩
  · rintro ⟨M, hM, c, lo, hi, h1, h2, h3, h4, h5, h6, hS1, hS2⟩
    have hhi0 : ∀ i, 0 ≤ hi i := fun i => (h3 i).trans (h4 i)
    refine ⟨M, hM, c, extF N lo, extF N hi, extF_anti h1 h3, extF_anti h2 hhi0, extF_nonneg h3,
      fun i => ?_, fun i => ?_, fun i hi' => ?_, ?_⟩
    · unfold extF; split_ifs
      · exact h4 _
      · exact le_rfl
    · unfold extF; split_ifs
      · exact h5 _
      · simp
    · unfold extF; split_ifs with h
      · exact h6 ⟨i, h⟩ hi'
      · rfl
    · rw [show (fun x : Fin N => extF N lo x) = lo from funext fun x => extF_fin lo x,
        show (fun x : Fin N => extF N hi x) = hi from funext fun x => extF_fin hi x]
      unfold SW
      rw [rotCC_eq_matImageCC hM]
      exact ⟨hS1, hS2⟩

variable (hF : FieldDef L A)
include hF

lemma DFn.abs {β : Type} [Fintype β] {f : (β → ℝ) → ℝ} (hf : DFn L A f) :
    DFn L A (fun v => |f v|) :=
  (DFn.max hF hf (DFn.sub hF (dfn_zero hF) hf)).congr fun v => by rw [abs_eq_max_neg, zero_sub]

/-- **The sandwiched classes are definable.** -/
theorem regdef_sand (N d : ℕ) {Λ : ℝ} (hΛ : DConst L A Λ) : RegDef L A (Sand N d Λ) := by
  intro α _ F hFam
  simp only [sand_iff]
  refine DPred.exists_mat' (DPred.and (dpred_isOrthMat hF fun a b => dfn_var _)
    (DPred.exists_vec' (DPred.exists_vec' (DPred.exists_vec' ?_))))
  beta_reduce
  have hF4 := hFam.comp (β := (((α ⊕ (Fin N × Fin N)) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N)
    (φ := fun a z => z (Sum.inl (Sum.inl (Sum.inl (Sum.inl a))))) fun a => dfn_var _
  have hG := dfamG_matImage hF hF4
    (P := fun a b z => z (Sum.inl (Sum.inl (Sum.inl (Sum.inr (a, b)))))) fun a b => dfn_var _
  have hanti : ∀ f : Fin N → (((α ⊕ (Fin N × Fin N)) ⊕ Fin N) ⊕ Fin N) ⊕ Fin N,
      DPred L A (fun z => Antitone (fun i => z (f i))) := fun f =>
    (DPred.forall_fin fun a => DPred.forall_fin fun b =>
      (dpred_const_prop (a ≤ b)).imp (dpred_le hF (f b) (f a))).congr fun _ => Iff.rfl
  have hS1 := ((DPred.forall_fin fun i => dpred_le_fn hF (DFn.abs hF (dfn_var (Sum.inr i)))
      (dfn_var (Sum.inl (Sum.inl (Sum.inr i))))).imp
    (dpred_mem_at hG (fun b => dfn_var (Sum.inl b))
      (fun i => DFn.add hF (dfn_var (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
        (dfn_var (Sum.inr i))))).forall
  have hS2 := ((dpred_mem_at hG (fun b => dfn_var (Sum.inl b)) (fun i => dfn_var (Sum.inr i))).imp
    (DPred.forall_fin fun i => dpred_le_fn hF (DFn.abs hF (DFn.sub hF (dfn_var (Sum.inr i))
      (dfn_var (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))))
      (dfn_var (Sum.inl (Sum.inr i))))).forall
  exact ((hanti fun i => Sum.inl (Sum.inr i)).and ((hanti fun i => Sum.inr i).and
    ((DPred.forall_fin fun i => dpred_le_fn hF (dfn_zero hF) (dfn_var _)).and
    ((DPred.forall_fin fun i => dpred_le hF _ _).and
    ((DPred.forall_fin fun i => dpred_le_fn hF (dfn_var _)
      (DFn.mul hF (hΛ _) (dfn_var _))).and
    ((DPred.forall_fin fun i : Fin N => (dpred_const_prop (d ≤ (i : ℕ))).imp (dpred_zero hF _)).and
    (hS1.and hS2)))))))

/-! ### Relabelled coordinates and the level steps -/

omit hF in
lemma mem_transportCC_iff {m m' : ℕ} (τ : Fin m' ≃ Fin m) (S : CompactConvex m)
    (x : Fin m' → ℝ) : x ∈ (transportCC τ S).carrier ↔ (fun i => x (τ.symm i)) ∈ S.carrier := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    convert hp using 1
    funext i
    simp [tvec]
  · intro h
    exact ⟨_, h, by funext i; simp [tvec]⟩

omit hF in
theorem dfamG_transport {α : Type} [Fintype α] {m m' : ℕ} (τ : Fin m' ≃ Fin m)
    {F : (α → ℝ) → CompactConvex m} (hFam : DFamG L A F) :
    DFamG L A (fun t => transportCC τ (F t)) :=
  (dpred_mem_at hFam (fun a => dfn_var (Sum.inl a))
    (fun i => dfn_var (Sum.inr (τ.symm i)))).congr fun v =>
      (mem_transportCC_iff τ (F fun a => v (Sum.inl a)) (fun i => v (Sum.inr i))).symm

omit hF in
theorem seldef_tailT {m j : ℕ} (h : j + 1 ≤ m) {σ : CompactConvex m → Fin m → ℝ}
    (hσ : SelDef L A σ) : SelDef L A (tailT m j h σ) :=
  fun α _ _ hG i => (hσ α _ (dfamG_transport _ hG) ((flipE m j h).symm i)).congr fun _ => rfl

omit hF in
theorem regdef_regT {m j : ℕ} (h : j + 1 ≤ m) {Reg : CompactConvex m → Prop}
    (hReg : RegDef L A Reg) : RegDef L A (regT m j h Reg) :=
  fun α _ _ hG => hReg α _ (dfamG_transport _ hG)

/-! ### The constants of the levels -/

variable (L A) in
/-- The constants `c`, `κ`, `Θ`, `β` of the level at position `j` have `A`-definable graphs. -/
def LevConst (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) : Prop :=
  DConst L A (lev m Λ j h).c ∧ DConst L A (lev m Λ j h).κ ∧ DConst L A (lev m Λ j h).Θ ∧
    DConst L A (lev m Λ j h).β

/-- **The level constants of `Qsel` are definable from `Λ`.** The fatness bounds `P_j`, the
thresholds `A_j` and the constants of every level are `A`-definable when `Λ` is: `κ_j` and `β_j`
are rational (`LevelPolyOK`), `c_j = 1/4`, `Θ_j = 4 (L_j + 1)` with `L_j = 2 (j+1) max(P_j, 1)`,
and `P_0 = Λ √m Λ`, `A_j = Λ √m Λ / γ_j`, `P_{j+1} = P_j λ A_j` with `γ_j = κ_j/(4(n_j+1))`. -/
theorem dconst_params (m : ℕ) {Λ : ℝ} (hΛ : DConst L A Λ) :
    ∀ j, DConst L A (Pseq m Λ j) ∧ DConst L A (Aseq m Λ j) ∧
      ∀ h : j + 1 < m, LevConst L A m Λ j h := by
  have hsq : DConst L A (Real.sqrt m) := DConst.sqrt hF (dconst_nat hF m)
  have hlev : ∀ j (h : j + 1 < m), DConst L A (Pseq m Λ j) → LevConst L A m Λ j h := by
    intro j h hP
    have hV := lev_ok m Λ j h
    obtain ⟨qκ, hqκ⟩ := (lev_poly m Λ j h).κq
    obtain ⟨qβ, hqβ⟩ := (lev_poly m Λ j h).βq
    refine ⟨dconst_of_eq hF (1 / 4) (by rw [hV.c]; norm_num), dconst_of_eq hF qκ hqκ.symm, ?_,
      dconst_of_eq hF qβ hqβ.symm⟩
    rw [hV.Θ]
    unfold FlagSWExist.Lof
    exact (dconst_of_eq hF 4 (by norm_num)).mul hF
      ((((dconst_of_eq hF 2 (by norm_num)).mul hF (dconst_nat hF (j + 1))).mul hF
        (hP.max hF (dconst_of_eq hF 1 (by norm_num)))).add hF (dconst_of_eq hF 1 (by norm_num)))
  have hAs : ∀ j, DConst L A (Pseq m Λ j) → DConst L A (Aseq m Λ j) := by
    intro j hP
    by_cases h : j + 1 < m
    · rw [Aseq_eq m Λ j h]
      unfold gamV
      exact (hΛ.mul hF (hsq.mul hF hΛ)).div hF ((hlev j h hP).2.1.div hF
        ((dconst_of_eq hF 4 (by norm_num)).mul hF
          ((dconst_nat hF _).add hF (dconst_of_eq hF 1 (by norm_num)))))
    · exact dconst_of_eq hF 1 (by unfold Aseq thrA; rw [dif_neg h]; norm_num)
  have hP : ∀ j, DConst L A (Pseq m Λ j) := by
    intro j
    induction j with
    | zero => rw [Pseq_zero]; exact hΛ.mul hF (hsq.mul hF hΛ)
    | succ j ih =>
        rw [Pseq_succ]
        exact ih.mul hF ((dconst_of_eq hF 2 (by unfold lamC; norm_num)).mul hF (hAs j ih))
  exact fun j => ⟨hP j, hAs j (hP j), fun h => hlev j h (hP j)⟩

/-- **The step of position `j`.** -/
theorem seldef_stepAt (m : ℕ) (Λ : ℝ) (j : ℕ) (h : j + 1 < m) (hlev : LevConst L A m Λ j h)
    {σ : CompactConvex m → Fin m → ℝ}
    (hσ : SelDef L A σ) {Reg : CompactConvex m → Prop} (hReg : RegDef L A Reg) :
    SelDef L A (stepAt m Λ j h σ Reg) := fun α _ _ hG i =>
  ((seldef_stepSel hF (lev m Λ j h).D (lev m Λ j h).Q (seldef_tailT h.le hσ) hlev.1 hlev.2.1
    hlev.2.2.1 hlev.2.2.2 (regdef_regT h.le hReg)) α _
      (dfamG_transport (castE m j h.le) hG) ((castE m j h.le).symm i)).congr fun _ => rfl

theorem seldef_stepQ (m : ℕ) (Λ : ℝ) (j : ℕ) (hlev : ∀ h : j + 1 < m, LevConst L A m Λ j h)
    {r σ : CompactConvex m → Fin m → ℝ}
    (hr : SelDef L A r) (hσ : SelDef L A σ) {Reg : CompactConvex m → Prop}
    (hReg : RegDef L A Reg) : SelDef L A (stepQ m Λ j r σ Reg) := by
  unfold stepQ
  split_ifs with h
  · exact seldef_stepAt hF m Λ j h (hlev h) hσ hReg
  · exact hr

/-! ### The level weights and the selector -/

theorem dfn_wt {α : Type} [Fintype α] {m : ℕ} {F : (α → ℝ) → CompactConvex m}
    (hFam : DFamG L A F) {Λ : ℝ} (hAs : ∀ i, DConst L A (Aseq m Λ i)) (j : ℕ) :
    DFn L A (fun t => wt (chiSeq (Aseq m Λ) lamC (rhoSeq m (F t))) j) := by
  have hχ : ∀ i, DFn L A (fun t => chiSeq (Aseq m Λ) lamC (rhoSeq m (F t)) i) := fun i =>
    dfn_cutW hF (hAs i) (dconst_of_eq hF 2 (by unfold lamC; norm_num)) (dfn_rhoW hF hFam _)
      (dfn_rhoW hF hFam _)
  exact DFn.mul hF (DFn.prod hF (range j) fun i _ => DFn.sub hF (dfn_one hF) (hχ i)) (hχ j)

/-- **Every level of the Steiner-free selector preserves definability**, for an `A`-definable
aspect `Λ`. -/
theorem seldef_Qsel (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) {Λ : ℝ}
    (hΛ : DConst L A Λ) : ∀ e, SelDef L A (Qsel m Q e Λ) := by
  have hpar := dconst_params hF m hΛ
  intro e
  induction e using Nat.strong_induction_on with
  | _ e IH =>
  cases e with
  | zero => rw [Qsel_zero]; exact seldef_eval hF (Q Λ)
  | succ e =>
      intro α _ G hG i
      have hstep : ∀ j ∈ range (min (e + 1) (m - 1)), DFn L A (fun t =>
          stepQ m Λ j (Q Λ).eval (Qsel m Q (e - j) Λ) (Sand m (e - j) Λ)
            (G t) i) := fun j _ =>
        seldef_stepQ hF m Λ j (hpar j).2.2 (seldef_eval hF (Q Λ)) (IH (e - j) (by omega))
          (regdef_sand hF m (e - j) hΛ) α G hG i
      refine (DFn.add hF (dfn_eval hF (Q Λ) hG i) (DFn.sum hF _ fun j hj => DFn.mul hF
        (dfn_wt hF hG (fun i => (hpar i).2.1) j)
          (DFn.sub hF (hstep j hj) (dfn_eval hF (Q Λ) hG i)))).congr fun t => ?_
      rw [Qsel_succ]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- **`Qsel` is definable along definable families**, over any parameter set `A` for which `Λ`
is `A`-definable; in particular over `∅` for rational `Λ`. -/
theorem qsel_definable (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) (e : ℕ) {Λ : ℝ}
    (hΛ : DConst L A Λ) {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m} (hFam : DFamC L A F)
    (i : Fin m) : DFn L A (fun t => Qsel m Q e Λ (F t) i) :=
  seldef_Qsel hF m Q hΛ e (Fin p) F (dfamG_of_dfamC hFam) i

end QselDefinable

namespace QselDefinable

open RealDefinability FrameAlignedDefinable DesignSelector RationalDesigns EuclideanGeometry
  WidthDefinable

/-- The field operations of the semialgebraic structure, over any parameter set. -/
theorem fieldDef_ring_set (A : Set ℝ) : @FieldDef ℝ _ Language.ring ringStr A := by
  letI : Language.ring.Structure ℝ := ringStr
  exact ⟨fieldDef_ring.add.mono (empty_subset _), fieldDef_ring.mul.mono (empty_subset _),
    fieldDef_ring.le.mono (empty_subset _)⟩

/-- **`Qsel` is semialgebraic along semialgebraic families**: for a rational aspect `Λ`, along a
family definable over `A` in the language of rings it is definable over the same `A`; over `∅`
it uses no parameters. -/
theorem qsel_semialgebraic (m : ℕ) (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) (e : ℕ)
    (q : ℚ) (A : Set ℝ) {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m}
    (hFam : @DFamC Language.ring ringStr A p m F) (i : Fin m) :
    @DFn ℝ Language.ring ringStr A _ (fun t => Qsel m Q e (q : ℝ) (F t) i) :=
  @qsel_definable Language.ring ringStr A (fieldDef_ring_set A) m Q e _
    (@dconst_rat Language.ring ringStr A (fieldDef_ring_set A) q) p F hFam i

/-- The aspect `4 m³` is rational. -/
lemma aspect_rat (m : ℕ) : (((4 * m ^ 3 : ℕ) : ℚ) : ℝ) = 4 * (m : ℝ) ^ 3 := by push_cast; ring

/-- **The Steiner-free selector, with definability.** For every choice of reference designs,
`s = Qsel m Q m (4 m³)` is translation equivariant, selects a point of every compact convex body,
is Hausdorff–Lipschitz with a constant at most `10¹⁹ m²¹`, and is definable along definable
families over the same parameters, in every structure on `ℝ` in which the field operations are
definable over those parameters. Over `∅` the selector uses no parameters. -/
theorem steinerFree_selector_definable (m : ℕ) (hm : 1 ≤ m)
    (Q : ∀ Λ : ℝ, RationalDesign m (etaRef m Λ)) :
    ∃ C : ℝ, 0 ≤ C ∧ C ≤ 10 ^ 19 * (m : ℝ) ^ 21 ∧
      (∀ (K : CompactConvex m) (a : Fin m → ℝ),
        Qsel m Q m (4 * (m : ℝ) ^ 3) (translateCC K a) = Qsel m Q m (4 * (m : ℝ) ^ 3) K + a) ∧
      (∀ K : CompactConvex m, Qsel m Q m (4 * (m : ℝ) ^ 3) K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex m) (δ : ℝ), 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (Qsel m Q m (4 * (m : ℝ) ^ 3) K - Qsel m Q m (4 * (m : ℝ) ^ 3) L) ≤ C * δ) ∧
      (∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] (A : Set ℝ), FieldDef L A →
        ∀ {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m}, DFamC L A F →
          ∀ i, DFn L A (fun t => Qsel m Q m (4 * (m : ℝ) ^ 3) (F t) i)) := by
  obtain ⟨C, hC0, hCm, htr, hmem, hlip⟩ := steinerFree_selector m hm Q
  exact ⟨C, hC0, hCm, htr, hmem, hlip, fun L _ A hF p F hFam i =>
    qsel_definable hF m Q m (dconst_of_eq hF _ (aspect_rat m)) hFam i⟩

/-- **A semialgebraic Hausdorff–Lipschitz selector of all compact convex bodies, with a
polynomial constant.** It is definable without parameters along every family definable without
parameters, and over `A` along every family definable over `A`. -/
theorem exists_semialgebraic_steinerFree_selector (m : ℕ) (hm : 1 ≤ m) :
    ∃ (s : CompactConvex m → Fin m → ℝ) (C : ℝ), 0 ≤ C ∧ C ≤ 10 ^ 19 * (m : ℝ) ^ 21 ∧
      (∀ (K : CompactConvex m) (a : Fin m → ℝ), s (translateCC K a) = s K + a) ∧
      (∀ K : CompactConvex m, s K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex m) (δ : ℝ), 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (s K - s L) ≤ C * δ) ∧
      (∀ (A : Set ℝ) {p : ℕ} {F : (Fin p → ℝ) → CompactConvex m},
        @DFamC Language.ring ringStr A p m F →
          ∀ i, @DFn ℝ Language.ring ringStr A _ (fun t => s (F t) i)) := by
  obtain ⟨Q⟩ := exists_refDesigns hm
  obtain ⟨C, hC0, hCm, htr, hmem, hlip⟩ := steinerFree_selector m hm Q
  refine ⟨Qsel m Q m (4 * (m : ℝ) ^ 3), C, hC0, hCm, htr, hmem, hlip, fun A p F hFam i => ?_⟩
  have := qsel_semialgebraic m Q m ((4 * m ^ 3 : ℕ) : ℚ) A hFam i
  rwa [aspect_rat] at this

end QselDefinable
end DefinableSelector
