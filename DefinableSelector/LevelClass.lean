import DefinableSelector.LevelTail

/-!
# The sandwiched classes of the level recursion

`Sand N d Λ` is the class of bodies `S ⊂ ℝ^N` sandwiched in some frame between nonincreasing
widths `lo ≤ hi` with `hi ≤ Λ · lo` coordinatewise and `hi_i = 0` for `i ≥ d`. It contains every
body of dimension at most `d` whose frame has aspect at most `Λ`, flat bodies included. Its facts:

* `sand_translate`: the class is translation invariant;
* `sw_rho_lo`, `sw_rho_hi`: `lo_i ≤ ρ_{i+1}(S) ≤ √N · hi_i` (Courant–Fischer in the frame);
* `rhoW_anti`, `rhoSeq_*`: the min–max widths are nonnegative, nonincreasing and `1`-Lipschitz;
* `sand_full`: a full-dimensional body lies in `Sand N N (4N³)` (sorted ellipsoid frame);
* `slice_sand`: a re-framed slice of a level lies in a class of lower effective dimension;
* `step_class`: a body of `Sand` meeting the numerical conditions of one level lies in that
  level's step class, with the lower `Sand` class as its tail class.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace LevelClass

open EuclideanGeometry RotatedFrame MinMaxWidth SliceSandwich FlagSlices FlagSW FlagChain
  GapRecursion GaussianSteiner SubspaceSteiner FlagSWExist LevelTail

variable {N : ℕ}

/-! ### The min–max widths -/

lemma zero_mem_widthSet (K : CompactConvex N) {j : ℕ} (hjN : j ≤ N) : (0 : ℝ) ∈ widthSet K j := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := j)
    (by rw [card_univ, Fintype.card_fin]; exact hjN)
  exact ⟨coordSpan S, by rw [finrank_coordSpan, hS], fun u _ _ => halfW_nonneg K u⟩

lemma rhoW_nonneg (K : CompactConvex N) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) : 0 ≤ rhoW K j :=
  le_csSup (bddAbove_widthSet K hj) (zero_mem_widthSet K hjN)

lemma rhoW_succ_le (K : CompactConvex N) {j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) :
    rhoW K (j + 1) ≤ rhoW K j := by
  refine csSup_le (widthSet_nonempty K hjN) ?_
  rintro r ⟨V, hV, h⟩
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := V) (n := j)
    (by rw [hV]; omega)
  have hf' : LinearIndependent ℝ (V.subtype ∘ f) := hf.map' V.subtype (Submodule.ker_subtype V)
  refine le_csSup (bddAbove_widthSet K hj)
    ⟨Submodule.span ℝ (Set.range (V.subtype ∘ f)), ?_, fun u hu hu1 => h u ?_ hu1⟩
  · rw [finrank_span_eq_card hf', Fintype.card_fin]
  · exact (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (f i).2)) hu

lemma rhoW_anti (K : CompactConvex N) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    rhoW K b ≤ rhoW K a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih => exact (rhoW_succ_le K (ha.trans hab) hbN).trans (ih (by omega))

lemma halfW_translate (K : CompactConvex N) (a u : Fin N → ℝ) :
    halfW (translateCC K a) u = halfW K u := by
  unfold halfW
  rw [supp_translateCC, supp_translateCC, dot_neg_right]; ring

lemma rhoW_translate (K : CompactConvex N) (a : Fin N → ℝ) (j : ℕ) :
    rhoW (translateCC K a) j = rhoW K j := by
  unfold rhoW widthSet
  simp only [halfW_translate]

/-- The width sequence `ρ_{min(i+1, N)}`. -/
noncomputable def rhoSeq (N : ℕ) (K : CompactConvex N) (i : ℕ) : ℝ := rhoW K (min (i + 1) N)

lemma rhoSeq_anti (hN : 1 ≤ N) (K : CompactConvex N) : Antitone (rhoSeq N K) := fun i l hil =>
  rhoW_anti K (by omega) (by omega) (min_le_right _ _)

lemma rhoSeq_nonneg (hN : 1 ≤ N) (K : CompactConvex N) (i : ℕ) : 0 ≤ rhoSeq N K i :=
  rhoW_nonneg K (by omega) (min_le_right _ _)

lemma rhoSeq_lip (hN : 1 ≤ N) {K L : CompactConvex N} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (i : ℕ) : |rhoSeq N K i - rhoSeq N L i| ≤ δ :=
  rhoW_lip hH (by omega) (min_le_right _ _)

lemma rhoSeq_translate (K : CompactConvex N) (a : Fin N → ℝ) :
    rhoSeq N (translateCC K a) = rhoSeq N K := by
  funext i; exact rhoW_translate K a _

lemma rhoSeq_eq (K : CompactConvex N) {i : ℕ} (hi : i + 1 ≤ N) : rhoSeq N K i = rhoW K (i + 1) := by
  unfold rhoSeq; rw [min_eq_left hi]

/-! ### The sandwich in frame form -/

section Frame

variable {A : Matrix (Fin N) (Fin N) ℝ} {hA : IsOrthMat A} {S : CompactConvex N}
  {c Win Wout : Fin N → ℝ}

lemma sw_in (h : SW A hA S c Win Wout) :
    ∀ y : Fin N → ℝ, (∀ i, |y i| ≤ Win i) → Aᵀ *ᵥ c + Aᵀ *ᵥ y ∈ S.carrier := by
  intro y hy
  obtain ⟨x, hx, hxe⟩ := (mem_rotCC hA S).mp (h.1 y hy)
  rw [← mulVec_add, ← hxe, hA.transpose_mulVec_mulVec]; exact hx

lemma sw_out (h : SW A hA S c Win Wout) :
    ∀ x ∈ S.carrier, ∀ i, |(A *ᵥ (x - Aᵀ *ᵥ c)) i| ≤ Wout i := by
  intro x hx i
  have := h.2 (A *ᵥ x) ((mem_rotCC hA S).mpr ⟨x, hx, rfl⟩) i
  rwa [mulVec_sub, hA.mulVec_transpose_mulVec]

lemma sw_rho_lo {lo hi : ℕ → ℝ} (hlo : Antitone lo) (hlo0 : ∀ i, 0 ≤ lo i)
    (h : SW A hA S c (fun x => lo x) (fun x => hi x)) {i : ℕ} (hiN : i < N) :
    lo i ≤ rhoW S (i + 1) := by
  have := le_rhoW hA (a := fun x => lo x) (fun x => hlo0 x) (sw_in h) (Finset.Iic ⟨i, hiN⟩)
    ⟨⟨i, hiN⟩, Finset.mem_Iic.mpr le_rfl⟩ (hlo0 i)
    (fun l hl => hlo (show (l : ℕ) ≤ i from Fin.le_def.mp (Finset.mem_Iic.mp hl)))
  rwa [Fin.card_Iic] at this

lemma sw_rho_hi {lo hi : ℕ → ℝ} (hhi : Antitone hi)
    (h : SW A hA S c (fun x => lo x) (fun x => hi x)) {i : ℕ} (hiN : i < N) :
    rhoW S (i + 1) ≤ Real.sqrt N * hi i := by
  have hc : (Finset.Ici (⟨i, hiN⟩ : Fin N)).card = N - i := by rw [Fin.card_Ici]
  exact rhoW_le hA (b := fun x => hi x) (sw_out h) (by omega) (Finset.Ici ⟨i, hiN⟩)
    (by rw [hc]; omega)
    (fun l hl => hhi (show i ≤ (l : ℕ) from Fin.le_def.mp (Finset.mem_Ici.mp hl)))

end Frame

/-! ### The class -/

/-- **The sandwiched class** `Sand N d Λ`: bodies sandwiched in a frame between nonincreasing
widths `lo ≤ hi` with `hi ≤ Λ lo` and no outer width from position `d` on. -/
def Sand (N d : ℕ) (Λ : ℝ) (S : CompactConvex N) : Prop :=
  ∃ (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsOrthMat A) (c : Fin N → ℝ) (lo hi : ℕ → ℝ),
    Antitone lo ∧ Antitone hi ∧ (∀ i, 0 ≤ lo i) ∧ (∀ i, lo i ≤ hi i) ∧
    (∀ i, hi i ≤ Λ * lo i) ∧ (∀ i, d ≤ i → hi i = 0) ∧
    SW A hA S c (fun x => lo x) (fun x => hi x)

lemma sand_translate {d : ℕ} {Λ : ℝ} {S : CompactConvex N} (h : Sand N d Λ S)
    (a : Fin N → ℝ) : Sand N d Λ (translateCC S a) := by
  obtain ⟨A, hA, c, lo, hi, h1, h2, h3, h4, h5, h6, hSW⟩ := h
  refine ⟨A, hA, c + A *ᵥ a, lo, hi, h1, h2, h3, h4, h5, h6, fun y hy => ?_, fun z hz i => ?_⟩
  · obtain ⟨x, hx, hxe⟩ := (mem_rotCC hA S).mp (hSW.1 y hy)
    refine (mem_rotCC hA _).mpr ⟨x + a, ⟨x, hx, rfl⟩, ?_⟩
    rw [mulVec_add, hxe]; abel
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := (mem_rotCC hA _).mp hz
    have := hSW.2 (A *ᵥ x) ((mem_rotCC hA S).mpr ⟨x, hx, rfl⟩) i
    rwa [mulVec_add, show A *ᵥ x + A *ᵥ a - (c + A *ᵥ a) = A *ᵥ x - c by abel]

/-- Extension of a function on `Fin N` by zero. -/
noncomputable def extF (N : ℕ) (f : Fin N → ℝ) (i : ℕ) : ℝ := if h : i < N then f ⟨i, h⟩ else 0

lemma extF_fin (f : Fin N → ℝ) (x : Fin N) : extF N f x = f x := by
  unfold extF; rw [dif_pos x.2]

lemma extF_ge (f : Fin N → ℝ) {i : ℕ} (h : N ≤ i) : extF N f i = 0 := by
  unfold extF; rw [dif_neg (by omega)]

lemma extF_nonneg {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ℕ) : 0 ≤ extF N f i := by
  unfold extF; split_ifs
  · exact hf _
  · exact le_rfl

lemma extF_anti {f : Fin N → ℝ} (hf : Antitone f) (hf0 : ∀ i, 0 ≤ f i) : Antitone (extF N f) := by
  intro i l hil
  by_cases hl : l < N
  · have hi : i < N := by omega
    unfold extF; rw [dif_pos hl, dif_pos hi]
    exact hf (Fin.mk_le_mk.mpr hil)
  · rw [extF_ge f (by omega)]; exact extF_nonneg hf0 i

lemma extF_le {f g : Fin N → ℝ} (h : ∀ i, f i ≤ g i) (i : ℕ) : extF N f i ≤ extF N g i := by
  unfold extF; split_ifs
  · exact h _
  · exact le_rfl

/-- **A full-dimensional body lies in `Sand N N (4N³)`.** -/
theorem sand_full (hN : 1 ≤ N) (K : CompactConvex N)
    (hfull : ∃ w : Fin (N + 1) → Fin N → ℝ, (∀ i, w i ∈ K.carrier) ∧
      (SimplexRounding.edgeMat w).det ≠ 0) :
    Sand N N (4 * (N : ℝ) ^ 3) K := by
  obtain ⟨A, hA, z, σ, hσ, hanti, hSW, -, -⟩ := FlagTree.sorted_frame K hN hfull
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by positivity
  have hlo0 : ∀ i, 0 ≤ σ i / (2 * (N : ℝ) ^ 2) := fun i => div_nonneg (hσ i).le hN2.le
  have hhi0 : ∀ i, 0 ≤ 2 * (N : ℝ) * σ i := fun i => by have := hσ i; positivity
  refine ⟨A, hA, z, extF N fun i => σ i / (2 * (N : ℝ) ^ 2), extF N fun i => 2 * N * σ i,
    extF_anti (fun a b hab => div_le_div_of_nonneg_right (hanti hab) hN2.le) hlo0,
    extF_anti (fun a b hab => mul_le_mul_of_nonneg_left (hanti hab) (by positivity)) hhi0,
    extF_nonneg hlo0, extF_le (fun i => ?_), fun i => ?_, fun i hi => extF_ge _ hi, ?_⟩
  · have h1 : σ i / (2 * (N : ℝ) ^ 2) ≤ σ i :=
      div_le_self (hσ i).le (by nlinarith)
    have h2 : σ i ≤ 2 * N * σ i := le_mul_of_one_le_left (hσ i).le (by linarith)
    linarith
  · unfold extF; split_ifs
    · apply le_of_eq; field_simp; ring
    · simp
  · have e1 : (fun x : Fin N => extF N (fun i => σ i / (2 * (N : ℝ) ^ 2)) x) =
        fun i => σ i / (2 * (N : ℝ) ^ 2) := funext fun x => extF_fin _ x
    have e2 : (fun x : Fin N => extF N (fun i => 2 * (N : ℝ) * σ i) x) =
        fun i => 2 * (N : ℝ) * σ i := funext fun x => extF_fin _ x
    rw [e1, e2]; exact hSW

/-! ### Coordinates of a level -/

/-- The level coordinates `Fin ((j+1) + (0 + (m-(j+1))))` are those of `ℝ^m`. -/
def castE (m j : ℕ) (h : j + 1 ≤ m) : Fin ((j + 1) + (0 + (m - (j + 1)))) ≃ Fin m :=
  finCongr (by omega)

/-- The relabelling of `ℝ^m` that puts the `j+1` base coordinates of a level last. -/
def flipE (m j : ℕ) (h : j + 1 ≤ m) : Fin m ≃ Fin ((j + 1) + (0 + (m - (j + 1)))) :=
  (finCongr (by omega : m = (0 + (m - (j + 1))) + (j + 1))).trans finAddFlip

lemma flipE_lt {m j : ℕ} (h : j + 1 ≤ m) (i : Fin m) (hi : (i : ℕ) < m - (j + 1)) :
    flipE m j h i = Fin.natAdd (j + 1) (⟨i, by omega⟩ : Fin (0 + (m - (j + 1)))) := by
  have e : finCongr (by omega : m = (0 + (m - (j + 1))) + (j + 1)) i =
      Fin.castAdd (j + 1) (⟨i, by omega⟩ : Fin (0 + (m - (j + 1)))) := Fin.ext rfl
  simp only [flipE, Equiv.trans_apply, e, finAddFlip_apply_castAdd]

lemma flipE_ge {m j : ℕ} (h : j + 1 ≤ m) (i : Fin m) (hi : m - (j + 1) ≤ (i : ℕ)) :
    flipE m j h i = Fin.castAdd (0 + (m - (j + 1)))
      (⟨i - (m - (j + 1)), by have := i.2; omega⟩ : Fin (j + 1)) := by
  have e : finCongr (by omega : m = (0 + (m - (j + 1))) + (j + 1)) i =
      Fin.natAdd (0 + (m - (j + 1)))
        (⟨i - (m - (j + 1)), by have := i.2; omega⟩ : Fin (j + 1)) :=
    Fin.ext (by simp only [finCongr_apply, Fin.coe_cast, Fin.coe_natAdd]; omega)
  simp only [flipE, Equiv.trans_apply, e, finAddFlip_apply_natAdd]

lemma transportCC_rfl {a : ℕ} (S : CompactConvex a) : transportCC (finCongr (rfl : a = a)) S = S := by
  apply CompactConvex.ext'
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

lemma steiner_cast {a b : ℕ} (h : a = b) (S : CompactConvex b) :
    tvec (finCongr h).symm (steinerPoint (transportCC (finCongr h) S)) = steinerPoint S := by
  subst h; rw [transportCC_rfl]; rfl

lemma rhoW_cast {a b : ℕ} (h : a = b) (S : CompactConvex b) (j : ℕ) :
    rhoW (transportCC (finCongr h) S) j = rhoW S j := by
  subst h; rw [transportCC_rfl]

/-! ### Slices and steps -/

/-- **A re-framed slice lies in a lower class.** -/
theorem slice_sand {m j E d : ℕ} (h : j + 1 ≤ m) (hd : d + (j + 1) = E)
    {lo hi : ℕ → ℝ} (hlo : Antitone lo) (hhi : Antitone hi) (hlo0 : ∀ i, 0 ≤ lo i)
    (hlohi : ∀ i, lo i ≤ hi i) {Λ Λ' μ C : ℝ} (hfat : ∀ i, hi i ≤ Λ * lo i)
    (hzero : ∀ i, E ≤ i → hi i = 0) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hC : 1 ≤ C)
    (hΛ' : 4 * C * Λ ≤ Λ' * μ)
    {S' : CompactConvex ((j + 1) + (0 + (m - (j + 1))))}
    {A' : Matrix (Fin ((j + 1) + (0 + (m - (j + 1))))) (Fin ((j + 1) + (0 + (m - (j + 1))))) ℝ}
    {hA' : IsOrthMat A'} {c' : Fin ((j + 1) + (0 + (m - (j + 1)))) → ℝ}
    (hSW : SW A' hA' S' c' (Fin.append (0 : Fin (j + 1) → ℝ) fun i => μ / 4 * lo (j + 1 + i))
      (Fin.append (0 : Fin (j + 1) → ℝ) fun i => C * hi (j + 1 + i))) :
    Sand m d Λ' (transportCC (flipE m j h) S') := by
  have hhi0 : ∀ i, 0 ≤ hi i := fun i => (hlo0 i).trans (hlohi i)
  have hC0 : 0 ≤ C := by linarith
  set lo' : ℕ → ℝ := fun i => if i < m - (j + 1) then μ / 4 * lo (j + 1 + i) else 0 with hlo'
  set hi' : ℕ → ℝ := fun i => if i < m - (j + 1) then C * hi (j + 1 + i) else 0 with hhi'
  have hlo'0 : ∀ i, 0 ≤ lo' i := fun i => by
    simp only [hlo']; split_ifs
    · exact mul_nonneg (by positivity) (hlo0 _)
    · exact le_rfl
  have hhi'0 : ∀ i, 0 ≤ hi' i := fun i => by
    simp only [hhi']; split_ifs
    · exact mul_nonneg hC0 (hhi0 _)
    · exact le_rfl
  have hT := sw_transport (flipE m j h) hSW
  refine ⟨frameT (flipE m j h) A', isOrthMat_frameT (flipE m j h) hA', tvec (flipE m j h) c',
    lo', hi', fun i l hil => ?_, fun i l hil => ?_, hlo'0, fun i => ?_, fun i => ?_,
    fun i hi => ?_, sw_mono hT (fun x => ?_) (fun x => ?_)⟩
  · by_cases hl : l < m - (j + 1)
    · simp only [hlo', if_pos hl, if_pos (show i < m - (j + 1) by omega)]
      exact mul_le_mul_of_nonneg_left (hlo (by omega)) (by positivity)
    · simp only [hlo', if_neg hl]; exact hlo'0 i
  · by_cases hl : l < m - (j + 1)
    · simp only [hhi', if_pos hl, if_pos (show i < m - (j + 1) by omega)]
      exact mul_le_mul_of_nonneg_left (hhi (by omega)) hC0
    · simp only [hhi', if_neg hl]; exact hhi'0 i
  · simp only [hlo', hhi']; split_ifs
    · have h1 : μ / 4 * lo (j + 1 + i) ≤ lo (j + 1 + i) := by
        have := hlo0 (j + 1 + i); nlinarith
      have h2 : hi (j + 1 + i) ≤ C * hi (j + 1 + i) := le_mul_of_one_le_left (hhi0 _) hC
      linarith [hlohi (j + 1 + i)]
    · exact le_rfl
  · simp only [hlo', hhi']; split_ifs
    · have h1 := mul_le_mul_of_nonneg_left (hfat (j + 1 + i)) hC0
      have h2 : C * (Λ * lo (j + 1 + i)) ≤ Λ' * (μ / 4 * lo (j + 1 + i)) := by
        have := hlo0 (j + 1 + i); nlinarith
      linarith
    · simp
  · simp only [hhi']; split_ifs
    · rw [hzero _ (by omega), mul_zero]
    · rfl
  · simp only [tvec]
    by_cases hx : (x : ℕ) < m - (j + 1)
    · rw [flipE_lt h x hx, Fin.append_right]
      simp only [hlo', if_pos hx]; exact le_rfl
    · rw [flipE_ge h x (by omega), Fin.append_left]
      simp only [hlo', if_neg hx]; exact le_rfl
  · simp only [tvec]
    by_cases hx : (x : ℕ) < m - (j + 1)
    · rw [flipE_lt h x hx, Fin.append_right]
      simp only [hhi', if_pos hx]; exact le_rfl
    · rw [flipE_ge h x (by omega), Fin.append_left]
      simp only [hhi', if_neg hx]; exact le_rfl

set_option maxHeartbeats 2000000 in
/-- **A body of `Sand` meeting one level's conditions lies in its step class**, with the lower
`Sand` class (re-framed by `flipE`) as tail class. -/
theorem step_class {m j E d : ℕ} (hjm : j + 1 < m) (hd : d + (j + 1) = E)
    (V : LevelData (j + 1) (0 + (m - (j + 1)))) {P : ℝ} (hV : LevelOK V (Lof (j + 1) P))
    {S : CompactConvex m} {A : Matrix (Fin m) (Fin m) ℝ} {hA : IsOrthMat A} {c : Fin m → ℝ}
    {lo hi : ℕ → ℝ} (hlo : Antitone lo) (hhi : Antitone hi) (hlo0 : ∀ i, 0 ≤ lo i)
    (hlohi : ∀ i, lo i ≤ hi i) {Λ Λ' : ℝ} (hfat : ∀ i, hi i ≤ Λ * lo i)
    (hzero : ∀ i, E ≤ i → hi i = 0) (hSW : SW A hA S c (fun x => lo x) (fun x => hi x))
    (hr : 0 < lo j) (hRe : hi 0 ≤ P * lo j)
    (ht : hi (j + 1) ≤ V.κ / (4 * (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1)) * lo j)
    (hΛ' : 4 * (5 / 2 + 2 * V.s) * Λ ≤
      Λ' * (V.β / (2 * (Lof (j + 1) P + 1) + V.β))) :
    StepReg V.D V.Q V.c V.κ V.Θ V.β
      (fun S' => Sand m d Λ' (transportCC (flipE m j hjm.le) S'))
      (transportCC (castE m j hjm.le) S) := by
  have hhi0 : ∀ i, 0 ≤ hi i := fun i => (hlo0 i).trans (hlohi i)
  have hpc : (((0 + (m - (j + 1)) : ℕ) : ℝ)) = ((m - (j + 1) : ℕ) : ℝ) := by rw [Nat.zero_add]
  have hs0 := hV.s0
  have hκ := hV.κpos
  -- the sandwich in the level coordinates
  have hSW' : SW (frameT (castE m j hjm.le) A) (isOrthMat_frameT (castE m j hjm.le) hA)
      (transportCC (castE m j hjm.le) S) (tvec (castE m j hjm.le) c)
      (Fin.append (fun _ : Fin (j + 1) => lo j) fun i => lo (j + 1 + i))
      (Fin.append (fun _ : Fin (j + 1) => hi 0) fun i => hi (j + 1 + i)) := by
    refine sw_mono (sw_transport (castE m j hjm.le) hSW) (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hlo (show (l : ℕ) ≤ j by omega)
      · rw [Fin.append_right]; exact le_rfl
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [Fin.append_left]; exact hhi (Nat.zero_le _)
      · rw [Fin.append_right]; exact le_rfl
  -- the level inequalities
  have hps0 : 0 ≤ ((m - (j + 1) : ℕ) : ℝ) * hi (j + 1) := mul_nonneg (Nat.cast_nonneg _) (hhi0 _)
  have hps : ((m - (j + 1) : ℕ) : ℝ) * hi (j + 1) ≤ ((0 + (m - (j + 1)) : ℕ) : ℝ) *
      (V.κ / (4 * (((0 + (m - (j + 1)) : ℕ) : ℝ) + 1))) * lo j := by
    rw [mul_assoc]
    conv_lhs => rw [← hpc]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
  obtain ⟨h1, h2, h3, h4⟩ := level_ineq hV hr hRe (hhi0 0) hps0 hps
  refine level_reg V hSW' hr (hhi0 0) (fun i => hlo0 _) (fun i l hil => hlo (by omega))
    (fun i l hil => hhi (by omega)) (t := hi (j + 1)) (fun i => hhi (by omega)) (hhi0 _) hV.sn
    ?_ h1 h2 h3 ?_
  · -- the base condition
    have hsum : ∑ i : Fin (0 + (m - (j + 1))), lo (j + 1 + i) ≤
        ((m - (j + 1) : ℕ) : ℝ) * hi (j + 1) := by
      calc ∑ i : Fin (0 + (m - (j + 1))), lo (j + 1 + i)
          ≤ ∑ _i : Fin (0 + (m - (j + 1))), hi (j + 1) :=
            Finset.sum_le_sum fun i _ => (hlo (by omega)).trans (hlohi _)
        _ = ((m - (j + 1) : ℕ) : ℝ) * hi (j + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpc]
    have hsum0 : 0 ≤ ∑ i : Fin (0 + (m - (j + 1))), lo (j + 1 + i) :=
      Finset.sum_nonneg fun i _ => hlo0 _
    have hκh := hV.κh
    have hs1 := hV.s1
    have : V.s * ∑ i : Fin (0 + (m - (j + 1))), lo (j + 1 + i) ≤
        ∑ i : Fin (0 + (m - (j + 1))), lo (j + 1 + i) := by
      nlinarith
    nlinarith
  · -- the tail class
    intro μ hμlo hμ0 hμ1 S' A' hA' c' hS'
    have hβ := hV.β
    have hLof := Lof_nonneg (j + 1) P
    have hB0 : 0 ≤ 2 * (((j + 1 : ℕ) : ℝ) * hi 0 + ((m - (j + 1) : ℕ) : ℝ) * hi (j + 1)) := by
      have := hhi0 0; positivity
    have hμl : V.β / (2 * (Lof (j + 1) P + 1) + V.β) ≤ μ := by
      refine le_trans ?_ hμlo
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hC : (1 : ℝ) ≤ 5 / 2 + 2 * V.s := by linarith
    have hΛ'0 : 0 ≤ Λ' := by
      by_contra hneg
      push_neg at hneg
      have : 0 < V.β / (2 * (Lof (j + 1) P + 1) + V.β) := by positivity
      have hΛ0 : 0 ≤ Λ := by
        by_contra hΛn; push_neg at hΛn
        have := hfat 0; have := hlo0 0; have := hhi0 0
        have hl0 : lo 0 = 0 := by nlinarith
        linarith [hlo (Nat.zero_le j), hr]
      nlinarith
    exact slice_sand hjm.le hd hlo hhi hlo0 hlohi hfat hzero hμ0 hμ1 hC
      (hΛ'.trans (mul_le_mul_of_nonneg_left hμl hΛ'0)) hS'

end LevelClass
end DefinableSelector
