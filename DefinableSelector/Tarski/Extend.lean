import DefinableSelector.Tarski.CellSign

/-!
# Adding a polynomial to a cell correspondence

Let `e` be a cell correspondence for a family `S` that contains (a representative of) the
derivative of `p`. If `p` has the same degree, the same leading sign and the same sign at
corresponding roots of `S` on both sides, then `e` extends to a cell correspondence for
`insert p S` (`Corr.extend`): each new root of `p` lies alone in its cell of `S`
(`root_unique`), the cell contains a root iff the end signs and the sign of `p'` satisfy
`exists_root_iff`, which transfers, and the new root is sent to the root in the corresponding
cell.
-/

namespace DefinableSelector
namespace Tarski

open Polynomial Finset

set_option linter.unusedSectionVars false

variable {A : Type*} [CommRing A] [DecidableEq A]
variable {M N : Type*} [LinearOrderedField M] [IsRCF M] [LinearOrderedField N] [IsRCF N]
variable {f : A →+* M} {g : A →+* N}

lemma mem_Z_insert {P : Finset A[X]} {p : A[X]} {x : M} :
    x ∈ Z f (insert p P) ↔ x ∈ Z f P ∨ (p.map f ≠ 0 ∧ (p.map f).eval x = 0) := by
  simp only [mem_Z, Finset.mem_insert]
  constructor
  · rintro ⟨q, hq | hq, h1, h2⟩
    · subst hq; exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨q, hq, h1, h2⟩
  · rintro (⟨q, hq, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨q, Or.inr hq, h1, h2⟩
    · exact ⟨p, Or.inl rfl, h1, h2⟩

section Extend

variable {S : Finset A[X]} {e : M → N} (hC : Corr f g S e) {p : A[X]}
  (hpf : p.map f ≠ 0) (hpg : p.map g ≠ 0)
  (hdeg : (p.map f).natDegree = (p.map g).natDegree)
  (hlc : SignType.sign (p.map f).leadingCoeff = SignType.sign (p.map g).leadingCoeff)
  (hZf : ∀ c, (derivative (p.map f)).eval c = 0 → c ∈ Z f S)
  (hZg : ∀ c, (derivative (p.map g)).eval c = 0 → c ∈ Z g S)
  (hH : ∀ z ∈ Z f S, sg f p z = sg g p (e z))
  (hder : ∃ q ∈ S, q.map f = derivative (p.map f) ∧ q.map g = derivative (p.map g))

/-- Corresponding points have derivatives of the same sign. -/
lemma sign_deriv_transfer (hder : ∃ q ∈ S, q.map f = derivative (p.map f) ∧
      q.map g = derivative (p.map g)) {x : M} {y : N} (hxy : SameOn f g S x y) :
    SignType.sign ((derivative (p.map f)).eval x) = SignType.sign ((derivative (p.map g)).eval y) := by
  obtain ⟨q, hq, h1, h2⟩ := hder
  have := hxy q hq
  simp only [sg, h1, h2] at this
  exact this

include hC hH in
/-- The right-end signs of corresponding cells agree. -/
lemma sR_transfer (hlc : SignType.sign (p.map f).leadingCoeff =
      SignType.sign (p.map g).leadingCoeff) {x : M} {y : N}
    (hx : x ∉ Z f S) (hy : y ∉ Z g S) (hpos : ∀ z ∈ Z f S, z < x ↔ e z < y) :
    sR (Z f S) (p.map f) x = sR (Z g S) (p.map g) y := by
  set RM := (Z f S).filter (x < ·)
  set RN := (Z g S).filter (y < ·)
  have hfwd : ∀ z ∈ RM, e z ∈ RN := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    have : ¬ e z < y := fun h => absurd ((hpos z hz'.1).2 h) (not_lt.2 hz'.2.le)
    exact Finset.mem_filter.2 ⟨hC.maps z hz'.1, lt_of_le_of_ne (not_lt.1 this)
      fun h => hy (h ▸ hC.maps z hz'.1)⟩
  have hbwd : ∀ w ∈ RN, ∃ z ∈ RM, e z = w := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    obtain ⟨z, hz, rfl⟩ := hC.surj w hw'.1
    have : ¬ z < x := fun h => absurd ((hpos z hz).1 h) (not_lt.2 hw'.2.le)
    exact ⟨z, Finset.mem_filter.2 ⟨hz, lt_of_le_of_ne (not_lt.1 this)
      fun h => hx (h ▸ hz)⟩, rfl⟩
  unfold sR
  by_cases hRM : RM.Nonempty
  · have hRN : RN.Nonempty := let ⟨z, hz⟩ := hRM; ⟨e z, hfwd z hz⟩
    rw [dif_pos hRM, dif_pos hRN]
    set b := RM.min' hRM
    have hb := RM.min'_mem hRM
    have hmin : RN.min' hRN = e b := by
      refine le_antisymm (RN.min'_le _ (hfwd b hb)) (RN.le_min' _ _ fun w hw => ?_)
      obtain ⟨z, hz, rfl⟩ := hbwd w hw
      exact hC.le (Finset.mem_filter.1 hb).1 (Finset.mem_filter.1 hz).1 (RM.min'_le z hz)
    rw [hmin]
    exact hH b (Finset.mem_filter.1 hb).1
  · have hRN : ¬ RN.Nonempty := fun ⟨w, hw⟩ => let ⟨z, hz, _⟩ := hbwd w hw; hRM ⟨z, hz⟩
    rw [dif_neg hRM, dif_neg hRN, hlc]

include hC hH in
/-- The left-end signs of corresponding cells agree. -/
lemma sL_transfer (hdeg : (p.map f).natDegree = (p.map g).natDegree)
    (hlc : SignType.sign (p.map f).leadingCoeff = SignType.sign (p.map g).leadingCoeff)
    {x : M} {y : N}
    (hx : x ∉ Z f S) (hy : y ∉ Z g S) (hpos : ∀ z ∈ Z f S, z < x ↔ e z < y) :
    sL (Z f S) (p.map f) x = sL (Z g S) (p.map g) y := by
  set LM := (Z f S).filter (· < x)
  set LN := (Z g S).filter (· < y)
  have hfwd : ∀ z ∈ LM, e z ∈ LN := by
    intro z hz
    have hz' := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hC.maps z hz'.1, (hpos z hz'.1).1 hz'.2⟩
  have hbwd : ∀ w ∈ LN, ∃ z ∈ LM, e z = w := by
    intro w hw
    have hw' := Finset.mem_filter.1 hw
    obtain ⟨z, hz, rfl⟩ := hC.surj w hw'.1
    exact ⟨z, Finset.mem_filter.2 ⟨hz, (hpos z hz).2 hw'.2⟩, rfl⟩
  unfold sL
  by_cases hLM : LM.Nonempty
  · have hLN : LN.Nonempty := let ⟨z, hz⟩ := hLM; ⟨e z, hfwd z hz⟩
    rw [dif_pos hLM, dif_pos hLN]
    set a := LM.max' hLM
    have ha := LM.max'_mem hLM
    have hmax : LN.max' hLN = e a := by
      refine le_antisymm (LN.max'_le _ _ fun w hw => ?_) (LN.le_max' _ (hfwd a ha))
      obtain ⟨z, hz, rfl⟩ := hbwd w hw
      exact hC.le (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 ha).1 (LM.le_max' z hz)
    rw [hmax]
    exact hH a (Finset.mem_filter.1 ha).1
  · have hLN : ¬ LN.Nonempty := fun ⟨w, hw⟩ => let ⟨z, hz, _⟩ := hbwd w hw; hLM ⟨z, hz⟩
    rw [dif_neg hLM, dif_neg hLN, hlc, hdeg]

include hC hpf hpg hdeg hlc hZf hZg hH hder in
/-- **Root existence transfers between corresponding cells.** -/
lemma cell_root_transfer {x : M} {y : N} (hx : x ∉ Z f S) (hy : y ∉ Z g S)
    (hpos : ∀ z ∈ Z f S, z < x ↔ e z < y) :
    (∃ ρ, InCell (Z f S) x ρ ∧ (p.map f).eval ρ = 0) ↔
      (∃ ρ, InCell (Z g S) y ρ ∧ (p.map g).eval ρ = 0) := by
  rw [exists_root_iff hpf hZf hx, exists_root_iff hpg hZg hy,
    sR_transfer hC hH hlc hx hy hpos, sL_transfer hC hH hdeg hlc hx hy hpos,
    sign_deriv_transfer hder (hC.cell x y hx hy hpos)]

/-- The root of `p^g` in the cell of `N` corresponding to the cell of `x`. -/
def NRoot (e : M → N) (S : Finset A[X]) (p : A[X]) (f : A →+* M) (g : A →+* N) (x : M) (y : N) :
    Prop :=
  y ∉ Z g S ∧ (∀ z ∈ Z f S, z < x ↔ e z < y) ∧ (p.map g).eval y = 0

open Classical in
/-- The extended correspondence. -/
noncomputable def extendMap (e : M → N) (S : Finset A[X]) (p : A[X]) (f : A →+* M)
    (g : A →+* N) (x : M) : N :=
  if x ∈ Z f S then e x else if h : ∃ y, NRoot e S p f g x y then h.choose else 0

include hC hpf hpg hdeg hlc hZf hZg hH hder in
/-- **The extension theorem.** -/
theorem Corr.extend : Corr f g (insert p S) (extendMap e S p f g) := by
  classical
  set e' := extendMap e S p f g
  have he'S : ∀ z ∈ Z f S, e' z = e z := fun z hz => by simp [e', extendMap, hz]
  -- new roots have an image root in the corresponding cell
  have hnew : ∀ x, x ∉ Z f S → (p.map f).eval x = 0 → NRoot e S p f g x (e' x) := by
    intro x hx hr
    obtain ⟨y₀, hy₀, hpos₀⟩ := exists_pos_right _ _ e hC.maps hC.surj hC.mono hx
    obtain ⟨ρ, hρ, hρr⟩ := (cell_root_transfer hC hpf hpg hdeg hlc hZf hZg hH hder hx hy₀
      hpos₀).1 ⟨x, inCell_self hx, hr⟩
    have hex : ∃ y, NRoot e S p f g x y :=
      ⟨ρ, hρ.1, fun z hz => (hpos₀ z hz).trans (hρ.2 (e z) (hC.maps z hz)).symm, hρr⟩
    have : e' x = hex.choose := by simp [e', extendMap, hx, dif_pos hex]
    rw [this]
    exact hex.choose_spec
  -- uniqueness of the image root
  have huniq : ∀ x y₁ y₂, NRoot e S p f g x y₁ → NRoot e S p f g x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    have hc : InCell (Z g S) y₁ y₂ := ⟨h₂.1, fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hC.surj w hw
      rw [← h₁.2.1 z hz, ← h₂.2.1 z hz]⟩
    exact root_unique hpg hZg (inCell_self h₁.1) hc h₁.2.2 h₂.2.2
  have hnewZ : ∀ x, x ∉ Z f S → (p.map f).eval x = 0 → e' x ∈ Z g (insert p S) := by
    intro x hx hr
    exact mem_Z_insert.2 (Or.inr ⟨hpg, (hnew x hx hr).2.2⟩)
  refine ⟨fun q hq => ?_, fun z hz => ?_, fun w hw => ?_, fun z hz z' hz' hlt => ?_,
    fun z hz => ?_, fun x y hx hy hpos => ?_⟩
  · -- zero_iff
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨fun h => absurd h hpf, fun h => absurd h hpg⟩
    · exact hC.zero_iff q hq
  · -- maps
    rcases mem_Z_insert.1 hz with hz | ⟨-, hr⟩
    · rw [he'S z hz]; exact Z_mono (Finset.subset_insert _ _) (hC.maps z hz)
    · by_cases hzS : z ∈ Z f S
      · rw [he'S z hzS]; exact Z_mono (Finset.subset_insert _ _) (hC.maps z hzS)
      · exact hnewZ z hzS hr
  · -- surj
    rcases mem_Z_insert.1 hw with hw | ⟨-, hr⟩
    · obtain ⟨z, hz, rfl⟩ := hC.surj w hw
      exact ⟨z, Z_mono (Finset.subset_insert _ _) hz, he'S z hz⟩
    · by_cases hwS : w ∈ Z g S
      · obtain ⟨z, hz, rfl⟩ := hC.surj w hwS
        exact ⟨z, Z_mono (Finset.subset_insert _ _) hz, he'S z hz⟩
      obtain ⟨x₀, hx₀, hpos₀⟩ := exists_pos_left _ _ e hC.maps hC.surj hC.mono hwS
      obtain ⟨ρ, hρ, hρr⟩ := (cell_root_transfer hC hpf hpg hdeg hlc hZf hZg hH hder hx₀ hwS
        hpos₀).2 ⟨w, inCell_self hwS, hr⟩
      refine ⟨ρ, mem_Z_insert.2 (Or.inr ⟨hpf, hρr⟩), huniq ρ _ _ (hnew ρ hρ.1 hρr) ?_⟩
      exact ⟨hwS, fun z hz => (hρ.2 z hz).trans (hpos₀ z hz), hr⟩
  · -- mono
    rcases mem_Z_insert.1 hz with hzS | ⟨-, hzr⟩ <;> rcases mem_Z_insert.1 hz' with hz'S | ⟨-, hz'r⟩
    · rw [he'S z hzS, he'S z' hz'S]; exact hC.mono z hzS z' hz'S hlt
    · by_cases h' : z' ∈ Z f S
      · rw [he'S z hzS, he'S z' h']; exact hC.mono z hzS z' h' hlt
      rw [he'S z hzS]
      exact ((hnew z' h' hz'r).2.1 z hzS).1 hlt
    · by_cases h : z ∈ Z f S
      · rw [he'S z h, he'S z' hz'S]; exact hC.mono z h z' hz'S hlt
      rw [he'S z' hz'S]
      have hN := hnew z h hzr
      have : ¬ e z' < e' z := fun h' => absurd ((hN.2.1 z' hz'S).2 h') (not_lt.2 hlt.le)
      exact lt_of_le_of_ne (not_lt.1 this) fun h' => hN.1 (h' ▸ hC.maps z' hz'S)
    · by_cases h : z ∈ Z f S
      · by_cases h' : z' ∈ Z f S
        · rw [he'S z h, he'S z' h']; exact hC.mono z h z' h' hlt
        · rw [he'S z h]; exact ((hnew z' h' hz'r).2.1 z h).1 hlt
      by_cases h' : z' ∈ Z f S
      · rw [he'S z' h']
        have hN := hnew z h hzr
        have : ¬ e z' < e' z := fun h'' => absurd ((hN.2.1 z' h').2 h'') (not_lt.2 hlt.le)
        exact lt_of_le_of_ne (not_lt.1 this) fun h'' => hN.1 (h'' ▸ hC.maps z' h')
      -- two new roots: a root of `S` lies between them
      have hsep : ∃ t ∈ Z f S, z < t ∧ t < z' := by
        by_contra hno
        push_neg at hno
        have hc : InCell (Z f S) z z' := ⟨h', fun t ht => ⟨fun h1 => by
          by_contra h2
          exact absurd (hno t ht (lt_of_le_of_ne (not_lt.1 h2) fun h3 => h (h3 ▸ ht)))
            (not_le.2 h1), fun h1 => h1.trans hlt⟩⟩
        exact hlt.ne (root_unique hpf hZf (inCell_self h) hc hzr hz'r)
      obtain ⟨t, ht, h1, h2⟩ := hsep
      have hN := hnew z h hzr
      have hN' := hnew z' h' hz'r
      have a1 : ¬ e t < e' z := fun h'' => absurd ((hN.2.1 t ht).2 h'') (not_lt.2 h1.le)
      have a2 : e' z < e t := lt_of_le_of_ne (not_lt.1 a1) fun h'' => hN.1 (h'' ▸ hC.maps t ht)
      exact a2.trans ((hN'.2.1 t ht).1 h2)
  · -- label
    by_cases hzS : z ∈ Z f S
    · rw [he'S z hzS]
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hH z hzS
      · exact hC.label z hzS q hq
    · have hzr : (p.map f).eval z = 0 := by
        rcases mem_Z_insert.1 hz with h | ⟨-, h⟩
        · exact absurd h hzS
        · exact h
      have hN := hnew z hzS hzr
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simp [sg, hzr, hN.2.2]
      · exact hC.cell z (e' z) hzS hN.1 hN.2.1 q hq
  · -- cell
    have hxS : x ∉ Z f S := fun h => hx (Z_mono (Finset.subset_insert _ _) h)
    have hyS : y ∉ Z g S := fun h => hy (Z_mono (Finset.subset_insert _ _) h)
    have hxr : (p.map f).eval x ≠ 0 := fun h => hx (mem_Z_insert.2 (Or.inr ⟨hpf, h⟩))
    have hyr : (p.map g).eval y ≠ 0 := fun h => hy (mem_Z_insert.2 (Or.inr ⟨hpg, h⟩))
    have hposS : ∀ z ∈ Z f S, z < x ↔ e z < y := fun z hz => by
      rw [← he'S z hz]; exact hpos z (Z_mono (Finset.subset_insert _ _) hz)
    have hS := hC.cell x y hxS hyS hposS
    have hδ := sign_deriv_transfer hder hS
    intro q hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · show SignType.sign ((q.map f).eval x) = SignType.sign ((q.map g).eval y)
      by_cases hroot : ∃ ρ, InCell (Z f S) x ρ ∧ (q.map f).eval ρ = 0
      · obtain ⟨ρ, hρ, hρr⟩ := hroot
        have hN := hnew ρ hρ.1 hρr
        have hρ' : InCell (Z g S) y (e' ρ) := ⟨hN.1, fun w hw => by
          obtain ⟨z, hz, rfl⟩ := hC.surj w hw
          rw [← hN.2.1 z hz, hρ.2 z hz, hposS z hz]⟩
        have hρZ : ρ ∈ Z f (insert q S) := mem_Z_insert.2 (Or.inr ⟨hpf, hρr⟩)
        rw [sign_of_root hpf hZf hxS hρ hρr (inCell_self hxS) (fun h => hxr (h ▸ hρr)),
          sign_of_root hpg hZg hyS hρ' hN.2.2 (inCell_self hyS) (fun h => hyr (h ▸ hN.2.2))]
        by_cases hρx : ρ < x
        · rw [if_pos hρx, if_pos ((hpos ρ hρZ).1 hρx), hδ]
        · rw [if_neg hρx, if_neg (mt (hpos ρ hρZ).2 hρx), hδ]
      · have hroot' : ¬ ∃ ρ, InCell (Z g S) y ρ ∧ (q.map g).eval ρ = 0 := fun h =>
          hroot ((cell_root_transfer hC hpf hpg hdeg hlc hZf hZg hH hder hxS hyS hposS).2 h)
        push_neg at hroot hroot'
        rw [sign_of_noroot hpf hZf hxS hroot, sign_of_noroot hpg hZg hyS hroot',
          sR_transfer hC hH hlc hxS hyS hposS, hδ]
    · exact hS q hq

end Extend

end Tarski
end DefinableSelector
