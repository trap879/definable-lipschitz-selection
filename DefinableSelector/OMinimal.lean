import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# DefinableSelector.OMinimal

Layer 2 of the Lean 4 formalization of `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`:
* Works over an **arbitrary** `LinearOrderedField R` (no Archimedean completeness
  or `ConditionallyCompleteLinearOrder` assumption, so non-Archimedean real closed
  fields with infinitesimal widths are included).
* Formalizes the thresholded recursive selector `selectorR` on `DCC R m`, the nonempty
  admissible convex sets with attained coordinate extrema, and proves `totalWeightR_ge`,
  `active_aspectR_lt` and `selectorR_mem` over `R`.
* `DefinableSectionCompactness R` is the admissible-set interface: nonempty `Adm` sets attain
  coordinate extrema, and `Adm` passes to projected central sections. Projected sections
  (`projSectionDCC`) are derived from it, not assumed. `Nonvacuity.lean` gives an instance.
* `OMinimalDefinability R P` lists the closure rules for definable functions and proves
  **Theorem 2.1 (3)**: `selectorR_defFun` (uniform definability in definable families, using
  no extra parameters beyond those defining the family).
-/

open Set Finset

-- `projSectionDCC`'s `K` and `i` parameters are intentional: they identify the
-- section family, even though the projected `DCC` type itself does not mention them.
set_option linter.unusedVariables false

namespace DefinableSelector.OMinimal

/-- Admissible-set interface for the ordered-field layer.

`Adm` names the sets the selector is applied to. Every axiom below holds when
`Adm S` means "`S` is a closed, bounded, definable set" in an o-minimal expansion
of a real closed field (van den Dries, Ch. 6): definable continuous functions attain
their extrema on nonempty closed bounded definable sets, and intersecting with a
coordinate hyperplane and deleting that coordinate preserves closed, bounded and
definable. Over `ℝ` with `Adm := IsCompact` the class is inhabited
(`compactSectionCompactness` in `OMinimalLipschitz.lean`). -/
class DefinableSectionCompactness (R : Type*) [LinearOrderedField R] where
  Adm : ∀ {m : ℕ}, Set (Fin m → R) → Prop
  exists_coordMin : ∀ {m : ℕ} {S : Set (Fin m → R)}, Adm S → S.Nonempty →
    ∀ i : Fin m, ∃ x ∈ S, ∀ y ∈ S, x i ≤ y i
  exists_coordMax : ∀ {m : ℕ} {S : Set (Fin m → R)}, Adm S → S.Nonempty →
    ∀ i : Fin m, ∃ x ∈ S, ∀ y ∈ S, y i ≤ x i
  adm_projSection : ∀ {n : ℕ} {S : Set (Fin (n + 1) → R)}, Adm S →
    ∀ (i : Fin (n + 1)) (c : R), Adm (Fin.removeNth i '' (S ∩ {x | x i = c}))

section OrderedFieldSelector

variable {R : Type*} [LinearOrderedField R] [DefinableSectionCompactness R]

/-- Non-dependent coordinate insertion over an arbitrary `LinearOrderedField R`. -/
def insertCoordR {n : ℕ} (i : Fin (n + 1)) (c : R) (u : Fin n → R) : Fin (n + 1) → R :=
  Fin.insertNth (α := fun _ => R) i c u

/-- Nonempty admissible convex subsets of `R^m` with their attained coordinate extrema.
The `adm` field (closed, bounded and definable in the intended o-minimal reading) is what
lets central sections inherit attained extrema. -/
structure DCC (R : Type*) [LinearOrderedField R] [DefinableSectionCompactness R] (m : ℕ) where
  carrier : Set (Fin m → R)
  adm : DefinableSectionCompactness.Adm carrier
  nonempty : carrier.Nonempty
  convex : Convex R carrier
  coordMin : Fin m → R
  coordMax : Fin m → R
  coordMin_attained : ∀ i, ∃ x ∈ carrier, x i = coordMin i
  coordMax_attained : ∀ i, ∃ x ∈ carrier, x i = coordMax i
  coordMin_le : ∀ i {x}, x ∈ carrier → coordMin i ≤ x i
  le_coordMax : ∀ i {x}, x ∈ carrier → x i ≤ coordMax i

variable {m : ℕ}

def coordWidthR (K : DCC R m) (i : Fin m) : R :=
  K.coordMax i - K.coordMin i

def coordMidR (K : DCC R m) (i : Fin m) : R :=
  (K.coordMin i + K.coordMax i) / 2

def infDiamR (K : DCC R m) : R :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (coordWidthR K)
  else
    0

def threshWeightR (θ : ℚ) (K : DCC R m) (i : Fin m) : R :=
  max 0 (coordWidthR K i - (θ : R) * infDiamR K)

def totalWeightR (θ : ℚ) (K : DCC R m) : R :=
  ∑ i : Fin m, threshWeightR θ K i

def centralSectionR (K : DCC R m) (i : Fin m) : Set (Fin m → R) :=
  K.carrier ∩ {x : Fin m → R | x i = coordMidR K i}

def projSectionR {n : ℕ} (K : DCC R (n + 1)) (i : Fin (n + 1)) : Set (Fin n → R) :=
  Fin.removeNth i '' centralSectionR K i

lemma coordMinR_le_coordMaxR (K : DCC R m) (i : Fin m) :
    K.coordMin i ≤ K.coordMax i := by
  obtain ⟨x, hx⟩ := K.nonempty
  exact le_trans (K.coordMin_le i hx) (K.le_coordMax i hx)

lemma coordWidthR_nonneg (K : DCC R m) (i : Fin m) :
    0 ≤ coordWidthR K i := by
  unfold coordWidthR
  linarith [coordMinR_le_coordMaxR K i]

lemma infDiamR_nonneg (K : DCC R m) : 0 ≤ infDiamR K := by
  unfold infDiamR
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (coordWidthR_nonneg K i) (Finset.le_sup' (coordWidthR K) hi)
  · exact le_rfl

lemma coordWidthR_le_infDiamR (K : DCC R m) (i : Fin m) :
    coordWidthR K i ≤ infDiamR K := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [infDiamR, hne, dite_true]
  exact Finset.le_sup' (coordWidthR K) (Finset.mem_univ i)

lemma eq_coordMidR_of_infDiamR_eq_zero (K : DCC R m) (hD : infDiamR K = 0)
    {x : Fin m → R} (hx : x ∈ K.carrier) :
    x = coordMidR K := by
  funext i
  have hw0 : coordWidthR K i ≤ 0 := hD ▸ coordWidthR_le_infDiamR K i
  have hxa := K.coordMin_le i hx
  have hxb := K.le_coordMax i hx
  unfold coordWidthR at hw0
  unfold coordMidR
  linarith

lemma threshWeightR_nonneg (θ : ℚ) (K : DCC R m) (i : Fin m) :
    0 ≤ threshWeightR θ K i :=
  le_max_left _ _

/-- Equation (3.5) over an arbitrary `LinearOrderedField R`: `Z(K) ≥ (1 - θ) D(K)`. -/
lemma totalWeightR_ge {n : ℕ} (θ : ℚ) (K : DCC R (n + 1)) :
    (1 - (θ : R)) * infDiamR K ≤ totalWeightR θ K := by
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hne (coordWidthR K)
  have hD : infDiamR K = coordWidthR K i := by
    simp [infDiamR, hne, hmax]
  calc
    (1 - (θ : R)) * infDiamR K = coordWidthR K i - (θ : R) * infDiamR K := by rw [hD]; ring
    _ ≤ threshWeightR θ K i := le_max_right _ _
    _ ≤ totalWeightR θ K :=
      Finset.single_le_sum (fun j _ => threshWeightR_nonneg θ K j) hi

/-- Equation (3.6) over an arbitrary `LinearOrderedField R`: `Z(K) = 0 → D(K) = 0`. -/
lemma infDiamR_eq_zero_of_totalWeightR_eq_zero {n : ℕ} {θ : ℚ} (hθ1 : (θ : R) < 1)
    (K : DCC R (n + 1)) (hZ : totalWeightR θ K = 0) :
    infDiamR K = 0 := by
  have hge := totalWeightR_ge θ K
  rw [hZ] at hge
  have h1 : (0 : R) < 1 - (θ : R) := sub_pos.mpr hθ1
  have hD0 : infDiamR K ≤ 0 := nonpos_of_mul_nonpos_right hge h1
  exact le_antisymm hD0 (infDiamR_nonneg K)

/-- Equation (3.7) over an arbitrary `LinearOrderedField R` (including infinitesimal widths):
active coordinates satisfy `D(K) / w_i(K) < 1 / θ`. -/
lemma active_aspectR_lt {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (K : DCC R m) (i : Fin m)
    (hv : 0 < threshWeightR θ K i) :
    infDiamR K / coordWidthR K i < 1 / (θ : R) := by
  have hsub : 0 < coordWidthR K i - (θ : R) * infDiamR K := by
    unfold threshWeightR at hv
    exact (lt_max_iff.mp hv).resolve_left (lt_irrefl 0)
  have hlt : (θ : R) * infDiamR K < coordWidthR K i := by linarith
  have hw : 0 < coordWidthR K i := by
    have h0 : 0 ≤ (θ : R) * infDiamR K := mul_nonneg (le_of_lt hθ0) (infDiamR_nonneg K)
    linarith
  rw [div_lt_div_iff₀ hw hθ0]
  linarith

lemma centralSectionR_nonempty (K : DCC R m) (i : Fin m) :
    (centralSectionR K i).Nonempty := by
  obtain ⟨xa, hxa, ha⟩ := K.coordMin_attained i
  obtain ⟨xb, hxb, hb⟩ := K.coordMax_attained i
  refine ⟨(1 / 2 : R) • xa + (1 / 2 : R) • xb, ?_, ?_⟩
  · exact K.convex hxa hxb (by norm_num) (by norm_num) (by norm_num)
  · simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, hb, coordMidR]
    ring

lemma centralSectionR_convex (K : DCC R m) (i : Fin m) :
    Convex R (centralSectionR K i) := by
  refine K.convex.inter ?_
  intro x hx y hy a b _ _ hab
  simp only [mem_setOf_eq] at hx hy ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
  calc
    a * coordMidR K i + b * coordMidR K i = (a + b) * coordMidR K i := by ring
    _ = coordMidR K i := by rw [hab, one_mul]

/-- Projected central sections of a `DCC` set, as a `DCC` (`P_i K_i` in Eq. 3.9). -/
noncomputable def DefinableSectionCompactness.projSectionDCC {n : ℕ} (K : DCC R (n + 1))
    (i : Fin (n + 1)) : DCC R n :=
  have hadm : DefinableSectionCompactness.Adm (projSectionR K i) :=
    DefinableSectionCompactness.adm_projSection K.adm i (coordMidR K i)
  have hne : (projSectionR K i).Nonempty := (centralSectionR_nonempty K i).image _
  { carrier := projSectionR K i
    adm := hadm
    nonempty := hne
    convex := by
      let f : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
        { toFun := Fin.removeNth i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact (centralSectionR_convex K i).linear_image f
    coordMin := fun j =>
      (Classical.choose (DefinableSectionCompactness.exists_coordMin hadm hne j)) j
    coordMax := fun j =>
      (Classical.choose (DefinableSectionCompactness.exists_coordMax hadm hne j)) j
    coordMin_attained := fun j =>
      ⟨_, (Classical.choose_spec (DefinableSectionCompactness.exists_coordMin hadm hne j)).1, rfl⟩
    coordMax_attained := fun j =>
      ⟨_, (Classical.choose_spec (DefinableSectionCompactness.exists_coordMax hadm hne j)).1, rfl⟩
    coordMin_le := fun j _ hy =>
      (Classical.choose_spec (DefinableSectionCompactness.exists_coordMin hadm hne j)).2 _ hy
    le_coordMax := fun j _ hy =>
      (Classical.choose_spec (DefinableSectionCompactness.exists_coordMax hadm hne j)).2 _ hy }

theorem DefinableSectionCompactness.projSectionDCC_carrier {n : ℕ} (K : DCC R (n + 1))
    (i : Fin (n + 1)) :
    (DefinableSectionCompactness.projSectionDCC K i).carrier = projSectionR K i := rfl

/-- Recursive thresholded selector `s_m^(θ)` over any `LinearOrderedField R`
satisfying `DefinableSectionCompactness R`. -/
noncomputable def selectorR (θ : ℚ) :
    ∀ {m : ℕ}, DCC R m → (Fin m → R)
  | 0, _ => Fin.elim0
  | 1, K => fun _ => coordMidR K 0
  | m + 2, K =>
    if _hZ : totalWeightR θ K = 0 then
      coordMidR K
    else
      ∑ i : Fin (m + 2),
        (threshWeightR θ K i / totalWeightR θ K) •
          insertCoordR i (coordMidR K i)
            (selectorR θ (DefinableSectionCompactness.projSectionDCC K i))

/-- Theorem 2.1 (1) over an arbitrary (possibly non-Archimedean) `LinearOrderedField R`. -/
theorem selectorR_mem {θ : ℚ} (hθ1 : (θ : R) < 1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ K : DCC R m, selectorR θ K ∈ K.carrier
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, K => by
    obtain ⟨x, hx, hx0⟩ := centralSectionR_nonempty K 0
    have heq : selectorR θ K = x := by
      funext i
      fin_cases i
      exact hx0.symm
    rwa [heq]
  | m + 2, _, K => by
    simp only [selectorR]
    split_ifs with hZ
    · have hD : infDiamR K = 0 := infDiamR_eq_zero_of_totalWeightR_eq_zero hθ1 K hZ
      obtain ⟨x, hx⟩ := K.nonempty
      rwa [← eq_coordMidR_of_infDiamR_eq_zero K hD hx]
    · have hZpos : 0 < totalWeightR θ K :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeightR_nonneg θ K i) (Ne.symm hZ)
      refine K.convex.sum_mem
        (fun i _ => div_nonneg (threshWeightR_nonneg θ K i) (le_of_lt hZpos)) ?_ ?_
      · rw [← Finset.sum_div]
        exact div_self hZ
      · intro i _
        have hmem :=
          selectorR_mem hθ1 (m := m + 1) (by omega)
            (DefinableSectionCompactness.projSectionDCC K i)
        rw [DefinableSectionCompactness.projSectionDCC_carrier] at hmem
        rcases hmem with ⟨x, hxsec, hxrem⟩
        have hins :
            insertCoordR i (coordMidR K i)
              (selectorR θ (DefinableSectionCompactness.projSectionDCC K i)) = x := by
          dsimp only [insertCoordR]
          rw [← hxrem, ← hxsec.2]
          exact Fin.insertNth_self_removeNth (α := fun _ => R) i x
        rw [hins]
        exact hxsec.1

end OrderedFieldSelector

section UniformDefinability

variable {R : Type*} [LinearOrderedField R] [DefinableSectionCompactness R]

/-- First-order definability interface for families parameterized by a definable
set `P`, capturing the closure properties of any o-minimal expansion of a real
closed ordered field without introducing extra parameters. -/
class OMinimalDefinability (R : Type*) [LinearOrderedField R]
    [DefinableSectionCompactness R] (P : Type*) where
  DefScalar : (P → R) → Prop
  DefFamily : ∀ {m : ℕ}, (P → DCC R m) → Prop
  defScalar_rat : ∀ q : ℚ, DefScalar (fun _ => (q : R))
  defScalar_add : ∀ {f g}, DefScalar f → DefScalar g → DefScalar (fun p => f p + g p)
  defScalar_sub : ∀ {f g}, DefScalar f → DefScalar g → DefScalar (fun p => f p - g p)
  defScalar_mul : ∀ {f g}, DefScalar f → DefScalar g → DefScalar (fun p => f p * g p)
  defScalar_div : ∀ {f g}, DefScalar f → DefScalar g → DefScalar (fun p => f p / g p)
  defScalar_max : ∀ {f g}, DefScalar f → DefScalar g → DefScalar (fun p => max (f p) (g p))
  defScalar_ite_eq_zero :
    ∀ {h f g}, DefScalar h → DefScalar f → DefScalar g →
      DefScalar (fun p => if h p = 0 then f p else g p)
  defScalar_coordMin :
    ∀ {m : ℕ} {F : P → DCC R m}, DefFamily F → ∀ i : Fin m, DefScalar (fun p => (F p).coordMin i)
  defScalar_coordMax :
    ∀ {m : ℕ} {F : P → DCC R m}, DefFamily F → ∀ i : Fin m, DefScalar (fun p => (F p).coordMax i)
  defFamily_projSection :
    ∀ {n : ℕ} {F : P → DCC R (n + 1)}, DefFamily F →
      ∀ i : Fin (n + 1), DefFamily (fun p => DefinableSectionCompactness.projSectionDCC (F p) i)

variable {P : Type*} [OMinimalDefinability R P]

/-- A vector-valued map `P → (Fin m → R)` is definable iff each coordinate is definable. -/
def DefFun {m : ℕ} (f : P → (Fin m → R)) : Prop :=
  ∀ i : Fin m, OMinimalDefinability.DefScalar (fun p => f p i)

lemma defScalar_sum {ι : Type*} (s : Finset ι) (f : ι → P → R)
    (hf : ∀ i ∈ s, OMinimalDefinability.DefScalar (f i)) :
    OMinimalDefinability.DefScalar (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using OMinimalDefinability.defScalar_rat (R := R) (P := P) 0
  | @insert a s ha ih =>
    have ha' : OMinimalDefinability.DefScalar (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : OMinimalDefinability.DefScalar (fun p => ∑ i ∈ s, f i p) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun p => ∑ i ∈ insert a s, f i p) = (fun p => f a p + ∑ i ∈ s, f i p) := by
      funext p
      exact Finset.sum_insert ha
    rw [hfun]
    exact OMinimalDefinability.defScalar_add ha' hs'

lemma defScalar_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → P → R)
    (hf : ∀ i ∈ s, OMinimalDefinability.DefScalar (f i)) :
    OMinimalDefinability.DefScalar (fun p => s.sup' hs (fun i => f i p)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs' ih =>
    have ha' : OMinimalDefinability.DefScalar (f a) := hf a (Finset.mem_cons_self a s)
    have htail : OMinimalDefinability.DefScalar (fun p => s.sup' hs' (fun i => f i p)) :=
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hfun :
        (fun p => (s.cons a ha).sup' (Finset.cons_nonempty ha) (fun i => f i p)) =
        (fun p => max (f a p) (s.sup' hs' (fun i => f i p))) := by
      funext p
      exact Finset.sup'_cons (H := hs') (f := fun i => f i p)
    rw [hfun]
    exact OMinimalDefinability.defScalar_max ha' htail

lemma defScalar_coordMid {m : ℕ} {F : P → DCC R m}
    (hF : OMinimalDefinability.DefFamily F) (i : Fin m) :
    OMinimalDefinability.DefScalar (fun p => coordMidR (F p) i) := by
  unfold coordMidR
  exact OMinimalDefinability.defScalar_div
    (OMinimalDefinability.defScalar_add
      (OMinimalDefinability.defScalar_coordMin hF i)
      (OMinimalDefinability.defScalar_coordMax hF i))
    (by simpa using OMinimalDefinability.defScalar_rat (R := R) (P := P) (2 : ℚ))

lemma defScalar_coordWidth {m : ℕ} {F : P → DCC R m}
    (hF : OMinimalDefinability.DefFamily F) (i : Fin m) :
    OMinimalDefinability.DefScalar (fun p => coordWidthR (F p) i) := by
  unfold coordWidthR
  exact OMinimalDefinability.defScalar_sub
    (OMinimalDefinability.defScalar_coordMax hF i)
    (OMinimalDefinability.defScalar_coordMin hF i)

lemma defScalar_infDiam {m : ℕ} {F : P → DCC R m}
    (hF : OMinimalDefinability.DefFamily F) :
    OMinimalDefinability.DefScalar (fun p => infDiamR (F p)) := by
  unfold infDiamR
  split_ifs with h
  · exact defScalar_sup' Finset.univ h (fun i p => coordWidthR (F p) i)
      (fun i _ => defScalar_coordWidth hF i)
  · simpa using OMinimalDefinability.defScalar_rat (R := R) (P := P) 0

lemma defScalar_threshWeight (θ : ℚ) {m : ℕ} {F : P → DCC R m}
    (hF : OMinimalDefinability.DefFamily F) (i : Fin m) :
    OMinimalDefinability.DefScalar (fun p => threshWeightR θ (F p) i) := by
  unfold threshWeightR
  exact OMinimalDefinability.defScalar_max
    (by simpa using OMinimalDefinability.defScalar_rat (R := R) (P := P) 0)
    (OMinimalDefinability.defScalar_sub
      (defScalar_coordWidth hF i)
      (OMinimalDefinability.defScalar_mul
        (OMinimalDefinability.defScalar_rat θ)
        (defScalar_infDiam hF)))

lemma defScalar_totalWeight (θ : ℚ) {m : ℕ} {F : P → DCC R m}
    (hF : OMinimalDefinability.DefFamily F) :
    OMinimalDefinability.DefScalar (fun p => totalWeightR θ (F p)) := by
  unfold totalWeightR
  exact defScalar_sum Finset.univ (fun i p => threshWeightR θ (F p) i)
    (fun i _ => defScalar_threshWeight θ hF i)

lemma defFun_insertCoordR {n : ℕ} (i : Fin (n + 1)) {c : P → R} {u : P → (Fin n → R)}
    (hc : OMinimalDefinability.DefScalar c) (hu : DefFun u) :
    DefFun (fun p => insertCoordR i (c p) (u p)) := by
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa [insertCoordR, Fin.insertNth_apply_same] using hc
  · intro j
    simpa [insertCoordR, Fin.insertNth_apply_succAbove] using hu j

/-- Theorem 2.1 (3): Uniform definability of the recursive selector `p ↦ s_m^(θ)(F p)`
for every definable family `F` of nonempty definably compact convex sets, using no
additional parameters beyond those defining `F`. -/
theorem selectorR_defFun (θ : ℚ) :
    ∀ {m : ℕ} {F : P → DCC R m},
      OMinimalDefinability.DefFamily F → DefFun (fun p => selectorR θ (F p))
  | 0, _, _ => fun i => Fin.elim0 i
  | 1, _, hF => fun _ => defScalar_coordMid hF 0
  | m + 2, F, hF => by
    intro k
    have hcoord_sum :
        OMinimalDefinability.DefScalar
          (fun p =>
            (∑ i : Fin (m + 2),
              (threshWeightR θ (F p) i / totalWeightR θ (F p)) •
                insertCoordR i (coordMidR (F p) i)
                  (selectorR θ (DefinableSectionCompactness.projSectionDCC (F p) i))) k) := by
      have hfun :
          (fun p =>
            (∑ i : Fin (m + 2),
              (threshWeightR θ (F p) i / totalWeightR θ (F p)) •
                insertCoordR i (coordMidR (F p) i)
                  (selectorR θ (DefinableSectionCompactness.projSectionDCC (F p) i))) k) =
          (fun p =>
            ∑ i : Fin (m + 2),
              (threshWeightR θ (F p) i / totalWeightR θ (F p)) *
                insertCoordR i (coordMidR (F p) i)
                  (selectorR θ (DefinableSectionCompactness.projSectionDCC (F p) i)) k) := by
        funext p
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfun]
      refine defScalar_sum Finset.univ _ fun i _ => ?_
      have hprojF := OMinimalDefinability.defFamily_projSection hF i
      have ih := selectorR_defFun θ hprojF
      have hins := defFun_insertCoordR i (defScalar_coordMid hF i) ih
      exact OMinimalDefinability.defScalar_mul
        (OMinimalDefinability.defScalar_div
          (defScalar_threshWeight θ hF i)
          (defScalar_totalWeight θ hF))
        (hins k)
    have hite :
        (fun p => selectorR θ (F p) k) =
        (fun p =>
          if totalWeightR θ (F p) = 0 then
            coordMidR (F p) k
          else
            (∑ i : Fin (m + 2),
              (threshWeightR θ (F p) i / totalWeightR θ (F p)) •
                insertCoordR i (coordMidR (F p) i)
                  (selectorR θ (DefinableSectionCompactness.projSectionDCC (F p) i))) k) := by
      funext p
      simp only [selectorR]
      split_ifs <;> rfl
    rw [hite]
    exact OMinimalDefinability.defScalar_ite_eq_zero
      (defScalar_totalWeight θ hF)
      (defScalar_coordMid hF k)
      hcoord_sum

end UniformDefinability

end DefinableSelector.OMinimal
