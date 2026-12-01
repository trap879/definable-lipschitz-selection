import DefinableSelector.OMinimal
import Mathlib.Tactic

/-!
# DefinableSelector.OMinimalLipschitz

Completes Layer 2 of `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md` over an
**arbitrary** (possibly non-Archimedean) `LinearOrderedField R`:
* Defines the `R`-valued `ℓ^∞` distance `infDistR` and the existential Hausdorff
  relation `HausdorffLeR S T δ` (requiring no `sInf`/`sSup` or Archimedean completeness).
* Proves Lemmas 4.1, 4.2, 4.3, 5.1, and 5.2 over `R`.
* Proves `selectorR_lipschitz` (Theorem 2.1 (2) over any real closed ordered field `R`)
  and packages parts (1), (2), and (3) together in `theorem_2_1_ominimal`.
-/

open Set Finset

namespace DefinableSelector.OMinimal

variable {R : Type*} [LinearOrderedField R] [DefinableSectionCompactness R]

section InfNormR

/-- `R`-valued `ℓ^∞` distance on `Fin m → R`. -/
def infDistR {m : ℕ} (x y : Fin m → R) : R :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.sup' h (fun i => |x i - y i|)
  else
    0

/-- `R`-valued `ℓ^∞` norm on `Fin m → R`. -/
def infNormR {m : ℕ} (v : Fin m → R) : R :=
  infDistR v 0

lemma infDistR_nonneg {m : ℕ} (x y : Fin m → R) : 0 ≤ infDistR x y := by
  unfold infDistR
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |x j - y j|) hi)
  · exact le_rfl

lemma infNormR_nonneg {m : ℕ} (v : Fin m → R) : 0 ≤ infNormR v :=
  infDistR_nonneg v 0

lemma infDistR_eq_infNormR_sub {m : ℕ} (x y : Fin m → R) :
    infDistR x y = infNormR (x - y) := by
  unfold infNormR infDistR
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun i _ => ?_
    simp
  · rfl

lemma infDistR_comm {m : ℕ} (x y : Fin m → R) : infDistR x y = infDistR y x := by
  unfold infDistR
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun i _ => abs_sub_comm (x i) (y i)
  · rfl

lemma abs_sub_le_infDistR {m : ℕ} (x y : Fin m → R) (i : Fin m) :
    |x i - y i| ≤ infDistR x y := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  simp only [infDistR, hne, dite_true]
  exact Finset.le_sup' (fun j => |x j - y j|) (Finset.mem_univ i)

lemma infDistR_le_iff {m : ℕ} {x y : Fin m → R} {r : R} (hr : 0 ≤ r) :
    infDistR x y ≤ r ↔ ∀ i : Fin m, |x i - y i| ≤ r := by
  unfold infDistR
  split_ifs with h
  · simp [Finset.sup'_le_iff]
  · constructor
    · intro _ i
      exact absurd ⟨i, Finset.mem_univ i⟩ h
    · intro _; exact hr

lemma infNormR_le_iff {m : ℕ} {v : Fin m → R} {r : R} (hr : 0 ≤ r) :
    infNormR v ≤ r ↔ ∀ i : Fin m, |v i| ≤ r := by
  simpa [infNormR] using infDistR_le_iff (x := v) (y := 0) hr

lemma infDistR_triangle {m : ℕ} (x y z : Fin m → R) :
    infDistR x z ≤ infDistR x y + infDistR y z := by
  rw [infDistR_le_iff (add_nonneg (infDistR_nonneg x y) (infDistR_nonneg y z))]
  intro i
  calc
    |x i - z i| ≤ |x i - y i| + |y i - z i| := abs_sub_le (x i) (y i) (z i)
    _ ≤ infDistR x y + infDistR y z :=
      add_le_add (abs_sub_le_infDistR x y i) (abs_sub_le_infDistR y z i)

lemma infNormR_add_le {m : ℕ} (u v : Fin m → R) :
    infNormR (u + v) ≤ infNormR u + infNormR v := by
  rw [infNormR_le_iff (add_nonneg (infNormR_nonneg u) (infNormR_nonneg v))]
  intro i
  have hu : |u i| ≤ infNormR u := by simpa [infNormR] using abs_sub_le_infDistR u 0 i
  have hv : |v i| ≤ infNormR v := by simpa [infNormR] using abs_sub_le_infDistR v 0 i
  calc
    |(u + v) i| = |u i + v i| := rfl
    _ ≤ |u i| + |v i| := abs_add_le _ _
    _ ≤ infNormR u + infNormR v := add_le_add hu hv

lemma infNormR_zero {m : ℕ} : infNormR (0 : Fin m → R) = 0 := by
  apply le_antisymm _ (infNormR_nonneg 0)
  rw [infNormR_le_iff le_rfl]
  intro i; simp

lemma infNormR_smul_le {m : ℕ} {c : R} (hc : 0 ≤ c) (v : Fin m → R) :
    infNormR (c • v) ≤ c * infNormR v := by
  rw [infNormR_le_iff (mul_nonneg hc (infNormR_nonneg v))]
  intro i
  have hv : |v i| ≤ infNormR v := by simpa [infNormR] using abs_sub_le_infDistR v 0 i
  calc
    |(c • v) i| = |c * v i| := rfl
    _ = c * |v i| := by rw [abs_mul, abs_of_nonneg hc]
    _ ≤ c * infNormR v := mul_le_mul_of_nonneg_left hv hc

lemma infNormR_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → R)) :
    infNormR (∑ i ∈ s, f i) ≤ ∑ i ∈ s, infNormR (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [infNormR_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (infNormR_add_le _ _) (add_le_add_left ih _)

lemma infDistR_le_infDiamR {m : ℕ} (K : DCC R m) {x y : Fin m → R}
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    infDistR x y ≤ infDiamR K := by
  rw [infDistR_le_iff (infDiamR_nonneg K)]
  intro i
  rw [abs_le]
  have hxa := K.coordMin_le i hx
  have hxb := K.le_coordMax i hx
  have hya := K.coordMin_le i hy
  have hyb := K.le_coordMax i hy
  have hw := coordWidthR_le_infDiamR K i
  unfold coordWidthR at hw
  constructor <;> linarith

lemma infDistR_removeNth_le {n : ℕ} (i : Fin (n + 1)) (x y : Fin (n + 1) → R) :
    infDistR (Fin.removeNth i x) (Fin.removeNth i y) ≤ infDistR x y := by
  rw [infDistR_le_iff (infDistR_nonneg x y)]
  intro j
  exact abs_sub_le_infDistR x y (i.succAbove j)

lemma infDistR_insertCoordR_le {n : ℕ} (i : Fin (n + 1)) (c c' : R) (u v : Fin n → R) :
    infDistR (insertCoordR i c u) (insertCoordR i c' v) ≤ max |c - c'| (infDistR u v) := by
  have h0 : 0 ≤ max |c - c'| (infDistR u v) := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [infDistR_le_iff h0]
  intro k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp [insertCoordR, Fin.insertNth_apply_same]
  · intro j
    simp only [insertCoordR, Fin.insertNth_apply_succAbove]
    exact le_trans (abs_sub_le_infDistR u v j) (le_max_right _ _)

end InfNormR

section HausdorffR

/-- `R`-valued Hausdorff bound `d_H(S, T) ≤ δ` over any `LinearOrderedField R`. -/
def HausdorffLeR {m : ℕ} (S T : Set (Fin m → R)) (δ : R) : Prop :=
  (∀ x ∈ S, ∃ y ∈ T, infDistR x y ≤ δ) ∧ (∀ y ∈ T, ∃ x ∈ S, infDistR y x ≤ δ)

lemma HausdorffLeR.symm {m : ℕ} {S T : Set (Fin m → R)} {δ : R}
    (h : HausdorffLeR S T δ) : HausdorffLeR T S δ :=
  ⟨h.2, h.1⟩

/-- Lemma 5.2 over any `LinearOrderedField R`. -/
lemma cross_pair_infDistR_le {m : ℕ} {K L : DCC R m} {δ : R}
    (hH : HausdorffLeR K.carrier L.carrier δ)
    {u v : Fin m → R} (hu : u ∈ K.carrier) (hv : v ∈ L.carrier) :
    infDistR u v ≤ min (infDiamR K) (infDiamR L) + δ := by
  have hK : infDistR u v ≤ infDiamR K + δ := by
    obtain ⟨v', hv'K, hv'd⟩ := hH.2 v hv
    calc
      infDistR u v ≤ infDistR u v' + infDistR v' v := infDistR_triangle u v' v
      _ = infDistR u v' + infDistR v v' := by rw [infDistR_comm v' v]
      _ ≤ infDiamR K + δ := add_le_add (infDistR_le_infDiamR K hu hv'K) hv'd
  have hL : infDistR u v ≤ infDiamR L + δ := by
    obtain ⟨u', hu'L, hu'd⟩ := hH.1 u hu
    calc
      infDistR u v ≤ infDistR u u' + infDistR u' v := infDistR_triangle u u' v
      _ ≤ δ + infDiamR L := add_le_add hu'd (infDistR_le_infDiamR L hu'L hv)
      _ = infDiamR L + δ := add_comm _ _
  rcases le_total (infDiamR K) (infDiamR L) with h | h
  · rw [min_eq_left h]; exact hK
  · rw [min_eq_right h]; exact hL

lemma coordMinR_sub_le {m : ℕ} {K L : DCC R m} {δ : R}
    (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m) :
    |K.coordMin i - L.coordMin i| ≤ δ := by
  have h1 : L.coordMin i - K.coordMin i ≤ δ := by
    obtain ⟨x, hxK, hx⟩ := K.coordMin_attained i
    obtain ⟨y, hyL, hyd⟩ := hH.1 x hxK
    have hyi := L.coordMin_le i hyL
    have hxy := (abs_le.mp (le_trans (abs_sub_le_infDistR x y i) hyd)).1
    linarith
  have h2 : K.coordMin i - L.coordMin i ≤ δ := by
    obtain ⟨y, hyL, hy⟩ := L.coordMin_attained i
    obtain ⟨x, hxK, hxd⟩ := hH.2 y hyL
    have hxi := K.coordMin_le i hxK
    have hyx := (abs_le.mp (le_trans (abs_sub_le_infDistR y x i) hxd)).1
    linarith
  exact abs_le.mpr ⟨by linarith, h2⟩

lemma coordMaxR_sub_le {m : ℕ} {K L : DCC R m} {δ : R}
    (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m) :
    |K.coordMax i - L.coordMax i| ≤ δ := by
  have h1 : K.coordMax i - L.coordMax i ≤ δ := by
    obtain ⟨x, hxK, hx⟩ := K.coordMax_attained i
    obtain ⟨y, hyL, hyd⟩ := hH.1 x hxK
    have hyi := L.le_coordMax i hyL
    have hxy := (abs_le.mp (le_trans (abs_sub_le_infDistR x y i) hyd)).2
    linarith
  have h2 : L.coordMax i - K.coordMax i ≤ δ := by
    obtain ⟨y, hyL, hy⟩ := L.coordMax_attained i
    obtain ⟨x, hxK, hxd⟩ := hH.2 y hyL
    have hxi := K.le_coordMax i hxK
    have hyx := (abs_le.mp (le_trans (abs_sub_le_infDistR y x i) hxd)).2
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma coordMidR_sub_le {m : ℕ} {K L : DCC R m} {δ : R}
    (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m) :
    |coordMidR K i - coordMidR L i| ≤ δ := by
  have hmin := abs_le.mp (coordMinR_sub_le hH i)
  have hmax := abs_le.mp (coordMaxR_sub_le hH i)
  unfold coordMidR; rw [abs_le]; constructor <;> linarith

lemma coordWidthR_sub_le {m : ℕ} {K L : DCC R m} {δ : R}
    (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m) :
    |coordWidthR K i - coordWidthR L i| ≤ 2 * δ := by
  have hmin := abs_le.mp (coordMinR_sub_le hH i)
  have hmax := abs_le.mp (coordMaxR_sub_le hH i)
  unfold coordWidthR; rw [abs_le]; constructor <;> linarith

lemma infDiamR_sub_le {m : ℕ} {K L : DCC R m} {δ : R} (hδ : 0 ≤ δ)
    (hH : HausdorffLeR K.carrier L.carrier δ) :
    |infDiamR K - infDiamR L| ≤ 2 * δ := by
  unfold infDiamR
  split_ifs with h
  · rw [abs_le]
    constructor
    · obtain ⟨j, hj, hmaxL⟩ := Finset.exists_mem_eq_sup' h (coordWidthR L)
      have hjK := Finset.le_sup' (coordWidthR K) hj
      have hdiff := (abs_le.mp (coordWidthR_sub_le hH j)).1
      linarith
    · obtain ⟨j, hj, hmaxK⟩ := Finset.exists_mem_eq_sup' h (coordWidthR K)
      have hjL := Finset.le_sup' (coordWidthR L) hj
      have hdiff := (abs_le.mp (coordWidthR_sub_le hH j)).2
      linarith
  · simp [hδ]

lemma threshWeightR_sub_le {m : ℕ} {θ : ℚ} (hθ0 : (0 : R) ≤ (θ : R))
    {K L : DCC R m} {δ : R} (hδ : 0 ≤ δ) (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m) :
    |threshWeightR θ K i - threshWeightR θ L i| ≤ 2 * (1 + (θ : R)) * δ := by
  unfold threshWeightR
  have hlip :
      |max 0 (coordWidthR K i - (θ : R) * infDiamR K) -
        max 0 (coordWidthR L i - (θ : R) * infDiamR L)| ≤
        |(coordWidthR K i - (θ : R) * infDiamR K) -
          (coordWidthR L i - (θ : R) * infDiamR L)| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
  have hsplit :
      (coordWidthR K i - (θ : R) * infDiamR K) - (coordWidthR L i - (θ : R) * infDiamR L) =
        (coordWidthR K i - coordWidthR L i) - (θ : R) * (infDiamR K - infDiamR L) := by ring
  calc
    |max 0 (coordWidthR K i - (θ : R) * infDiamR K) -
      max 0 (coordWidthR L i - (θ : R) * infDiamR L)|
        ≤ |(coordWidthR K i - coordWidthR L i) - (θ : R) * (infDiamR K - infDiamR L)| := by
          rw [← hsplit]; exact hlip
    _ ≤ |coordWidthR K i - coordWidthR L i| + |(θ : R) * (infDiamR K - infDiamR L)| :=
          abs_sub _ _
    _ = |coordWidthR K i - coordWidthR L i| + (θ : R) * |infDiamR K - infDiamR L| := by
          rw [abs_mul, abs_of_nonneg hθ0]
    _ ≤ 2 * δ + (θ : R) * (2 * δ) :=
          add_le_add (coordWidthR_sub_le hH i)
            (mul_le_mul_of_nonneg_left (infDiamR_sub_le hδ hH) hθ0)
    _ = 2 * (1 + (θ : R)) * δ := by ring

/-- Directed central-section estimate over any `LinearOrderedField R`. -/
lemma centralSectionR_directed {m : ℕ} {K L : DCC R m} {δ : R} (hδ : 0 ≤ δ)
    (hH : HausdorffLeR K.carrier L.carrier δ) (i : Fin m)
    (hwL : 0 < coordWidthR L i) {x : Fin m → R} (hx : x ∈ centralSectionR K i) :
    ∃ y' ∈ centralSectionR L i,
      infDistR x y' ≤ δ * (1 + 4 * infDiamR L / coordWidthR L i) := by
  obtain ⟨y, hyL, hyd⟩ := hH.1 x hx.1
  have hy_mid : |y i - coordMidR L i| ≤ 2 * δ := by
    have hxi : x i = coordMidR K i := hx.2
    have h1 : |y i - x i| ≤ δ := by
      rw [abs_sub_comm]; exact le_trans (abs_sub_le_infDistR x y i) hyd
    have h2 : |coordMidR K i - coordMidR L i| ≤ δ := coordMidR_sub_le hH i
    calc
      |y i - coordMidR L i| = |(y i - x i) + (coordMidR K i - coordMidR L i)| := by
        rw [hxi]; ring_nf
      _ ≤ |y i - x i| + |coordMidR K i - coordMidR L i| := abs_add_le _ _
      _ ≤ δ + δ := add_le_add h1 h2
      _ = 2 * δ := by ring
  rcases lt_trichotomy (y i) (coordMidR L i) with hlt | heq | hgt
  · obtain ⟨z, hzL, hz⟩ := L.coordMax_attained i
    have hdenom_ge : coordWidthR L i / 2 < z i - y i := by
      rw [hz]; unfold coordWidthR coordMidR at *; linarith
    have hdenom_pos : 0 < z i - y i := lt_trans (half_pos hwL) hdenom_ge
    set lam : R := (coordMidR L i - y i) / (z i - y i)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one hdenom_pos]
      have : coordMidR L i ≤ z i := by
        rw [hz]; unfold coordMidR; linarith [coordMinR_le_coordMaxR L i]
      linarith
    have hlam_bound : lam ≤ 4 * δ / coordWidthR L i := by
      have hnum : coordMidR L i - y i ≤ 2 * δ := by have := (abs_le.mp hy_mid).1; linarith
      calc
        lam = (coordMidR L i - y i) / (z i - y i) := rfl
        _ ≤ (2 * δ) / (coordWidthR L i / 2) :=
          div_le_div₀ (by linarith) hnum (half_pos hwL) (le_of_lt hdenom_ge)
        _ = 4 * δ / coordWidthR L i := by ring
    set y' : Fin m → R := (1 - lam) • y + lam • z
    refine ⟨y', ⟨L.convex hyL hzL (by linarith) hlam0 (by ring), ?_⟩, ?_⟩
    · simp only [y', mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [ne_of_gt hdenom_pos]; ring
    · have hyy' : infDistR y y' ≤ lam * infDistR y z := by
        rw [infDistR_eq_infNormR_sub, infDistR_eq_infNormR_sub]
        have hsub : y - y' = lam • (y - z) := by
          ext j; simp only [y', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub]; exact infNormR_smul_le hlam0 (y - z)
      calc
        infDistR x y' ≤ infDistR x y + infDistR y y' := infDistR_triangle x y y'
        _ ≤ δ + lam * infDistR y z := add_le_add hyd hyy'
        _ ≤ δ + (4 * δ / coordWidthR L i) * infDiamR L := by
          apply add_le_add_left
          exact mul_le_mul hlam_bound (infDistR_le_infDiamR L hyL hzL) (infDistR_nonneg _ _)
            (div_nonneg (by linarith) (le_of_lt hwL))
        _ = δ * (1 + 4 * infDiamR L / coordWidthR L i) := by ring
  · refine ⟨y, ⟨hyL, heq⟩, ?_⟩
    have hterm : 0 ≤ 4 * infDiamR L / coordWidthR L i :=
      div_nonneg (mul_nonneg (by norm_num) (infDiamR_nonneg L)) (le_of_lt hwL)
    calc
      infDistR x y ≤ δ := hyd
      _ ≤ δ * (1 + 4 * infDiamR L / coordWidthR L i) := by nlinarith
  · obtain ⟨z, hzL, hz⟩ := L.coordMin_attained i
    have hdenom_ge : coordWidthR L i / 2 < y i - z i := by
      rw [hz]; unfold coordWidthR coordMidR at *; linarith
    have hdenom_pos : 0 < y i - z i := lt_trans (half_pos hwL) hdenom_ge
    set lam : R := (y i - coordMidR L i) / (y i - z i)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one hdenom_pos]
      have : z i ≤ coordMidR L i := by
        rw [hz]; unfold coordMidR; linarith [coordMinR_le_coordMaxR L i]
      linarith
    have hlam_bound : lam ≤ 4 * δ / coordWidthR L i := by
      have hnum : y i - coordMidR L i ≤ 2 * δ := (abs_le.mp hy_mid).2
      calc
        lam = (y i - coordMidR L i) / (y i - z i) := rfl
        _ ≤ (2 * δ) / (coordWidthR L i / 2) :=
          div_le_div₀ (by linarith) hnum (half_pos hwL) (le_of_lt hdenom_ge)
        _ = 4 * δ / coordWidthR L i := by ring
    set y' : Fin m → R := (1 - lam) • y + lam • z
    refine ⟨y', ⟨L.convex hyL hzL (by linarith) hlam0 (by ring), ?_⟩, ?_⟩
    · simp only [y', mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [ne_of_gt hdenom_pos]; ring
    · have hyy' : infDistR y y' ≤ lam * infDistR y z := by
        rw [infDistR_eq_infNormR_sub, infDistR_eq_infNormR_sub]
        have hsub : y - y' = lam • (y - z) := by
          ext j; simp only [y', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub]; exact infNormR_smul_le hlam0 (y - z)
      calc
        infDistR x y' ≤ infDistR x y + infDistR y y' := infDistR_triangle x y y'
        _ ≤ δ + lam * infDistR y z := add_le_add hyd hyy'
        _ ≤ δ + (4 * δ / coordWidthR L i) * infDiamR L := by
          apply add_le_add_left
          exact mul_le_mul hlam_bound (infDistR_le_infDiamR L hyL hzL) (infDistR_nonneg _ _)
            (div_nonneg (by linarith) (le_of_lt hwL))
        _ = δ * (1 + 4 * infDiamR L / coordWidthR L i) := by ring

/-- Lemma 5.1 over an arbitrary `LinearOrderedField R`. -/
lemma normalized_weight_variationR {m : ℕ} (a b : Fin m → R)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    let A := ∑ i, a i
    let B := ∑ i, b i
    let E := ∑ i, |a i - b i|
    let α := fun i => a i / A
    let β := fun i => b i / B
    let r := 1 - ∑ i, min (α i) (β i)
    0 ≤ r ∧ r ≤ 1 ∧ r ≤ E / max A B := by
  intro A B E α β r
  have hsumα : ∑ i, α i = 1 := by
    simp only [α, ← Finset.sum_div]; exact div_self (ne_of_gt hA)
  have hsumβ : ∑ i, β i = 1 := by
    simp only [β, ← Finset.sum_div]; exact div_self (ne_of_gt hB)
  have hα0 : ∀ i, 0 ≤ α i := fun i => div_nonneg (ha i) (le_of_lt hA)
  have hβ0 : ∀ i, 0 ≤ β i := fun i => div_nonneg (hb i) (le_of_lt hB)
  have h2r : ∑ i, |α i - β i| = 2 * r := by
    have hpt : ∀ i, |α i - β i| = α i + β i - 2 * min (α i) (β i) := by
      intro i
      rcases le_total (α i) (β i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumα, hsumβ]
    dsimp only [r]; ring
  have hr0 : 0 ≤ r := by
    have h0 : 0 ≤ ∑ i, |α i - β i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hr1 : r ≤ 1 := by
    have hmin0 : 0 ≤ ∑ i, min (α i) (β i) :=
      Finset.sum_nonneg fun i _ => le_min (hα0 i) (hβ0 i)
    dsimp only [r]; linarith
  have hBA : |B - A| ≤ E := by
    have : B - A = ∑ i, (b i - a i) := by dsimp only [A, B]; rw [Finset.sum_sub_distrib]
    rw [this]
    calc
      |∑ i, (b i - a i)| ≤ ∑ i, |b i - a i| := Finset.abs_sum_le_sum_abs _ _
      _ = E := Finset.sum_congr rfl fun i _ => abs_sub_comm (b i) (a i)
  have hboundA : ∑ i, |α i - β i| ≤ 2 * E / A := by
    have htri : ∀ i, |α i - β i| ≤ |a i - b i| / A + b i * |1 / A - 1 / B| := by
      intro i
      have heq : α i - β i = (a i - b i) / A + b i * (1 / A - 1 / B) := by
        dsimp only [α, β]; ring
      rw [heq]
      calc
        |(a i - b i) / A + b i * (1 / A - 1 / B)|
            ≤ |(a i - b i) / A| + |b i * (1 / A - 1 / B)| := abs_add_le _ _
        _ = |a i - b i| / A + b i * |1 / A - 1 / B| := by
          rw [abs_div, abs_of_pos hA, abs_mul, abs_of_nonneg (hb i)]
    calc
      ∑ i, |α i - β i|
          ≤ ∑ i, (|a i - b i| / A + b i * |1 / A - 1 / B|) :=
            Finset.sum_le_sum fun i _ => htri i
      _ = E / A + B * |1 / A - 1 / B| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (E + |B - A|) / A := by
            have hdiff : B * |1 / A - 1 / B| = |B - A| / A := by
              have h1 : 1 / A - 1 / B = (B - A) / (A * B) := by
                field_simp [ne_of_gt hA, ne_of_gt hB]
              rw [h1, abs_div, abs_of_pos (mul_pos hA hB)]
              field_simp [ne_of_gt hA, ne_of_gt hB]; ring
            rw [hdiff, add_div]
      _ ≤ (E + E) / A := div_le_div_of_nonneg_right (by linarith) (le_of_lt hA)
      _ = 2 * E / A := by ring
  have hboundB : ∑ i, |α i - β i| ≤ 2 * E / B := by
    have htri : ∀ i, |α i - β i| ≤ |a i - b i| / B + a i * |1 / A - 1 / B| := by
      intro i
      have heq : α i - β i = (a i - b i) / B + a i * (1 / A - 1 / B) := by
        dsimp only [α, β]; ring
      rw [heq]
      calc
        |(a i - b i) / B + a i * (1 / A - 1 / B)|
            ≤ |(a i - b i) / B| + |a i * (1 / A - 1 / B)| := abs_add_le _ _
        _ = |a i - b i| / B + a i * |1 / A - 1 / B| := by
          rw [abs_div, abs_of_pos hB, abs_mul, abs_of_nonneg (ha i)]
    calc
      ∑ i, |α i - β i|
          ≤ ∑ i, (|a i - b i| / B + a i * |1 / A - 1 / B|) :=
            Finset.sum_le_sum fun i _ => htri i
      _ = E / B + A * |1 / A - 1 / B| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      _ = (E + |B - A|) / B := by
            have hdiff : A * |1 / A - 1 / B| = |B - A| / B := by
              have h1 : 1 / A - 1 / B = (B - A) / (A * B) := by
                field_simp [ne_of_gt hA, ne_of_gt hB]
              rw [h1, abs_div, abs_of_pos (mul_pos hA hB)]
              field_simp [ne_of_gt hA, ne_of_gt hB]; ring
            rw [hdiff, add_div]
      _ ≤ (E + E) / B := div_le_div_of_nonneg_right (by linarith) (le_of_lt hB)
      _ = 2 * E / B := by ring
  refine ⟨hr0, hr1, ?_⟩
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right hAB]; rw [h2r, mul_div_assoc] at hboundB; linarith
  · rw [max_eq_left hBA]; rw [h2r, mul_div_assoc] at hboundA; linarith

/-- Single-exponential recurrence `C_m(θ)` over any `LinearOrderedField R`. -/
def C_recR (θ : ℚ) : ℕ → R
  | 0 => 0
  | 1 => 1
  | m + 2 => (1 + 4 / (θ : R)) * C_recR θ (m + 1) + (2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2)

lemma C_recR_ge_one {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1) :
    ∀ {m : ℕ}, 1 ≤ m → (1 : R) ≤ C_recR θ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp [C_recR]
  | m + 2, _ => by
    have ih : (1 : R) ≤ C_recR θ (m + 1) := C_recR_ge_one hθ0 hθ1 (by omega)
    have ha : (1 : R) ≤ 1 + 4 / (θ : R) := by
      have : (0 : R) < 4 / (θ : R) := div_pos (by norm_num) hθ0
      linarith
    have hb : (0 : R) ≤ 2 * (1 + (θ : R)) / (1 - (θ : R)) := by
      apply div_nonneg <;> linarith
    have hm0 : (0 : R) ≤ (m + 2 : ℕ) := Nat.cast_nonneg _
    simp only [C_recR]
    nlinarith

/-- Lemma 4.3 over an arbitrary `LinearOrderedField R`: lifted recursive points on
active coordinates (`v_i(K) > 0`, `v_i(L) > 0`). -/
lemma liftedPointR_dist_le {n : ℕ} {θ : ℚ}
    (hθ0 : (0 : R) < (θ : R)) {Cprev : R} (hC : 1 ≤ Cprev)
    (ih : ∀ (A B : DCC R n) {δ' : R}, 0 ≤ δ' →
      HausdorffLeR A.carrier B.carrier δ' →
      infDistR (selectorR θ A) (selectorR θ B) ≤ Cprev * δ')
    {K L : DCC R (n + 1)} {δ : R} (hδ : 0 ≤ δ) (hH : HausdorffLeR K.carrier L.carrier δ)
    (i : Fin (n + 1)) (hvK : 0 < threshWeightR θ K i) (hvL : 0 < threshWeightR θ L i) :
    infDistR
      (insertCoordR i (coordMidR K i)
        (selectorR θ (DefinableSectionCompactness.projSectionDCC K i)))
      (insertCoordR i (coordMidR L i)
        (selectorR θ (DefinableSectionCompactness.projSectionDCC L i))) ≤
      (1 + 4 / (θ : R)) * Cprev * δ := by
  have hwK : 0 < coordWidthR K i := by
    have hsub : 0 < coordWidthR K i - (θ : R) * infDiamR K :=
      (lt_max_iff.mp hvK).resolve_left (lt_irrefl 0)
    have h0 : 0 ≤ (θ : R) * infDiamR K := mul_nonneg (le_of_lt hθ0) (infDiamR_nonneg K)
    linarith
  have hwL : 0 < coordWidthR L i := by
    have hsub : 0 < coordWidthR L i - (θ : R) * infDiamR L :=
      (lt_max_iff.mp hvL).resolve_left (lt_irrefl 0)
    have h0 : 0 ≤ (θ : R) * infDiamR L := mul_nonneg (le_of_lt hθ0) (infDiamR_nonneg L)
    linarith
  have hHproj :
      HausdorffLeR
        (DefinableSectionCompactness.projSectionDCC K i).carrier
        (DefinableSectionCompactness.projSectionDCC L i).carrier
        (δ * (1 + 4 / (θ : R))) := by
    rw [DefinableSectionCompactness.projSectionDCC_carrier,
        DefinableSectionCompactness.projSectionDCC_carrier]
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y', hy', hd⟩ := centralSectionR_directed hδ hH i hwL hx
      refine ⟨Fin.removeNth i y', ⟨y', hy', rfl⟩, le_trans (infDistR_removeNth_le i x y') ?_⟩
      have hasp := le_of_lt (active_aspectR_lt hθ0 L i hvL)
      have hfac : 1 + 4 * infDiamR L / coordWidthR L i ≤ 1 + 4 / (θ : R) := by
        have h1 : 4 * infDiamR L / coordWidthR L i = 4 * (infDiamR L / coordWidthR L i) := by ring
        have h2 : 4 / (θ : R) = 4 * (1 / (θ : R)) := by ring
        linarith
      exact le_trans hd (mul_le_mul_of_nonneg_left hfac hδ)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x', hx', hd⟩ := centralSectionR_directed hδ hH.symm i hwK hy
      refine ⟨Fin.removeNth i x', ⟨x', hx', rfl⟩, le_trans (infDistR_removeNth_le i y x') ?_⟩
      have hasp := le_of_lt (active_aspectR_lt hθ0 K i hvK)
      have hfac : 1 + 4 * infDiamR K / coordWidthR K i ≤ 1 + 4 / (θ : R) := by
        have h1 : 4 * infDiamR K / coordWidthR K i = 4 * (infDiamR K / coordWidthR K i) := by ring
        have h2 : 4 / (θ : R) = 4 * (1 / (θ : R)) := by ring
        linarith
      exact le_trans hd (mul_le_mul_of_nonneg_left hfac hδ)
  have hδ' : 0 ≤ δ * (1 + 4 / (θ : R)) := by
    have : (0 : R) < 4 / (θ : R) := div_pos (by norm_num) hθ0
    exact mul_nonneg hδ (by linarith)
  have hproj := ih
    (DefinableSectionCompactness.projSectionDCC K i)
    (DefinableSectionCompactness.projSectionDCC L i) hδ' hHproj
  have hmid : |coordMidR K i - coordMidR L i| ≤ (1 + 4 / (θ : R)) * Cprev * δ := by
    have ha : (1 : R) ≤ 1 + 4 / (θ : R) := by
      have : (0 : R) < 4 / (θ : R) := div_pos (by norm_num) hθ0; linarith
    have hprod : (1 : R) ≤ (1 + 4 / (θ : R)) * Cprev := by nlinarith
    calc
      |coordMidR K i - coordMidR L i| ≤ δ := coordMidR_sub_le hH i
      _ = 1 * δ := (one_mul δ).symm
      _ ≤ (1 + 4 / (θ : R)) * Cprev * δ := mul_le_mul_of_nonneg_right hprod hδ
  refine le_trans (infDistR_insertCoordR_le i _ _ _ _) (max_le hmid ?_)
  have hcomm : Cprev * (δ * (1 + 4 / (θ : R))) = (1 + 4 / (θ : R)) * Cprev * δ := by ring
  rwa [hcomm] at hproj

/-- Theorem 2.1 (2) over an **arbitrary (possibly non-Archimedean) `LinearOrderedField R`**:
if `K` and `L` have `R`-valued Hausdorff distance at most `δ ≥ 0`, then
`infDistR (selectorR θ K) (selectorR θ L) ≤ C_recR θ m * δ`. -/
theorem selectorR_lipschitz {θ : ℚ}
    (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (K L : DCC R m) {δ : R}, 0 ≤ δ →
      HausdorffLeR K.carrier L.carrier δ →
      infDistR (selectorR θ K) (selectorR θ L) ≤ C_recR θ m * δ
  | 0, hm, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, K, L, δ, hδ, hH => by
    simp only [C_recR, one_mul, selectorR]
    rw [infDistR_le_iff hδ]
    intro i; fin_cases i
    exact coordMidR_sub_le hH 0
  | m + 2, _, K, L, δ, hδ, hH => by
    have hCm1 : (1 : R) ≤ C_recR θ (m + 1) := C_recR_ge_one hθ0 hθ1 (by omega)
    have hCm2 : (1 : R) ≤ C_recR θ (m + 2) := C_recR_ge_one hθ0 hθ1 (by omega)
    by_cases hZK : totalWeightR θ K = 0
    · have hDK : infDiamR K = 0 := infDiamR_eq_zero_of_totalWeightR_eq_zero hθ1 K hZK
      have hsK : selectorR θ K = coordMidR K := by simp [selectorR, hZK]
      have hsL : selectorR θ L ∈ L.carrier := selectorR_mem hθ1 (by omega) L
      obtain ⟨u, huK, hud⟩ := hH.2 (selectorR θ L) hsL
      rw [eq_coordMidR_of_infDiamR_eq_zero K hDK huK] at hud
      rw [hsK, infDistR_comm]
      exact le_trans hud (by nlinarith)
    by_cases hZL : totalWeightR θ L = 0
    · have hDL : infDiamR L = 0 := infDiamR_eq_zero_of_totalWeightR_eq_zero hθ1 L hZL
      have hsL : selectorR θ L = coordMidR L := by simp [selectorR, hZL]
      have hsK : selectorR θ K ∈ K.carrier := selectorR_mem hθ1 (by omega) K
      obtain ⟨v, hvL, hvd⟩ := hH.1 (selectorR θ K) hsK
      rw [eq_coordMidR_of_infDiamR_eq_zero L hDL hvL] at hvd
      rw [hsL]
      exact le_trans hvd (by nlinarith)
    have hZKpos : 0 < totalWeightR θ K :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeightR_nonneg θ K i) (Ne.symm hZK)
    have hZLpos : 0 < totalWeightR θ L :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => threshWeightR_nonneg θ L i) (Ne.symm hZL)
    set α : Fin (m + 2) → R := fun i => threshWeightR θ K i / totalWeightR θ K
    set β : Fin (m + 2) → R := fun i => threshWeightR θ L i / totalWeightR θ L
    set γ : Fin (m + 2) → R := fun i => min (α i) (β i)
    set r : R := 1 - ∑ i, γ i
    set pK : Fin (m + 2) → (Fin (m + 2) → R) := fun i =>
      insertCoordR i (coordMidR K i)
        (selectorR θ (DefinableSectionCompactness.projSectionDCC K i))
    set pL : Fin (m + 2) → (Fin (m + 2) → R) := fun i =>
      insertCoordR i (coordMidR L i)
        (selectorR θ (DefinableSectionCompactness.projSectionDCC L i))
    have hpK_mem : ∀ i, pK i ∈ K.carrier := by
      intro i
      have hmem := selectorR_mem hθ1 (m := m + 1) (by omega)
        (DefinableSectionCompactness.projSectionDCC K i)
      rw [DefinableSectionCompactness.projSectionDCC_carrier] at hmem
      rcases hmem with ⟨x, hxsec, hxrem⟩
      have hins : pK i = x := by
        dsimp only [pK, insertCoordR]; rw [← hxrem, ← hxsec.2]
        exact Fin.insertNth_self_removeNth (α := fun _ => R) i x
      rw [hins]; exact hxsec.1
    have hpL_mem : ∀ i, pL i ∈ L.carrier := by
      intro i
      have hmem := selectorR_mem hθ1 (m := m + 1) (by omega)
        (DefinableSectionCompactness.projSectionDCC L i)
      rw [DefinableSectionCompactness.projSectionDCC_carrier] at hmem
      rcases hmem with ⟨x, hxsec, hxrem⟩
      have hins : pL i = x := by
        dsimp only [pL, insertCoordR]; rw [← hxrem, ← hxsec.2]
        exact Fin.insertNth_self_removeNth (α := fun _ => R) i x
      rw [hins]; exact hxsec.1
    have hsumα : ∑ i, α i = 1 := by simp only [α, ← Finset.sum_div]; exact div_self hZK
    have hsumβ : ∑ i, β i = 1 := by simp only [β, ← Finset.sum_div]; exact div_self hZL
    obtain ⟨hr0, hr1, hrE⟩ := normalized_weight_variationR
      (threshWeightR θ K) (threshWeightR θ L)
      (threshWeightR_nonneg θ K) (threshWeightR_nonneg θ L) hZKpos hZLpos
    have hE : ∑ i : Fin (m + 2), |threshWeightR θ K i - threshWeightR θ L i| ≤
        2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ := by
      calc
        ∑ i : Fin (m + 2), |threshWeightR θ K i - threshWeightR θ L i|
            ≤ ∑ _i : Fin (m + 2), 2 * (1 + (θ : R)) * δ :=
              Finset.sum_le_sum fun i _ => threshWeightR_sub_le (le_of_lt hθ0) hδ hH i
        _ = (m + 2 : ℕ) * (2 * (1 + (θ : R)) * δ) := by simp
        _ = 2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ := by ring
    have hsplit : selectorR θ K - selectorR θ L =
        (∑ i, γ i • (pK i - pL i)) +
        ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i)) := by
      simp only [selectorR, hZK, hZL, dite_false]
      simp only [smul_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    have ih := selectorR_lipschitz hθ0 hθ1 (m := m + 1) (by omega)
    have hcommon :
        infNormR (∑ i, γ i • (pK i - pL i)) ≤
          (1 - r) * (1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ := by
      have hterm : ∀ i, infNormR (γ i • (pK i - pL i)) ≤
          γ i * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ) := by
        intro i
        have hγ0 : 0 ≤ γ i :=
          le_min (div_nonneg (threshWeightR_nonneg θ K i) (le_of_lt hZKpos))
                 (div_nonneg (threshWeightR_nonneg θ L i) (le_of_lt hZLpos))
        by_cases hγpos : 0 < γ i
        · have hvK : 0 < threshWeightR θ K i :=
            (div_pos_iff_of_pos_right hZKpos).mp (lt_of_lt_of_le hγpos (min_le_left _ _))
          have hvL : 0 < threshWeightR θ L i :=
            (div_pos_iff_of_pos_right hZLpos).mp (lt_of_lt_of_le hγpos (min_le_right _ _))
          have hpdist := liftedPointR_dist_le hθ0 hCm1 ih hδ hH i hvK hvL
          calc
            infNormR (γ i • (pK i - pL i))
                ≤ γ i * infNormR (pK i - pL i) := infNormR_smul_le hγ0 _
            _ = γ i * infDistR (pK i) (pL i) := by rw [← infDistR_eq_infNormR_sub]
            _ ≤ γ i * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ) :=
              mul_le_mul_of_nonneg_left hpdist hγ0
        · have hγeq : γ i = 0 := le_antisymm (not_lt.mp hγpos) hγ0
          simp [hγeq, infNormR_zero]
      calc
        infNormR (∑ i, γ i • (pK i - pL i))
            ≤ ∑ i, infNormR (γ i • (pK i - pL i)) := infNormR_sum_le _ _
        _ ≤ ∑ i, γ i * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i, γ i) * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ) := by rw [← Finset.sum_mul]
        _ = (1 - r) * (1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ := by
              have : ∑ i, γ i = 1 - r := by dsimp only [r]; ring
              rw [this]; ring
    have hresid :
        infNormR ((∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i)) ≤
          (2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2 : ℕ) * δ + r * δ := by
      by_cases hr_zero : r = 0
      · have hαeq : ∀ i, α i - γ i = 0 := by
          have hsum : ∑ i, (α i - γ i) = 0 := by
            rw [Finset.sum_sub_distrib, hsumα]; dsimp only [r] at hr_zero; linarith
          have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))), 0 ≤ α i - γ i :=
            fun i _ => sub_nonneg.mpr (min_le_left _ _)
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
        have hβeq : ∀ i, β i - γ i = 0 := by
          have hsum : ∑ i, (β i - γ i) = 0 := by
            rw [Finset.sum_sub_distrib, hsumβ]; dsimp only [r] at hr_zero; linarith
          have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 2))), 0 ≤ β i - γ i :=
            fun i _ => sub_nonneg.mpr (min_le_right _ _)
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
        simp only [hαeq, hβeq, zero_smul, Finset.sum_const_zero, sub_self, infNormR_zero,
          hr_zero, zero_mul, add_zero]
        have h1θ : (0 : R) < 1 - (θ : R) := sub_pos.mpr hθ1
        positivity
      · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        set u : Fin (m + 2) → R := ∑ i, ((α i - γ i) / r) • pK i
        set v : Fin (m + 2) → R := ∑ i, ((β i - γ i) / r) • pL i
        have huK : u ∈ K.carrier := by
          refine K.convex.sum_mem
            (fun i _ => div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (le_of_lt hrpos)) ?_
            (fun i _ => hpK_mem i)
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hsumα]; exact div_self hr_zero
        have hvL : v ∈ L.carrier := by
          refine L.convex.sum_mem
            (fun i _ => div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (le_of_lt hrpos)) ?_
            (fun i _ => hpL_mem i)
          rw [← Finset.sum_div, Finset.sum_sub_distrib, hsumβ]; exact div_self hr_zero
        have hruv : (∑ i, (α i - γ i) • pK i) - (∑ i, (β i - γ i) • pL i) = r • (u - v) := by
          rw [smul_sub, Finset.smul_sum, Finset.smul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
            rw [smul_smul, mul_div_cancel₀ _ hr_zero]
        have hZmax : (1 - (θ : R)) * max (infDiamR K) (infDiamR L) ≤
            max (totalWeightR θ K) (totalWeightR θ L) := by
          rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr (le_of_lt hθ1))]
          exact max_le_max (totalWeightR_ge θ K) (totalWeightR_ge θ L)
        have hrmindiam : r * min (infDiamR K) (infDiamR L) ≤
            (2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2 : ℕ) * δ := by
          have h1θ : (0 : R) < 1 - (θ : R) := sub_pos.mpr hθ1
          have hmaxpos : 0 < max (totalWeightR θ K) (totalWeightR θ L) :=
            lt_of_lt_of_le hZKpos (le_max_left _ _)
          have hmin_le : (1 - (θ : R)) * min (infDiamR K) (infDiamR L) ≤
              max (totalWeightR θ K) (totalWeightR θ L) :=
            le_trans (mul_le_mul_of_nonneg_left min_le_max (le_of_lt h1θ)) hZmax
          have hrE' : r * max (totalWeightR θ K) (totalWeightR θ L) ≤
              2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ :=
            le_trans ((le_div_iff₀ hmaxpos).mp hrE) hE
          have hstep : r * ((1 - (θ : R)) * min (infDiamR K) (infDiamR L)) ≤
              2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ :=
            le_trans (mul_le_mul_of_nonneg_left hmin_le hr0) hrE'
          have : r * min (infDiamR K) (infDiamR L) * (1 - (θ : R)) ≤
              2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ := by linarith
          calc
            r * min (infDiamR K) (infDiamR L)
                ≤ (2 * (1 + (θ : R)) * (m + 2 : ℕ) * δ) / (1 - (θ : R)) :=
                  (le_div_iff₀ h1θ).mpr this
            _ = (2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2 : ℕ) * δ := by ring
        rw [hruv]
        calc
          infNormR (r • (u - v)) ≤ r * infNormR (u - v) := infNormR_smul_le hr0 _
          _ = r * infDistR u v := by rw [← infDistR_eq_infNormR_sub]
          _ ≤ r * (min (infDiamR K) (infDiamR L) + δ) :=
            mul_le_mul_of_nonneg_left (cross_pair_infDistR_le hH huK hvL) hr0
          _ = r * min (infDiamR K) (infDiamR L) + r * δ := by ring
          _ ≤ (2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2 : ℕ) * δ + r * δ :=
            add_le_add_right hrmindiam _
    rw [infDistR_eq_infNormR_sub, hsplit]
    have hsum_bound := le_trans (infNormR_add_le _ _) (add_le_add hcommon hresid)
    have hdrop : 0 ≤ r * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) - 1) * δ := by
      have ha : (1 : R) ≤ 1 + 4 / (θ : R) := by
        have : (0 : R) < 4 / (θ : R) := div_pos (by norm_num) hθ0; linarith
      have hge1 : (0 : R) ≤ (1 + 4 / (θ : R)) * C_recR θ (m + 1) - 1 :=
        sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ha hCm1)
      exact mul_nonneg (mul_nonneg hr0 hge1) hδ
    simp only [C_recR]
    have hring :
        (1 - r) * (1 + 4 / (θ : R)) * C_recR θ (m + 1) * δ +
          ((2 * (1 + (θ : R)) / (1 - (θ : R))) * (m + 2 : ℕ) * δ + r * δ) +
          r * ((1 + 4 / (θ : R)) * C_recR θ (m + 1) - 1) * δ =
        ((1 + 4 / (θ : R)) * C_recR θ (m + 1) +
          2 * (1 + (θ : R)) / (1 - (θ : R)) * (↑m + 2)) * δ := by
      push_cast; ring
    linarith [hsum_bound, hdrop, hring]

/-- Complete Theorem 2.1 over any o-minimal real closed ordered field `R`:
membership, uniform definability in families, and the single-exponential
Hausdorff-Lipschitz bound. -/
theorem theorem_2_1_ominimal {P : Type*}
    [OMinimalDefinability R P] {m : ℕ} (hm : 1 ≤ m)
    {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1)
    {F : P → DCC R m} (hF : OMinimalDefinability.DefFamily F)
    {ρ : P → P → R} {L : R} (hL : 0 ≤ L) (hρ : ∀ x y, 0 ≤ ρ x y)
    (hLip : ∀ x y, HausdorffLeR (F x).carrier (F y).carrier (L * ρ x y)) :
    (∀ x, selectorR θ (F x) ∈ (F x).carrier) ∧
    DefFun (fun x => selectorR θ (F x)) ∧
    (∀ x y, infDistR (selectorR θ (F x)) (selectorR θ (F y)) ≤
      C_recR θ m * L * ρ x y) := by
  refine ⟨fun x => selectorR_mem hθ1 hm (F x), selectorR_defFun θ hF, fun x y => ?_⟩
  have h := selectorR_lipschitz hθ0 hθ1 hm (F x) (F y) (mul_nonneg hL (hρ x y)) (hLip x y)
  linarith [show C_recR θ m * (L * ρ x y) = C_recR θ m * L * ρ x y by ring]

end HausdorffR

end DefinableSelector.OMinimal
