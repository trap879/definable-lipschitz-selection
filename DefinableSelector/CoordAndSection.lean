import DefinableSelector.Defs
import Mathlib.Tactic

/-!
# DefinableSelector.CoordAndSection

Section 4 and Lemma 5.2 of `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`:
* Attained nearest-point Hausdorff helper (`exists_mem_dist_le_hausdorffDist`)
* Lemma 4.1 (`coordMin_dist_le`, `coordMax_dist_le`, `coordMid_dist_le`,
  `coordWidth_dist_le`, `infDiam_dist_le`, `threshWeight_dist_le`)
* Lemma 4.2 (`centralSection_hausdorffDist`)
* Lemma 4.3 (`liftedPoint_dist_le`)
* Lemma 5.2 (`cross_pair_dist_le`)
-/

open Set Finset

namespace DefinableSelector

section HausdorffHelpers

variable {m : ℕ}

/-- Compactness attains a nearest point in `T` within `d_H(S, T)` of any `x ∈ S`. -/
lemma exists_mem_dist_le_hausdorffDist {α : Type*} [MetricSpace α] {S T : Set α}
    (hS : IsCompact S) (hT : IsCompact T) (hTne : T.Nonempty)
    {x : α} (hx : x ∈ S) :
    ∃ y ∈ T, dist x y ≤ Metric.hausdorffDist S T := by
  obtain ⟨y, hyT, hmin⟩ :=
    hT.exists_isMinOn hTne (continuous_const.dist continuous_id).continuousOn
  refine ⟨y, hyT, ?_⟩
  haveI : Nonempty T := hTne.to_subtype
  have hinf : dist x y = Metric.infDist x T := by
    apply le_antisymm
    · rw [Metric.infDist_eq_iInf]
      exact le_ciInf fun z => hmin z.2
    · exact Metric.infDist_le_dist_of_mem hyT
  rw [hinf]
  exact Metric.infDist_le_hausdorffDist_of_mem hx
    (Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded
      ⟨x, hx⟩ hTne hS.isBounded hT.isBounded)

/-- Directed bound characterization of `Metric.hausdorffDist` for compact nonempty sets. -/
lemma hausdorffDist_le_of_forall_exists {α : Type*} [MetricSpace α] {S T : Set α}
    (_hS : IsCompact S) (_hT : IsCompact T) (_hSne : S.Nonempty) (_hTne : T.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hST : ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ δ)
    (hTS : ∀ y ∈ T, ∃ x ∈ S, dist y x ≤ δ) :
    Metric.hausdorffDist S T ≤ δ :=
  Metric.hausdorffDist_le_of_mem_dist hδ hST hTS

/-- Lemma 5.2: every cross pair satisfies `dist u v ≤ min (infDiam K) (infDiam L) + d_H(K, L)`. -/
theorem cross_pair_dist_le (K L : CompactConvex m)
    {u v : Fin m → ℝ} (hu : u ∈ K.carrier) (hv : v ∈ L.carrier) :
    dist u v ≤ min (infDiam K) (infDiam L) + Metric.hausdorffDist K.carrier L.carrier := by
  have hK : dist u v ≤ infDiam K + Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨v', hv'K, hv'd⟩ :=
      exists_mem_dist_le_hausdorffDist L.isCompact K.isCompact K.nonempty hv
    rw [Metric.hausdorffDist_comm] at hv'd
    calc
      dist u v ≤ dist u v' + dist v' v := dist_triangle u v' v
      _ = dist u v' + dist v v' := by rw [dist_comm v' v]
      _ ≤ infDiam K + Metric.hausdorffDist K.carrier L.carrier :=
        add_le_add (dist_le_infDiam K hu hv'K) hv'd
  have hL : dist u v ≤ infDiam L + Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨u', hu'L, hu'd⟩ :=
      exists_mem_dist_le_hausdorffDist K.isCompact L.isCompact L.nonempty hu
    calc
      dist u v ≤ dist u u' + dist u' v := dist_triangle u u' v
      _ ≤ Metric.hausdorffDist K.carrier L.carrier + infDiam L :=
        add_le_add hu'd (dist_le_infDiam L hu'L hv)
      _ = infDiam L + Metric.hausdorffDist K.carrier L.carrier := add_comm _ _
  rcases le_total (infDiam K) (infDiam L) with h | h
  · rw [min_eq_left h]; exact hK
  · rw [min_eq_right h]; exact hL

end HausdorffHelpers

section Lemma41

variable {m : ℕ}

lemma coordMin_dist_le (K L : CompactConvex m) (i : Fin m) :
    |coordMin K i - coordMin L i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
  have h1 : coordMin L i - coordMin K i ≤ Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨x, hxK, hx⟩ := exists_mem_coordMin K i
    obtain ⟨y, hyL, hyd⟩ :=
      exists_mem_dist_le_hausdorffDist K.isCompact L.isCompact L.nonempty hxK
    have hyi : coordMin L i ≤ y i := coordMin_le L i hyL
    have hxy : |x i - y i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
      simpa [Real.dist_eq] using le_trans (dist_le_pi_dist x y i) hyd
    linarith [(abs_le.mp hxy).1]
  have h2 : coordMin K i - coordMin L i ≤ Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨y, hyL, hy⟩ := exists_mem_coordMin L i
    obtain ⟨x, hxK, hxd⟩ :=
      exists_mem_dist_le_hausdorffDist L.isCompact K.isCompact K.nonempty hyL
    rw [Metric.hausdorffDist_comm] at hxd
    have hxi : coordMin K i ≤ x i := coordMin_le K i hxK
    have hyx : |y i - x i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
      simpa [Real.dist_eq] using le_trans (dist_le_pi_dist y x i) hxd
    linarith [(abs_le.mp hyx).1]
  exact abs_le.mpr ⟨by linarith, h2⟩

lemma coordMax_dist_le (K L : CompactConvex m) (i : Fin m) :
    |coordMax K i - coordMax L i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
  have h1 : coordMax K i - coordMax L i ≤ Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨x, hxK, hx⟩ := exists_mem_coordMax K i
    obtain ⟨y, hyL, hyd⟩ :=
      exists_mem_dist_le_hausdorffDist K.isCompact L.isCompact L.nonempty hxK
    have hyi : y i ≤ coordMax L i := le_coordMax L i hyL
    have hxy : |x i - y i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
      simpa [Real.dist_eq] using le_trans (dist_le_pi_dist x y i) hyd
    linarith [(abs_le.mp hxy).2]
  have h2 : coordMax L i - coordMax K i ≤ Metric.hausdorffDist K.carrier L.carrier := by
    obtain ⟨y, hyL, hy⟩ := exists_mem_coordMax L i
    obtain ⟨x, hxK, hxd⟩ :=
      exists_mem_dist_le_hausdorffDist L.isCompact K.isCompact K.nonempty hyL
    rw [Metric.hausdorffDist_comm] at hxd
    have hxi : x i ≤ coordMax K i := le_coordMax K i hxK
    have hyx : |y i - x i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
      simpa [Real.dist_eq] using le_trans (dist_le_pi_dist y x i) hxd
    linarith [(abs_le.mp hyx).2]
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma coordMid_dist_le (K L : CompactConvex m) (i : Fin m) :
    |coordMid K i - coordMid L i| ≤ Metric.hausdorffDist K.carrier L.carrier := by
  have hmin := abs_le.mp (coordMin_dist_le K L i)
  have hmax := abs_le.mp (coordMax_dist_le K L i)
  unfold coordMid
  rw [abs_le]
  constructor <;> linarith

lemma coordWidth_dist_le (K L : CompactConvex m) (i : Fin m) :
    |coordWidth K i - coordWidth L i| ≤ 2 * Metric.hausdorffDist K.carrier L.carrier := by
  have hmin := abs_le.mp (coordMin_dist_le K L i)
  have hmax := abs_le.mp (coordMax_dist_le K L i)
  unfold coordWidth
  rw [abs_le]
  constructor <;> linarith

lemma infDiam_dist_le (K L : CompactConvex m) :
    |infDiam K - infDiam L| ≤ 2 * Metric.hausdorffDist K.carrier L.carrier := by
  unfold infDiam
  split_ifs with h
  · rw [abs_le]
    constructor
    · obtain ⟨j, hj, hmaxL⟩ := Finset.exists_mem_eq_sup' h (coordWidth L)
      have hjK : coordWidth K j ≤ Finset.univ.sup' h (coordWidth K) :=
        Finset.le_sup' (coordWidth K) hj
      have hdiff := (abs_le.mp (coordWidth_dist_le K L j)).1
      linarith
    · obtain ⟨j, hj, hmaxK⟩ := Finset.exists_mem_eq_sup' h (coordWidth K)
      have hjL : coordWidth L j ≤ Finset.univ.sup' h (coordWidth L) :=
        Finset.le_sup' (coordWidth L) hj
      have hdiff := (abs_le.mp (coordWidth_dist_le K L j)).2
      linarith
  · simp [Metric.hausdorffDist_nonneg]

/-- Lemma 4.1 (weight stability): `|v_i(K) - v_i(L)| ≤ 2 (1 + θ) d_H(K, L)`. -/
lemma threshWeight_dist_le {θ : ℝ} (hθ0 : 0 ≤ θ) (K L : CompactConvex m) (i : Fin m) :
    |threshWeight θ K i - threshWeight θ L i| ≤
      2 * (1 + θ) * Metric.hausdorffDist K.carrier L.carrier := by
  unfold threshWeight
  have hlip :
      |max 0 (coordWidth K i - θ * infDiam K) - max 0 (coordWidth L i - θ * infDiam L)| ≤
        |(coordWidth K i - θ * infDiam K) - (coordWidth L i - θ * infDiam L)| :=
    abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
  have hsplit :
      (coordWidth K i - θ * infDiam K) - (coordWidth L i - θ * infDiam L) =
        (coordWidth K i - coordWidth L i) - θ * (infDiam K - infDiam L) := by ring
  calc
    |max 0 (coordWidth K i - θ * infDiam K) - max 0 (coordWidth L i - θ * infDiam L)|
        ≤ |(coordWidth K i - coordWidth L i) - θ * (infDiam K - infDiam L)| := by
          rw [← hsplit]; exact hlip
    _ ≤ |coordWidth K i - coordWidth L i| + |θ * (infDiam K - infDiam L)| :=
          abs_sub _ _
    _ = |coordWidth K i - coordWidth L i| + θ * |infDiam K - infDiam L| := by
          rw [abs_mul, abs_of_nonneg hθ0]
    _ ≤ 2 * Metric.hausdorffDist K.carrier L.carrier +
          θ * (2 * Metric.hausdorffDist K.carrier L.carrier) :=
          add_le_add (coordWidth_dist_le K L i)
            (mul_le_mul_of_nonneg_left (infDiam_dist_le K L) hθ0)
    _ = 2 * (1 + θ) * Metric.hausdorffDist K.carrier L.carrier := by ring

end Lemma41

section Lemma42And43

variable {m : ℕ}

/-- Directed central-section estimate (core of Lemma 4.2). -/
lemma centralSection_directed_dist (K L : CompactConvex m) (i : Fin m)
    (hwL : 0 < coordWidth L i) {x : Fin m → ℝ} (hx : x ∈ centralSection K i) :
    ∃ y' ∈ centralSection L i,
      dist x y' ≤ Metric.hausdorffDist K.carrier L.carrier * (1 + 4 * infDiam L / coordWidth L i) := by
  set δ := Metric.hausdorffDist K.carrier L.carrier
  have hδ : 0 ≤ δ := Metric.hausdorffDist_nonneg
  obtain ⟨y, hyL, hyd⟩ :=
    exists_mem_dist_le_hausdorffDist K.isCompact L.isCompact L.nonempty hx.1
  have hy_mid : |y i - coordMid L i| ≤ 2 * δ := by
    have hxi : x i = coordMid K i := hx.2
    have h1 : |y i - x i| ≤ δ := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using le_trans (dist_le_pi_dist x y i) hyd
    have h2 : |coordMid K i - coordMid L i| ≤ δ := coordMid_dist_le K L i
    calc
      |y i - coordMid L i| = |(y i - x i) + (coordMid K i - coordMid L i)| := by
        rw [hxi]; ring_nf
      _ ≤ |y i - x i| + |coordMid K i - coordMid L i| := abs_add_le _ _
      _ ≤ δ + δ := add_le_add h1 h2
      _ = 2 * δ := by ring
  rcases lt_trichotomy (y i) (coordMid L i) with hlt | heq | hgt
  · -- Case `y i < c_i(L)`: interpolate toward `z` attaining `coordMax L i`.
    obtain ⟨z, hzL, hz⟩ := exists_mem_coordMax L i
    have hdenom_ge : coordWidth L i / 2 < z i - y i := by
      rw [hz]; unfold coordWidth coordMid at *; linarith
    have hdenom_pos : 0 < z i - y i := lt_trans (half_pos hwL) hdenom_ge
    set lam : ℝ := (coordMid L i - y i) / (z i - y i)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one hdenom_pos]
      have : coordMid L i ≤ z i := by
        rw [hz]; unfold coordMid; linarith [coordMin_le_coordMax L i]
      linarith
    have hlam_bound : lam ≤ 4 * δ / coordWidth L i := by
      have hnum : coordMid L i - y i ≤ 2 * δ := by
        have := (abs_le.mp hy_mid).1; linarith
      calc
        lam = (coordMid L i - y i) / (z i - y i) := rfl
        _ ≤ (2 * δ) / (coordWidth L i / 2) :=
          div_le_div₀ (by linarith) hnum (half_pos hwL) (le_of_lt hdenom_ge)
        _ = 4 * δ / coordWidth L i := by ring
    set y' : Fin m → ℝ := (1 - lam) • y + lam • z
    refine ⟨y', ⟨L.convex hyL hzL (by linarith) hlam0 (by ring), ?_⟩, ?_⟩
    · simp only [y', mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [ne_of_gt hdenom_pos]
      ring
    · have hyy' : dist y y' = lam * dist y z := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : y - y' = lam • (y - z) := by
          ext j; simp only [y', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hlam0]
      calc
        dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
        _ = dist x y + lam * dist y z := by rw [hyy']
        _ ≤ δ + (4 * δ / coordWidth L i) * infDiam L := by
          apply add_le_add hyd
          exact mul_le_mul hlam_bound (dist_le_infDiam L hyL hzL) dist_nonneg
            (div_nonneg (by linarith) (le_of_lt hwL))
        _ = δ * (1 + 4 * infDiam L / coordWidth L i) := by ring
  · -- Case `y i = c_i(L)`: take `y' = y`.
    refine ⟨y, ⟨hyL, heq⟩, ?_⟩
    have hterm : 0 ≤ 4 * infDiam L / coordWidth L i :=
      div_nonneg (mul_nonneg (by norm_num) (infDiam_nonneg L)) (le_of_lt hwL)
    calc
      dist x y ≤ δ := hyd
      _ ≤ δ * (1 + 4 * infDiam L / coordWidth L i) := by nlinarith
  · -- Case `y i > c_i(L)`: interpolate toward `z` attaining `coordMin L i`.
    obtain ⟨z, hzL, hz⟩ := exists_mem_coordMin L i
    have hdenom_ge : coordWidth L i / 2 < y i - z i := by
      rw [hz]; unfold coordWidth coordMid at *; linarith
    have hdenom_pos : 0 < y i - z i := lt_trans (half_pos hwL) hdenom_ge
    set lam : ℝ := (y i - coordMid L i) / (y i - z i)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hdenom_pos)
    have hlam1 : lam ≤ 1 := by
      rw [div_le_one hdenom_pos]
      have : z i ≤ coordMid L i := by
        rw [hz]; unfold coordMid; linarith [coordMin_le_coordMax L i]
      linarith
    have hlam_bound : lam ≤ 4 * δ / coordWidth L i := by
      have hnum : y i - coordMid L i ≤ 2 * δ := (abs_le.mp hy_mid).2
      calc
        lam = (y i - coordMid L i) / (y i - z i) := rfl
        _ ≤ (2 * δ) / (coordWidth L i / 2) :=
          div_le_div₀ (by linarith) hnum (half_pos hwL) (le_of_lt hdenom_ge)
        _ = 4 * δ / coordWidth L i := by ring
    set y' : Fin m → ℝ := (1 - lam) • y + lam • z
    refine ⟨y', ⟨L.convex hyL hzL (by linarith) hlam0 (by ring), ?_⟩, ?_⟩
    · simp only [y', mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
      field_simp [ne_of_gt hdenom_pos]
      ring
    · have hyy' : dist y y' = lam * dist y z := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : y - y' = lam • (y - z) := by
          ext j; simp only [y', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hlam0]
      calc
        dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
        _ = dist x y + lam * dist y z := by rw [hyy']
        _ ≤ δ + (4 * δ / coordWidth L i) * infDiam L := by
          apply add_le_add hyd
          exact mul_le_mul hlam_bound (dist_le_infDiam L hyL hzL) dist_nonneg
            (div_nonneg (by linarith) (le_of_lt hwL))
        _ = δ * (1 + 4 * infDiam L / coordWidth L i) := by ring

/-- Lemma 4.2: Hausdorff distance between central sections. -/
theorem centralSection_hausdorffDist (K L : CompactConvex m) (i : Fin m)
    (hwK : 0 < coordWidth K i) (hwL : 0 < coordWidth L i) :
    Metric.hausdorffDist (centralSection K i) (centralSection L i) ≤
      Metric.hausdorffDist K.carrier L.carrier *
        (1 + 4 * max (infDiam K / coordWidth K i) (infDiam L / coordWidth L i)) := by
  set δ := Metric.hausdorffDist K.carrier L.carrier
  set M := max (infDiam K / coordWidth K i) (infDiam L / coordWidth L i)
  have hM0 : 0 ≤ M :=
    le_trans (div_nonneg (infDiam_nonneg K) (le_of_lt hwK)) (le_max_left _ _)
  have hδ0 : 0 ≤ δ := Metric.hausdorffDist_nonneg
  refine hausdorffDist_le_of_forall_exists
    (centralSection_isCompact K i) (centralSection_isCompact L i)
    (centralSection_nonempty K i) (centralSection_nonempty L i)
    (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨y', hy', hd⟩ := centralSection_directed_dist K L i hwL hx
    refine ⟨y', hy', le_trans hd ?_⟩
    have hLle : infDiam L / coordWidth L i ≤ M := le_max_right _ _
    have : 1 + 4 * infDiam L / coordWidth L i ≤ 1 + 4 * M := by
      have : 4 * infDiam L / coordWidth L i = 4 * (infDiam L / coordWidth L i) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left this hδ0
  · intro y hy
    obtain ⟨x', hx', hd⟩ := centralSection_directed_dist L K i hwK hy
    rw [Metric.hausdorffDist_comm] at hd
    refine ⟨x', hx', le_trans hd ?_⟩
    have hKle : infDiam K / coordWidth K i ≤ M := le_max_left _ _
    have : 1 + 4 * infDiam K / coordWidth K i ≤ 1 + 4 * M := by
      have : 4 * infDiam K / coordWidth K i = 4 * (infDiam K / coordWidth K i) := by ring
      linarith
    exact mul_le_mul_of_nonneg_left this hδ0

/-- Coordinate projection does not increase Hausdorff distance. -/
lemma projSection_hausdorffDist_le {n : ℕ} (K L : CompactConvex (n + 1)) (i : Fin (n + 1)) :
    Metric.hausdorffDist (projSection K i) (projSection L i) ≤
      Metric.hausdorffDist (centralSection K i) (centralSection L i) := by
  refine hausdorffDist_le_of_forall_exists
    (projSectionCC K i).isCompact (projSectionCC L i).isCompact
    (projSectionCC K i).nonempty (projSectionCC L i).nonempty
    Metric.hausdorffDist_nonneg ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ :=
      exists_mem_dist_le_hausdorffDist
        (centralSection_isCompact K i) (centralSection_isCompact L i)
        (centralSection_nonempty L i) hx
    exact ⟨Fin.removeNth i y, ⟨y, hy, rfl⟩, le_trans (dist_removeNth_le i x y) hd⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hd⟩ :=
      exists_mem_dist_le_hausdorffDist
        (centralSection_isCompact L i) (centralSection_isCompact K i)
        (centralSection_nonempty K i) hy
    rw [Metric.hausdorffDist_comm] at hd
    exact ⟨Fin.removeNth i x, ⟨x, hx, rfl⟩, le_trans (dist_removeNth_le i y x) hd⟩

/-- Lemma 4.3: lifted recursive points on active coordinates (`v_i(K) > 0`, `v_i(L) > 0`). -/
theorem liftedPoint_dist_le {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ)
    {Cprev : ℝ} (hC : 1 ≤ Cprev)
    (ih : ∀ A B : CompactConvex n,
      dist (selector θ A) (selector θ B) ≤ Cprev * Metric.hausdorffDist A.carrier B.carrier)
    (K L : CompactConvex (n + 1)) (i : Fin (n + 1))
    (hvK : 0 < threshWeight θ K i) (hvL : 0 < threshWeight θ L i) :
    dist (insertCoord i (coordMid K i) (selector θ (projSectionCC K i)))
         (insertCoord i (coordMid L i) (selector θ (projSectionCC L i))) ≤
      (1 + 4 / θ) * Cprev * Metric.hausdorffDist K.carrier L.carrier := by
  set δ := Metric.hausdorffDist K.carrier L.carrier
  have hδ : 0 ≤ δ := Metric.hausdorffDist_nonneg
  have hC0 : 0 ≤ Cprev := by linarith
  have hwK : 0 < coordWidth K i := active_coordWidth_pos hθ0 K i hvK
  have hwL : 0 < coordWidth L i := active_coordWidth_pos hθ0 L i hvL
  have hM : max (infDiam K / coordWidth K i) (infDiam L / coordWidth L i) ≤ 1 / θ :=
    max_le (le_of_lt (active_aspect_lt hθ0 K i hvK)) (le_of_lt (active_aspect_lt hθ0 L i hvL))
  have hproj :
      dist (selector θ (projSectionCC K i)) (selector θ (projSectionCC L i)) ≤
        (1 + 4 / θ) * Cprev * δ := by
    calc
      dist (selector θ (projSectionCC K i)) (selector θ (projSectionCC L i))
          ≤ Cprev * Metric.hausdorffDist (projSection K i) (projSection L i) :=
            ih (projSectionCC K i) (projSectionCC L i)
      _ ≤ Cprev * Metric.hausdorffDist (centralSection K i) (centralSection L i) :=
            mul_le_mul_of_nonneg_left (projSection_hausdorffDist_le K L i) hC0
      _ ≤ Cprev * (δ * (1 + 4 * max (infDiam K / coordWidth K i) (infDiam L / coordWidth L i))) :=
            mul_le_mul_of_nonneg_left (centralSection_hausdorffDist K L i hwK hwL) hC0
      _ ≤ Cprev * (δ * (1 + 4 * (1 / θ))) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            apply mul_le_mul_of_nonneg_left _ hδ
            linarith
      _ = (1 + 4 / θ) * Cprev * δ := by ring
  have hmid : |coordMid K i - coordMid L i| ≤ (1 + 4 / θ) * Cprev * δ := by
    have ha : 1 ≤ 1 + 4 / θ := by
      have : 0 < 4 / θ := div_pos (by norm_num) hθ0
      linarith
    have hprod : 1 ≤ (1 + 4 / θ) * Cprev := by nlinarith
    calc
      |coordMid K i - coordMid L i| ≤ δ := coordMid_dist_le K L i
      _ = 1 * δ := (one_mul δ).symm
      _ ≤ (1 + 4 / θ) * Cprev * δ := mul_le_mul_of_nonneg_right hprod hδ
  exact le_trans (dist_insertNth_le i _ _ _ _) (max_le hmid hproj)

end Lemma42And43

end DefinableSelector
