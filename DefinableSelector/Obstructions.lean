import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# DefinableSelector.Obstructions

Two formal obstruction theorems accompanying `DEFINABLE_HAUSDORFF_LIPSCHITZ_SELECTION_r02.md`
and `Finite_Definable_Convex_Selectors_r03.pdf`:

1. `przeslawski_yost_cor19_counterexample` / `przeslawski_yost_cor19_not_lipschitz`
   (Proposition B.1 of `Finite_Definable_Convex_Selectors_r03.pdf`):
   Pointwise fixing on already feasible values is incompatible with Lipschitz continuity
   in the printed function norm `‖h‖₀ = Lip(h) + |h(0)|` of Przesławski–Yost (1995, Cor. 19),
   even for the constant compact interval fiber `I = [0, 1]`.

2. `central_section_factor_five_obstruction`
   (Section 14 of `Finite_Definable_Convex_Selectors_r03.pdf`):
   An explicit planar triangle family `(K, L_δ)` with `d_H(K, L_δ) = δ` and unit
   widths/diameters whose widest-coordinate central sections have Hausdorff distance
   at least `δ * (1 + 4 / (1 + 4 * δ))`, approaching `5 * δ` as `δ → 0⁺`.
-/

namespace DefinableSelector.Obstructions

section PrzeslawskiYostCor19

/-- The constant compact interval fiber `I = [0, 1]`. -/
def unitI : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Proposition B.1 of `Finite_Definable_Convex_Selectors_r03.pdf`:
For any operator `R` sending functions to `I`-valued functions on `I` and fixing values
that already lie in `I`, the functions `f(t) = t` and `g_ε(t) = t - ε` (`0 < ε < 1`)
have `‖f - g_ε‖₀ = ε` (zero Lipschitz seminorm on `I`, value `ε` at `0`), yet the
repaired difference `R f - R g_ε` has secant slope at least `1` on `[0, ε]`. -/
theorem przeslawski_yost_cor19_counterexample
    (R : (ℝ → ℝ) → (ℝ → ℝ))
    (hmem : ∀ h t, t ∈ unitI → R h t ∈ unitI)
    (hfix : ∀ h t, t ∈ unitI → h t ∈ unitI → R h t = h t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let f : ℝ → ℝ := fun t => t
    let g : ℝ → ℝ := fun t => t - ε
    (∀ s t, |(f s - g s) - (f t - g t)| = 0) ∧
      |f 0 - g 0| = ε ∧
      1 ≤ ((R f ε - R g ε) - (R f 0 - R g 0)) / ε ∧
      1 ≤ |(R f ε - R g ε) - (R f 0 - R g 0)| / |ε - 0| := by
  intro f g
  have h0I : (0 : ℝ) ∈ unitI := ⟨le_rfl, zero_le_one⟩
  have hεI : ε ∈ unitI := ⟨le_of_lt hε0, le_of_lt hε1⟩
  have hf0 : R f 0 = 0 := hfix f 0 h0I h0I
  have hfε : R f ε = ε := hfix f ε hεI hεI
  have hgε_val : g ε ∈ unitI := by
    simp only [g, sub_self]
    exact h0I
  have hgε : R g ε = 0 := by
    have h := hfix g ε hεI hgε_val
    simpa [g] using h
  have hg0_nonneg : 0 ≤ R g 0 := (hmem g 0 h0I).1
  have hdiff_eq : (R f ε - R g ε) - (R f 0 - R g 0) = ε + R g 0 := by
    rw [hfε, hgε, hf0]; ring
  have hslope : 1 ≤ ((R f ε - R g ε) - (R f 0 - R g 0)) / ε := by
    rw [hdiff_eq]
    exact (le_div_iff₀ hε0).mpr (by linarith)
  have habs_slope : 1 ≤ |(R f ε - R g ε) - (R f 0 - R g 0)| / |ε - 0| := by
    rw [sub_zero, abs_of_pos hε0]
    exact le_trans hslope (div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hε0))
  refine ⟨?_, ?_, hslope, habs_slope⟩
  · intro s t
    simp [f, g]
  · simp [f, g, abs_of_pos hε0]

/-- Corollary: no such pointwise-fixing operator `R` can be Lipschitz (or even
continuous at `f(t) = t`) in the printed norm `‖h‖₀ = Lip_I(h) + |h(0)|`. -/
theorem przeslawski_yost_cor19_not_lipschitz
    (R : (ℝ → ℝ) → (ℝ → ℝ))
    (hmem : ∀ h t, t ∈ unitI → R h t ∈ unitI)
    (hfix : ∀ h t, t ∈ unitI → h t ∈ unitI → R h t = h t) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        |(R (fun t => t) ε - R (fun t => t - ε) ε) -
          (R (fun t => t) 0 - R (fun t => t - ε) 0)| / |ε - 0| ≤ C * ε := by
  rintro ⟨C, hC0, hLip⟩
  let ε : ℝ := min (1 / 2) (1 / (2 * (C + 1)))
  have hC1 : 0 < C + 1 := by linarith
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_obs := (przeslawski_yost_cor19_counterexample R hmem hfix hε0 hε1).2.2.2
  have h_ub := hLip ε hε0 hε1
  have hε_le : ε ≤ 1 / (2 * (C + 1)) := min_le_right _ _
  have hCε : C * ε < 1 := by
    have h1 : C * ε ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hε_le hC0
    have h2 : C * (1 / (2 * (C + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    exact lt_of_le_of_lt h1 h2
  linarith

end PrzeslawskiYostCor19

section FactorFiveObstruction

/-- Barycentric parameterization of the fixed triangle
`K = conv{(0, -1/2), (0, 1/2), (1, 0)}` in `Fin 2 → ℝ`. -/
def K_tri : Set (Fin 2 → ℝ) :=
  {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    x 0 = w ∧ x 1 = (v - u) / 2}

/-- Barycentric parameterization of the shifted triangle
`L_δ = conv{(-δ, -1/2 + δ), (-δ, 1/2 + δ), (1 - δ, -δ)}` in `Fin 2 → ℝ`. -/
def L_tri (δ : ℝ) : Set (Fin 2 → ℝ) :=
  {y | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    y 0 = w - δ ∧ y 1 = (v - u) / 2 + δ * (u + v - w)}

private lemma pair_dist_le_of_abs {x y : Fin 2 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0 - y 0| ≤ r) (h1 : |x 1 - y 1| ≤ r) : dist x y ≤ r := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma abs_coord0_le_dist (x y : Fin 2 → ℝ) : |x 0 - y 0| ≤ dist x y := by
  rw [dist_eq_norm]
  exact norm_le_pi_norm (x - y) 0

/-- Section 14 of `Finite_Definable_Convex_Selectors_r03.pdf`:
For `0 < δ < 1/4`, the triangles `K = K_tri` and `L_δ = L_tri δ` have:
1. `d_{H,∞}(K, L_δ) = δ` (bidirectional `δ`-proximity and attained distance `δ`),
2. coordinate-1 extrema `[-1/2, 1/2]` (midpoint `0`, width `1`) for `K` and
   `[-1/2 + δ, 1/2 + δ]` (midpoint `δ`, width `1`) for `L_δ`,
3. central-section `x₀`-projections `[0, 1]` for `K ∩ {x₁ = 0}` and
   `[-δ, 1 - δ - 4δ / (1 + 4δ)]` for `L_δ ∩ {y₁ = δ}`,
4. hence the right endpoint `![1, 0]` of `K ∩ {x₁ = 0}` has distance at least
   `δ * (1 + 4 / (1 + 4δ))` from every point of `L_δ ∩ {y₁ = δ}`, attained at
   `![1 - δ - 4δ / (1 + 4δ), δ]`. -/
theorem central_section_factor_five_obstruction {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    -- (1) Exact Hausdorff distance δ in ℓ^∞
    ((∀ x ∈ K_tri, ∃ y ∈ L_tri δ, dist x y ≤ δ) ∧
      (∀ y ∈ L_tri δ, ∃ x ∈ K_tri, dist y x ≤ δ) ∧
      (![1, 0] : Fin 2 → ℝ) ∈ K_tri ∧
      (∀ y ∈ L_tri δ, δ ≤ dist (![1, 0] : Fin 2 → ℝ) y)) ∧
    -- (2) Coordinate-1 extrema (widths = 1, midpoints 0 and δ)
    ((∀ x ∈ K_tri, -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2) ∧
      (![0, -(1 / 2)] : Fin 2 → ℝ) ∈ K_tri ∧ (![0, 1 / 2] : Fin 2 → ℝ) ∈ K_tri ∧
      (∀ y ∈ L_tri δ, -(1 / 2) + δ ≤ y 1 ∧ y 1 ≤ 1 / 2 + δ) ∧
      (![-δ, -(1 / 2) + δ] : Fin 2 → ℝ) ∈ L_tri δ ∧
      (![-δ, 1 / 2 + δ] : Fin 2 → ℝ) ∈ L_tri δ) ∧
    -- (3) Exact central-section witness and lower bound δ * (1 + 4 / (1 + 4δ))
    ((![1, 0] : Fin 2 → ℝ) ∈ K_tri ∩ {x | x 1 = 0} ∧
      (![-δ, δ] : Fin 2 → ℝ) ∈ L_tri δ ∩ {y | y 1 = δ} ∧
      (![1 - δ - 4 * δ / (1 + 4 * δ), δ] : Fin 2 → ℝ) ∈ L_tri δ ∩ {y | y 1 = δ} ∧
      (∀ y ∈ L_tri δ ∩ {y | y 1 = δ},
        -δ ≤ y 0 ∧ y 0 ≤ 1 - δ - 4 * δ / (1 + 4 * δ) ∧
        δ * (1 + 4 / (1 + 4 * δ)) ≤ dist (![1, 0] : Fin 2 → ℝ) y) ∧
      dist (![1, 0] : Fin 2 → ℝ) (![1 - δ - 4 * δ / (1 + 4 * δ), δ] : Fin 2 → ℝ) =
        δ * (1 + 4 / (1 + 4 * δ))) := by
  have h14δ : 0 < 1 + 4 * δ := by linarith
  have h_bary_abs : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      |u + v - w| ≤ 1 := by
    intro u v w hu hv hw hsum
    rw [abs_le]
    constructor <;> linarith
  -- (1) Hausdorff distance = δ
  have hKL : ∀ x ∈ K_tri, ∃ y ∈ L_tri δ, dist x y ≤ δ := by
    rintro x ⟨u, v, w, hu, hv, hw, hsum, hx0, hx1⟩
    let y : Fin 2 → ℝ := ![w - δ, (v - u) / 2 + δ * (u + v - w)]
    refine ⟨y, ⟨u, v, w, hu, hv, hw, hsum, rfl, rfl⟩, ?_⟩
    apply pair_dist_le_of_abs (le_of_lt hδ0)
    · simp only [y, Matrix.cons_val_zero, hx0]
      rw [show w - (w - δ) = δ by ring, abs_of_pos hδ0]
    · simp only [y, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, hx1]
      rw [show (v - u) / 2 - ((v - u) / 2 + δ * (u + v - w)) = -(δ * (u + v - w)) by ring,
        abs_neg, abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right (le_of_lt hδ0) (h_bary_abs u v w hu hv hw hsum)
  have hLK : ∀ y ∈ L_tri δ, ∃ x ∈ K_tri, dist y x ≤ δ := by
    rintro y ⟨u, v, w, hu, hv, hw, hsum, hy0, hy1⟩
    let x : Fin 2 → ℝ := ![w, (v - u) / 2]
    refine ⟨x, ⟨u, v, w, hu, hv, hw, hsum, rfl, rfl⟩, ?_⟩
    apply pair_dist_le_of_abs (le_of_lt hδ0)
    · simp only [x, Matrix.cons_val_zero, hy0]
      rw [show w - δ - w = -δ by ring, abs_neg, abs_of_pos hδ0]
    · simp only [x, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, hy1]
      rw [show (v - u) / 2 + δ * (u + v - w) - (v - u) / 2 = δ * (u + v - w) by ring,
        abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right (le_of_lt hδ0) (h_bary_abs u v w hu hv hw hsum)
  have hp1_mem : (![1, 0] : Fin 2 → ℝ) ∈ K_tri :=
    ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, rfl, by norm_num⟩
  have hp1_dist : ∀ y ∈ L_tri δ, δ ≤ dist (![1, 0] : Fin 2 → ℝ) y := by
    rintro y ⟨u, v, w, hu, hv, hw, hsum, hy0, _⟩
    have hw1 : w ≤ 1 := by linarith
    have h0 : δ ≤ |(![1, 0] : Fin 2 → ℝ) 0 - y 0| := by
      simp only [Matrix.cons_val_zero, hy0]
      have hge : δ ≤ 1 - (w - δ) := by linarith
      exact le_trans hge (le_abs_self _)
    exact le_trans h0 (abs_coord0_le_dist _ _)
  -- (2) Coordinate-1 extrema
  have hK_ext : ∀ x ∈ K_tri, -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 := by
    rintro x ⟨u, v, w, hu, hv, hw, hsum, _, hx1⟩
    rw [hx1]
    constructor <;> linarith
  have hK_bot : (![0, -(1 / 2)] : Fin 2 → ℝ) ∈ K_tri :=
    ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, rfl, by norm_num⟩
  have hK_top : (![0, 1 / 2] : Fin 2 → ℝ) ∈ K_tri :=
    ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, rfl, by norm_num⟩
  have hL_ext : ∀ y ∈ L_tri δ, -(1 / 2) + δ ≤ y 1 ∧ y 1 ≤ 1 / 2 + δ := by
    rintro y ⟨u, v, w, hu, hv, hw, hsum, _, hy1⟩
    rw [hy1]
    have h_low : -(1 / 2) + δ ≤ (v - u) / 2 + δ * (u + v - w) := by
      have : (v - u) / 2 + δ * (u + v - w) - (-(1 / 2) + δ) =
          v + w * (1 / 2 - 2 * δ) := by
        have hu' : u = 1 - v - w := by linarith
        rw [hu']; ring
      nlinarith
    have h_high : (v - u) / 2 + δ * (u + v - w) ≤ 1 / 2 + δ := by
      have : (1 / 2 + δ) - ((v - u) / 2 + δ * (u + v - w)) =
          u + w * (1 / 2 + 2 * δ) := by
        have hv' : v = 1 - u - w := by linarith
        rw [hv']; ring
      nlinarith
    exact ⟨h_low, h_high⟩
  have hL_bot : (![-δ, -(1 / 2) + δ] : Fin 2 → ℝ) ∈ L_tri δ :=
    ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp, by norm_num⟩
  have hL_top : (![-δ, 1 / 2 + δ] : Fin 2 → ℝ) ∈ L_tri δ :=
    ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp, by norm_num⟩
  -- (3) Central sections and factor-5 lower bound
  have hp1_sec : (![1, 0] : Fin 2 → ℝ) ∈ K_tri ∩ {x | x 1 = 0} :=
    ⟨hp1_mem, by simp⟩
  have hL_sec_left : (![-δ, δ] : Fin 2 → ℝ) ∈ L_tri δ ∩ {y | y 1 = δ} := by
    refine ⟨⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_, ?_⟩, by simp⟩
    · simp
    · simp; ring
  have hL_sec_right : (![1 - δ - 4 * δ / (1 + 4 * δ), δ] : Fin 2 → ℝ) ∈
      L_tri δ ∩ {y | y 1 = δ} := by
    let w : ℝ := 1 / (1 + 4 * δ)
    let v : ℝ := 4 * δ / (1 + 4 * δ)
    refine ⟨⟨0, v, w, le_rfl, by positivity, by positivity, ?_, ?_, ?_⟩, by simp⟩
    · dsimp [v, w]; field_simp; ring
    · simp only [Matrix.cons_val_zero]; dsimp [w]; field_simp; ring
    · simp only [Matrix.cons_val_one]; dsimp [v, w]; field_simp; ring
  have hL_sec_bounds : ∀ y ∈ L_tri δ ∩ {y | y 1 = δ},
      -δ ≤ y 0 ∧ y 0 ≤ 1 - δ - 4 * δ / (1 + 4 * δ) ∧
      δ * (1 + 4 / (1 + 4 * δ)) ≤ dist (![1, 0] : Fin 2 → ℝ) y := by
    rintro y ⟨⟨u, v, w, hu, hv, hw, hsum, hy0, hy1⟩, hy_sec⟩
    have hy1_eq : (v - u) / 2 + δ * (u + v - w) = δ := by
      rw [← hy1]; exact hy_sec
    -- Since u + v + w = 1, u + v - w = 1 - 2*w, so (v - u)/2 + δ*(1 - 2w) = δ => v - u = 4*δ*w.
    have hvu : v - u = 4 * δ * w := by linear_combination 2 * hy1_eq - 2 * δ * hsum
    have hw_ub : w * (1 + 4 * δ) ≤ 1 := by linarith
    have hy0_lb : -δ ≤ y 0 := by rw [hy0]; linarith
    have hy0_ub : y 0 ≤ 1 - δ - 4 * δ / (1 + 4 * δ) := by
      have hw_div : w ≤ 1 / (1 + 4 * δ) := (le_div_iff₀ h14δ).mpr hw_ub
      have heq : 1 - δ - 4 * δ / (1 + 4 * δ) = 1 / (1 + 4 * δ) - δ := by
        field_simp; ring
      rw [hy0, heq]
      linarith
    have hdist : δ * (1 + 4 / (1 + 4 * δ)) ≤ dist (![1, 0] : Fin 2 → ℝ) y := by
      have h0 : δ * (1 + 4 / (1 + 4 * δ)) ≤ |(![1, 0] : Fin 2 → ℝ) 0 - y 0| := by
        simp only [Matrix.cons_val_zero]
        have heq : 1 - (1 - δ - 4 * δ / (1 + 4 * δ)) = δ * (1 + 4 / (1 + 4 * δ)) := by
          field_simp; ring
        have hle : 1 - (1 - δ - 4 * δ / (1 + 4 * δ)) ≤ 1 - y 0 := by linarith
        rw [heq] at hle
        exact le_trans hle (le_abs_self _)
      exact le_trans h0 (abs_coord0_le_dist _ _)
    exact ⟨hy0_lb, hy0_ub, hdist⟩
  have hL_sec_attained :
      dist (![1, 0] : Fin 2 → ℝ) (![1 - δ - 4 * δ / (1 + 4 * δ), δ] : Fin 2 → ℝ) =
        δ * (1 + 4 / (1 + 4 * δ)) := by
    apply le_antisymm
    · apply pair_dist_le_of_abs (by positivity)
      · simp only [Matrix.cons_val_zero]
        rw [show 1 - (1 - δ - 4 * δ / (1 + 4 * δ)) = δ * (1 + 4 / (1 + 4 * δ)) by
          field_simp; ring]
        exact le_of_eq (abs_of_nonneg (by positivity))
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, zero_sub, abs_neg,
          abs_of_pos hδ0]
        have hpos : 0 ≤ 4 * δ / (1 + 4 * δ) := by positivity
        nlinarith [show δ * (1 + 4 / (1 + 4 * δ)) = δ + 4 * δ / (1 + 4 * δ) by
          field_simp; ring]
    · exact (hL_sec_bounds _ hL_sec_right).2.2
  exact ⟨⟨hKL, hLK, hp1_mem, hp1_dist⟩,
    ⟨hK_ext, hK_bot, hK_top, hL_ext, hL_bot, hL_top⟩,
    ⟨hp1_sec, hL_sec_left, hL_sec_right, hL_sec_bounds, hL_sec_attained⟩⟩

end FactorFiveObstruction

end DefinableSelector.Obstructions
