import DefinableSelector.FlagSWExist
import DefinableSelector.PolyBounds

/-!
# Levels with a polynomial step constant

`FlagSWExist.level_exists` chooses `κ` small for the tilt conditions only. `level_exists_poly`
chooses it after the base depth `β` is fixed, so that also

* `κ · Z(k + n) ≤ β` (the depth ratio of `PolyBounds.stepConst_le`), and
* `κ ≤ B` for a prescribed cap `B > 0` (used to make the thin-gap factors `γ = κ/(4(n+1))`
  nonincreasing along the positions of the level selector).

`LevelPoly` records these facts together with the parameter identities `η = κ/(16 (k+n) Θ)`,
`κ_d = κ` and `β ≤ 1` that `level_exists` produces, and `stepConst_le_poly` is the resulting bound
`stepConst ≤ (1 + 1/(k+n)) C + 10 G(k+n)²` for the level.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector
namespace LevelPoly

open EuclideanGeometry GaussianSteiner FlagChain FlagSWExist FlagNonvacuity GapSelectorParams
  GapSelectorTheorem GapRecursion PolyBounds GapSelectorDesign

/-- The extra facts of a level chosen by `level_exists_poly`. -/
structure LevelPolyOK {k n : ℕ} (V : LevelData k n) (B : ℝ) : Prop where
  η : V.η = V.κ * (1 / (16 * ((k + n : ℕ) : ℝ) * V.Θ))
  κd : V.κd = V.κ
  Z : V.κ * Zof (k + n) ≤ V.β
  cap : 0 < B → V.κ ≤ B
  β1 : V.β ≤ 1
  κq : ∃ q : ℚ, V.κ = q
  βq : ∃ q : ℚ, V.β = q

/-- Rational numbers come arbitrarily close to `0` from above. -/
lemma frequently_rat : ∃ᶠ κ in 𝓝[>] (0 : ℝ), ∃ q : ℚ, (q : ℝ) = κ := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  refine ⟨q, hεU ⟨?_, hq0⟩, q, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
  exact hqε

set_option maxHeartbeats 1000000 in
/-- **One level for a given base fatness and a cap on `κ`**, with `κ Z ≤ β` and with `κ` and `β`
rational. -/
theorem level_exists_poly (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (B : ℝ) :
    ∃ V : LevelData k n, LevelOK V L ∧ LevelPolyOK V B := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set Θ : ℝ := 4 * (L + 1) with hΘ
  set Λ : ℝ := 2 * ((k : ℝ) + 1) * (L + 1) with hΛ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  set βm : ℝ := fDepth (k + n) Λ / (4 * ((k : ℝ) + 1)) with hβm
  have hf := fDepth_pos (show 1 ≤ k + n by omega) hΛ1
  have hβm0 : 0 < βm := by positivity
  have hβm1 : βm ≤ 1 := by
    have h1 := fDepth_le_quarter (show 1 ≤ k + n by omega) hΛ1
    rw [hβm, div_le_one (by positivity)]
    linarith
  obtain ⟨qβ, hqβ0, hqβ⟩ := exists_rat_btwn hβm0
  set β : ℝ := (qβ : ℝ) with hβ
  have hβ0 : 0 < β := hqβ0
  have hβ1 : β ≤ 1 := hqβ.le.trans hβm1
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (n : ℝ) * sF k n κ ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * sF k n κ ^ 2)
      (continuousAt_const.mul ((sF_continuousAt (k := k) (n := n)).pow 2))
      (by simp [sF_zero])
  have hevZ : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ * Zof (k + n) ≤ β :=
    ev_small (f := fun κ => κ * Zof (k + n)) (by fun_prop) (by simpa using hβ0)
  have hevB : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < B → κ ≤ B := by
    by_cases hB : 0 < B
    · exact (ev_small (f := fun κ => κ) continuousAt_id (by simpa using hB)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hB
  obtain ⟨R₀, h₀, ε₀, κ, hκ, hκh, hκg, ⟨⟨hsn, hZκ, hBκ⟩, q, hq⟩, hs1, ⟨D⟩, ⟨Q⟩, Lv⟩ :=
    flagLevel_exists k n hk hΘ1 hβ0 hΛ1 hqβ.le _
      ((hev.and (hevZ.and hevB)).and_frequently frequently_rat)
  exact ⟨⟨R₀, h₀, ε₀, _, 1 / 4, κ, κ, Θ, β, sF k n κ, 1, Λ, D, Q, Lv, hk, hn⟩,
    ⟨hκ, hκh, hκg, rfl, rfl, rfl, rfl, s_nonneg Lv.gap, hs1, hsn, hβ0⟩,
    ⟨rfl, rfl, hZκ, hBκ, hβ1, ⟨q, hq.symm⟩, ⟨qβ, rfl⟩⟩⟩

/-- **The step constant of such a level.** -/
theorem stepConst_le_poly {k n : ℕ} {V : LevelData k n} {L B : ℝ} (hV : LevelOK V L)
    (hP : LevelPolyOK V B) {C : ℝ} (hC : 0 ≤ C) :
    stepConst k n V.η C V.c V.κ V.κd V.Θ V.β V.s ≤
      (1 + 1 / ((k + n : ℕ) : ℝ)) * C + 10 * Gof (k + n) ^ 2 := by
  have hΘ : 1 ≤ V.Θ := V.L.gap.hΘ
  rw [hP.η, hV.c, hP.κd]
  exact stepConst_le V.hk hC hV.κpos hV.κh hV.s0 hV.s1 hΘ hV.β hP.β1 hP.Z

/-- The proximity constant of such a level. -/
theorem proxAT_le_poly {k n : ℕ} {V : LevelData k n} {L B : ℝ} (hV : LevelOK V L)
    (hP : LevelPolyOK V B) :
    proxAT (k + n) k n V.η 1 V.s V.κ V.κd (V.Θ * (V.c * (1 + V.κ))) ≤
      2 * Gof (k + n) ^ 2 * V.κ := by
  have hΘ : 1 ≤ V.Θ := V.L.gap.hΘ
  rw [hP.η, hV.c, hP.κd]
  exact proxAT_le V.hk hV.s0 hV.s1 hV.κpos hV.κh hΘ

end LevelPoly
end DefinableSelector
