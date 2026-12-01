import DefinableSelector.GapRecursion

/-!
# Polynomial bounds on the step constant

`GapRecursion.stepConst k n η C c κ κd Θ β₀ s` is the Lipschitz constant of one design step with a
`C`-Lipschitz tail. With the parameters that `FlagSWExist.level_exists` produces (`c = 1/4`,
`κ_d = κ`, `s ≤ 1`, `η = κ/(16 M Θ)`, `M = k + n`), every quantity entering it is either at most
`G = 10⁷ M⁵` or at most `G κ`, and the only ratio that is not polynomial is `κ/β₀`. If the level
also satisfies `κ Z ≤ β₀` with `Z = 42 G³ M`, then

  `stepConst ≤ (1 + 1/M) C + 10 G²` (`stepConst_le`).

So the tail constant is multiplied by `1 + 1/M` per level and the additive part is polynomial.
-/

open Set Finset

namespace DefinableSelector
namespace PolyBounds

open GaussianSteiner GapFrameLipschitz GapSelectorLipschitz GapSelectorTheorem GapSelectorDesign
  GapRecursion GapFrameBounds

/-- The polynomial unit `G(M) = 10⁷ M⁵`. -/
noncomputable def Gof (M : ℕ) : ℝ := 10 ^ 7 * (M : ℝ) ^ 5

/-- The depth ratio required of a level: `κ · Z(M) ≤ β₀` with `Z(M) = 42 G(M)³ M`. -/
noncomputable def Zof (M : ℕ) : ℝ := 42 * Gof M ^ 3 * M

lemma Gof_one_le {M : ℕ} (hM : 1 ≤ M) : 1 ≤ Gof M := by
  unfold Gof
  have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have := one_le_pow₀ (n := 5) this
  nlinarith

lemma Gof_ge {M : ℕ} (hM : 1 ≤ M) (d : ℕ) (hd : d ≤ 5) : 10 ^ 7 * (M : ℝ) ^ d ≤ Gof M := by
  unfold Gof
  have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have := pow_le_pow_right₀ this hd
  nlinarith

lemma Zof_nonneg (M : ℕ) : 0 ≤ Zof M := by unfold Zof Gof; positivity

/-! ### The arithmetic core -/

set_option maxHeartbeats 1000000 in
/-- **The Case B constant with small depth ratio.** If every frame quantity is at most `G` or
`G κ` and `κ · 21 G³ M ≤ β ≤ 1`, the tail constant is multiplied by at most `1 + 1/M`. -/
theorem lipBT_le {G M cq Cσ α θ W W' D e DS β ε κ : ℝ} (hG : 1 ≤ G) (hM : 1 ≤ M)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hβ : 0 < β) (hβ1 : β ≤ 1) (hCσ : 0 ≤ Cσ)
    (hcq0 : 0 ≤ cq) (hcq : cq ≤ G) (hα0 : 0 ≤ α) (hα : α ≤ G) (hθ0 : 0 ≤ θ) (hθ : θ ≤ G)
    (hW0 : 0 ≤ W) (hW : W ≤ G * κ) (hW'0 : 0 ≤ W') (hW' : W' ≤ G * κ)
    (heD0 : 0 ≤ e * D) (heD : e * D ≤ G * κ) (hDS0 : 0 ≤ DS) (hDS : DS ≤ G * κ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ G * κ) (hZ : κ * (21 * G ^ 3 * M) ≤ β) :
    lipBT cq Cσ 1 α θ W W' D e DS β ε ≤ (1 + 1 / M) * Cσ + 5 * G ^ 2 := by
  have hG0 : 0 < G := by linarith
  have hM0 : 0 < M := by linarith
  set t := G ^ 3 * κ / β with ht_def
  have ht : t ≤ 1 / (21 * M) := by
    rw [ht_def, div_le_div_iff₀ hβ (by positivity)]
    nlinarith
  have ht0 : 0 ≤ t := by positivity
  have hG2t : G ^ 2 * κ ≤ t := by
    rw [ht_def, le_div_iff₀ hβ]
    have h1 : G ^ 2 * κ * β ≤ G ^ 2 * κ * 1 := mul_le_mul_of_nonneg_left hβ1 (by positivity)
    have h2 : G ^ 2 * κ * 1 ≤ G ^ 3 * κ := by
      have : G ^ 2 * 1 ≤ G ^ 2 * G := mul_le_mul_of_nonneg_left hG (by positivity)
      nlinarith
    linarith
  have hG2κ : G ^ 2 * κ ≤ G ^ 2 / 2 := by nlinarith
  have hGκ : G * κ ≤ G / 2 := by nlinarith
  have hGG : G ≤ G ^ 2 := by nlinarith
  -- the base point constant
  set Cb := cbB cq α θ 1 W D e with hCb_def
  have hCb : Cb ≤ 4 * G ^ 2 := by
    rw [hCb_def]; unfold cbB
    have h1 : cq * ((α + 1) * 1) ≤ G * (G + 1) := by
      rw [mul_one]; exact mul_le_mul hcq (by linarith) (by linarith) hG0.le
    have h2 : θ * (W + e * D) ≤ G * (2 * (G * κ)) :=
      mul_le_mul hθ (by linarith) (by linarith) hG0.le
    nlinarith
  have hCb0 : 0 ≤ Cb := by rw [hCb_def]; unfold cbB; positivity
  have hθDS : θ * DS ≤ G ^ 2 * κ := by
    have := mul_le_mul hθ hDS hDS0 hG0.le; nlinarith
  have hθDS0 : 0 ≤ θ * DS := mul_nonneg hθ0 hDS0
  -- the first slice distance
  set d1 := d1B θ 1 DS W' β Cb with hd1_def
  have hd1 : d1 ≤ 1 + 7 * t := by
    rw [hd1_def]; unfold d1B
    have hX : Cb + 1 + θ * DS ≤ 6 * G ^ 2 := by nlinarith
    have hY : (Cb + 1 + θ * DS) * W' / β ≤ 6 * t := by
      rw [ht_def]
      have h1 : (Cb + 1 + θ * DS) * W' ≤ 6 * G ^ 2 * (G * κ) :=
        mul_le_mul hX hW' hW'0 (by positivity)
      calc (Cb + 1 + θ * DS) * W' / β ≤ 6 * G ^ 2 * (G * κ) / β :=
            div_le_div_of_nonneg_right h1 hβ.le
        _ = 6 * (G ^ 3 * κ / β) := by ring
    linarith
  have hd10 : 0 ≤ d1 := by rw [hd1_def]; unfold d1B; positivity
  have hd1' : d1 ≤ 2 := by
    have : 7 * t ≤ 1 := by
      have h21 : 1 / (21 * M) ≤ 1 / 21 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    linarith
  -- the second slice distance
  have hd2 : d2E θ DS W β Cb d1 ε ≤ 1 + 14 * t := by
    unfold d2E
    have hA : ε * (d1 + Cb) ≤ 6 * t := by
      have h1 : ε * (d1 + Cb) ≤ G * κ * (2 + 4 * G ^ 2) :=
        mul_le_mul hε (by linarith) (by linarith) (by positivity)
      have h2 : G * κ * (2 + 4 * G ^ 2) ≤ 6 * (G ^ 3 * κ) := by
        have : G * κ * 2 ≤ G ^ 3 * κ * 2 := by
          have : G ≤ G ^ 3 := by nlinarith
          nlinarith
        nlinarith
      have h3 : G ^ 3 * κ ≤ t := by
        rw [ht_def, le_div_iff₀ hβ]
        have := mul_le_mul_of_nonneg_left hβ1 (show 0 ≤ G ^ 3 * κ by positivity)
        linarith
      linarith
    have hX : 1 + θ * DS + ε * d1 + Cb ≤ 7 * G ^ 2 := by
      have : ε * d1 ≤ G * κ * 2 := mul_le_mul hε hd1' hd10 (by positivity)
      nlinarith
    have hY : (1 + θ * DS + ε * d1 + Cb) * W / β ≤ 7 * t := by
      rw [ht_def]
      have h0 : 0 ≤ 1 + θ * DS + ε * d1 + Cb := by positivity
      have h1 : (1 + θ * DS + ε * d1 + Cb) * W ≤ 7 * G ^ 2 * (G * κ) :=
        mul_le_mul hX hW hW0 (by positivity)
      calc (1 + θ * DS + ε * d1 + Cb) * W / β ≤ 7 * G ^ 2 * (G * κ) / β :=
            div_le_div_of_nonneg_right h1 hβ.le
        _ = 7 * (G ^ 3 * κ / β) := by ring
    linarith
  have hmax : max d1 (d2E θ DS W β Cb d1 ε) ≤ 1 + 1 / M := by
    have h14 : 14 * t ≤ 1 / M := by
      have : 14 * (1 / (21 * M)) ≤ 1 / M := by
        rw [show 14 * (1 / (21 * M)) = (2 / 3) * (1 / M) by field_simp; ring]
        have : 0 ≤ 1 / M := by positivity
        linarith
      linarith
    exact max_le (by linarith) (by linarith)
  have hmaxC := mul_le_mul_of_nonneg_left hmax hCσ
  have e1 : lipBT cq Cσ 1 α θ W W' D e DS β ε =
      Cb + θ * (1 * DS) + Cσ * max d1 (d2E θ DS W β Cb d1 ε) := by
    rw [hCb_def, hd1_def]; rfl
  rw [e1]
  have : θ * (1 * DS) ≤ G ^ 2 := by rw [one_mul]; linarith
  nlinarith

/-! ### The frame quantities -/

section Frame

variable {k n : ℕ}

lemma cast_le_M (k n : ℕ) : (k : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k n

lemma castn_le_M (k n : ℕ) : (n : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n k

lemma M_one_le (hk : 1 ≤ k) : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n)

/-- `c₁ = 16k√(26(n+4)³)√2 ≤ 20800 M³`. -/
lemma c1F_le (hk : 1 ≤ k) : c1F k n ≤ 20800 * ((k + n : ℕ) : ℝ) ^ 3 := by
  unfold c1F
  have hM := M_one_le (n := n) hk
  have hkM := cast_le_M k n
  have hnM := castn_le_M k n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) ≤ 26 * ((n : ℝ) + 4) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 26 * ((n : ℝ) + 4) ^ 3 * 1 ≤ 26 * ((n : ℝ) + 4) ^ 3 * (26 * ((n : ℝ) + 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h3 : Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2 ≤ 26 * ((n : ℝ) + 4) ^ 2 * 2 :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have h4 : ((n : ℝ) + 4) ^ 2 ≤ 25 * ((k + n : ℕ) : ℝ) ^ 2 := by nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc 16 * (k : ℝ) * (Real.sqrt (26 * ((n : ℝ) + 4) ^ 3) * Real.sqrt 2)
      ≤ 16 * (k : ℝ) * (26 * ((n : ℝ) + 4) ^ 2 * 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 832 * (k : ℝ) * ((n : ℝ) + 4) ^ 2 := by ring
    _ ≤ 832 * ((k + n : ℕ) : ℝ) * (25 * ((k + n : ℕ) : ℝ) ^ 2) := by
        apply mul_le_mul (by linarith) h4 (by positivity) (by positivity)
    _ = 20800 * ((k + n : ℕ) : ℝ) ^ 3 := by ring

/-- `24 k √(n+2) ≤ 72 M²`. -/
lemma tilt_le (hk : 1 ≤ k) : 24 * (k : ℝ) * Real.sqrt (n + 2) ≤ 72 * ((k + n : ℕ) : ℝ) ^ 2 := by
  have hM := M_one_le (n := n) hk
  have hkM := cast_le_M k n
  have hnM := castn_le_M k n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h2 : Real.sqrt ((n : ℝ) + 2) ≤ 3 * ((k + n : ℕ) : ℝ) := by linarith
  calc 24 * (k : ℝ) * Real.sqrt (n + 2) ≤ 24 * ((k + n : ℕ) : ℝ) * (3 * ((k + n : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by positivity)
    _ = 72 * ((k + n : ℕ) : ℝ) ^ 2 := by ring

lemma accA_le_one {s r κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) : accA s r 1 κ ≤ 5 * r := by
  unfold accA
  have h1 : (1 + s) * r ≤ 2 * r := by nlinarith
  have h2 : 1 + 2 * s * (1 + s) ≤ 5 := by nlinarith
  have hrκ : r * κ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left hκ1 hr
  have h3 : (1 + 2 * s * (1 + s)) * (r / (2 * 1)) * (2 * κ) ≤ 5 * (r * (1 / 2)) := by
    calc (1 + 2 * s * (1 + s)) * (r / (2 * 1)) * (2 * κ) = (1 + 2 * s * (1 + s)) * (r * κ) := by
          ring
      _ ≤ 5 * (r * (1 / 2)) := mul_le_mul h2 hrκ (by positivity) (by norm_num)
  linarith

lemma accA_le_two {s r κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hr : 0 ≤ r) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) : accA s r (1 - κ) (2 * κ) ≤ 12 * r := by
  unfold accA
  have h1κ : 1 / 2 ≤ 1 - κ := by linarith
  have h1 : (1 + s) * r ≤ 2 * r := by nlinarith
  have h2 : 1 + 2 * s * (1 + s) ≤ 5 := by nlinarith
  have h4 : r / (2 * (1 - κ)) ≤ r := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h3 : (1 + 2 * s * (1 + s)) * (r / (2 * (1 - κ))) * (2 * (2 * κ)) ≤ 5 * r * 2 := by
    apply mul_le_mul (mul_le_mul h2 h4 (by positivity) (by norm_num)) (by linarith)
      (by positivity) (by positivity)
  linarith

/-- `M^a ≤ M^b` for `a ≤ b`, `M = k + n ≥ 1`. -/
lemma M_pow_le (hk : 1 ≤ k) {a b : ℕ} (hab : a ≤ b) :
    ((k + n : ℕ) : ℝ) ^ a ≤ ((k + n : ℕ) : ℝ) ^ b := pow_le_pow_right₀ (M_one_le hk) hab

lemma r1F_le (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) :
    r1F k n (1 / 4) κ κ ≤ 73 * ((k + n : ℕ) : ℝ) ^ 2 * κ := by
  unfold r1F
  have h1 := mul_le_mul_of_nonneg_right (tilt_le (n := n) hk) hκ
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  have h2 : κ * (1 / 4 * (1 + κ)) / 200 ≤ κ := by nlinarith
  have h3 : κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * κ := by nlinarith
  linarith

lemma r2F_le (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) :
    r2F k n (1 / 4) κ κ ≤ 145 * ((k + n : ℕ) : ℝ) ^ 2 * κ := by
  unfold r2F
  have h1 := mul_le_mul_of_nonneg_right (tilt_le (n := n) hk) (show 0 ≤ 2 * κ by linarith)
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  have h2 : κ * (1 / 4 * (1 + 2 * κ)) / 200 ≤ κ := by nlinarith
  have h3 : κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * κ := by nlinarith
  linarith

lemma r1F_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ r1F k n (1 / 4) κ κ := by unfold r1F; positivity

lemma r2F_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ r2F k n (1 / 4) κ κ := by unfold r2F; positivity

/-- `c₁ ≤ 20800 M⁵` and `c₁ M² ≤ 20800 M⁵`. -/
lemma c1F_le5 (hk : 1 ≤ k) :
    c1F k n ≤ 20800 * ((k + n : ℕ) : ℝ) ^ 5 ∧
      c1F k n * ((k + n : ℕ) : ℝ) ^ 2 ≤ 20800 * ((k + n : ℕ) : ℝ) ^ 5 := by
  have hc := c1F_le (n := n) hk
  have h35 := M_pow_le (n := n) hk (show 3 ≤ 5 by norm_num)
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((k + n : ℕ) : ℝ) ^ 2 by positivity)
  calc c1F k n * ((k + n : ℕ) : ℝ) ^ 2 ≤ 20800 * ((k + n : ℕ) : ℝ) ^ 3 * ((k + n : ℕ) : ℝ) ^ 2 :=
        this
    _ = 20800 * ((k + n : ℕ) : ℝ) ^ 5 := by ring

lemma thetaF_le_G (hk : 1 ≤ k) {s κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) : thetaF s (r1F k n (1 / 4) κ κ) 1 (c1F k n) ≤ Gof (k + n) := by
  obtain ⟨hc5, hcM⟩ := c1F_le5 (n := n) hk
  have hc0 : 0 ≤ c1F k n := by unfold c1F; positivity
  have hr := r1F_le (n := n) hk hκ hκ1
  have hr0 := r1F_nonneg (k := k) (n := n) hκ
  have hM2κ : ((k + n : ℕ) : ℝ) ^ 2 * κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * (1 / 2) :=
    mul_le_mul_of_nonneg_left hκ1 (by positivity)
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  unfold thetaF Gof
  simp only [mul_one]
  have h2 : 1 + 2 * s * (1 + s) ≤ 5 := by nlinarith
  have h3 : 1 + r1F k n (1 / 4) κ κ / 2 ≤ 20 * ((k + n : ℕ) : ℝ) ^ 2 := by linarith
  have h4 : (1 + s) * (c1F k n / 2) ≤ c1F k n := by nlinarith
  have h5 : (1 + 2 * s * (1 + s)) * (c1F k n / 2) * (1 + r1F k n (1 / 4) κ κ / 2) ≤
      5 * (c1F k n / 2) * (20 * ((k + n : ℕ) : ℝ) ^ 2) :=
    mul_le_mul (mul_le_mul h2 le_rfl (by positivity) (by norm_num)) h3
      (by linarith) (by positivity)
  have e : 5 * (c1F k n / 2) * (20 * ((k + n : ℕ) : ℝ) ^ 2) =
      50 * (c1F k n * ((k + n : ℕ) : ℝ) ^ 2) := by ring
  linarith

lemma alphaF_le_G (hk : 1 ≤ k) {s κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) : alphaF s (r1F k n (1 / 4) κ κ) 1 κ (c1F k n) ≤ Gof (k + n) := by
  obtain ⟨hc5, hcM⟩ := c1F_le5 (n := n) hk
  have hc0 : 0 ≤ c1F k n := by unfold c1F; positivity
  have hr := r1F_le (n := n) hk hκ hκ1
  have hr0 := r1F_nonneg (k := k) (n := n) hκ
  have hM2κ : ((k + n : ℕ) : ℝ) ^ 2 * κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * (1 / 2) :=
    mul_le_mul_of_nonneg_left hκ1 (by positivity)
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  unfold alphaF Gof
  simp only [mul_one]
  have h2 : 1 + 2 * s * (1 + s) ≤ 5 := by nlinarith
  have h3 : 2 * κ + r1F k n (1 / 4) κ κ ≤ 38 * ((k + n : ℕ) : ℝ) ^ 2 := by linarith
  have h4 : (1 + s) * c1F k n ≤ 2 * c1F k n := by nlinarith
  have h5 : (1 + 2 * s * (1 + s)) * (c1F k n / 2) * (2 * κ + r1F k n (1 / 4) κ κ) ≤
      5 * (c1F k n / 2) * (38 * ((k + n : ℕ) : ℝ) ^ 2) :=
    mul_le_mul (mul_le_mul h2 le_rfl (by positivity) (by norm_num)) h3
      (add_nonneg (by linarith) hr0) (by positivity)
  have e : 5 * (c1F k n / 2) * (38 * ((k + n : ℕ) : ℝ) ^ 2) =
      95 * (c1F k n * ((k + n : ℕ) : ℝ) ^ 2) := by ring
  linarith

lemma G_ge_M2 (hk : 1 ≤ k) : 10 ^ 7 * ((k + n : ℕ) : ℝ) ^ 2 ≤ Gof (k + n) :=
  Gof_ge (by omega) 2 (by norm_num)

lemma W_le_G (hk : 1 ≤ k) {s κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) : 2 * κ + accA s (r1F k n (1 / 4) κ κ) 1 κ ≤ Gof (k + n) * κ := by
  have hr := r1F_le (n := n) hk hκ hκ1
  have ha := accA_le_one hs0 hs1 (r1F_nonneg (k := k) (n := n) hκ) hκ hκ1
  have hG := mul_le_mul_of_nonneg_right (G_ge_M2 (n := n) hk) hκ
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  have : κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * κ := by nlinarith
  nlinarith

lemma W'_le_G (hk : 1 ≤ k) {s κ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 2) :
    2 * (2 * κ) + accA s (r2F k n (1 / 4) κ κ) (1 - κ) (2 * κ) ≤ Gof (k + n) * κ := by
  have hr := r2F_le (n := n) hk hκ hκ1
  have ha := accA_le_two hs0 hs1 (r2F_nonneg (k := k) (n := n) hκ) hκ hκ1
  have hG := mul_le_mul_of_nonneg_right (G_ge_M2 (n := n) hk) hκ
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ (M_one_le hk)
  have : κ ≤ ((k + n : ℕ) : ℝ) ^ 2 * κ := by nlinarith
  nlinarith

lemma steinerConst_le_M (hk : 1 ≤ k) : steinerConst (k + n) ≤ ((k + n : ℕ) : ℝ) := by
  have h1 := steinerConst_le_sqrt (k + n)
  have hM := M_one_le (n := n) hk
  have h2 : Real.sqrt ((k + n : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

lemma cq_le_G (hk : 1 ≤ k) {κ Θ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hΘ : 1 ≤ Θ) :
    steinerConst (k + n) + ((k + n : ℕ) : ℝ) * (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) ≤
      Gof (k + n) := by
  have hM := M_one_le (n := n) hk
  have h1 := steinerConst_le_M (n := n) hk
  have e : ((k + n : ℕ) : ℝ) * (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) = κ / (16 * Θ) := by
    field_simp; ring
  have h2 : κ / (16 * Θ) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hG := G_ge_M2 (n := n) hk
  have hM2 : ((k + n : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [e]; nlinarith

lemma eD_eq {κ Θ : ℝ} (hM : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ)) (hΘ : 1 ≤ Θ) :
    2 * ((k + n : ℕ) : ℝ) * (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) *
      (2 * Θ * (1 / 4 * (1 + κ))) = κ * (1 + κ) / 16 := by
  have hM0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by linarith
  have : (0 : ℝ) < Θ := by linarith
  generalize ((k + n : ℕ) : ℝ) = M at hM0 ⊢
  field_simp; ring

set_option maxHeartbeats 1000000 in
/-- The Case A proximity constant is `O(G² κ)`. -/
lemma proxAT_le (hk : 1 ≤ k) {s κ Θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 2) (hΘ : 1 ≤ Θ) :
    proxAT (k + n) k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) 1 s κ κ (Θ * (1 / 4 * (1 + κ))) ≤
      2 * Gof (k + n) ^ 2 * κ := by
  have hM := M_one_le (n := n) hk
  unfold proxAT proxBT
  have e1 : 2 * ((k + n : ℕ) : ℝ) * (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) *
      (2 * (Θ * (1 / 4 * (1 + κ)))) = κ * (1 + κ) / 16 := by
    have hM0 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by linarith
    have : (0 : ℝ) < Θ := by linarith
    generalize ((k + n : ℕ) : ℝ) = M at hM0 ⊢
    field_simp; ring
  rw [e1]
  have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ hM
  have hrb : 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κ / 200 ≤ 73 * ((k + n : ℕ) : ℝ) ^ 2 * κ := by
    have h1 := mul_le_mul_of_nonneg_right (tilt_le (n := n) hk) hκ.le
    have h2 : κ / 200 ≤ ((k + n : ℕ) : ℝ) ^ 2 * κ := by nlinarith
    linarith
  generalize hr : 24 * (k : ℝ) * Real.sqrt (n + 2) * κ + κ / 200 = r at hrb ⊢
  have hr0 : 0 ≤ r := by
    rw [← hr]; have : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) := by positivity
    positivity
  have hacc := accA_le_one hs0 hs1 hr0 hκ.le hκ1
  have hacc0 := accA_nonneg hs0 hr0 one_pos hκ.le
  have hA : accA s r 1 κ ≤ 365 * ((k + n : ℕ) : ℝ) ^ 2 * κ := by linarith
  have hcm := steinerConst_le_M (n := n) hk
  have hcm0 := steinerConst_nonneg (k + n)
  have hB : (steinerConst (k + n) + 1) * accA s r 1 κ ≤
      (((k + n : ℕ) : ℝ) + 1) * (365 * ((k + n : ℕ) : ℝ) ^ 2 * κ) :=
    mul_le_mul (by linarith) hA hacc0 (by linarith)
  have hC1 : steinerConst (k + n) * κ ≤ ((k + n : ℕ) : ℝ) * κ :=
    mul_le_mul_of_nonneg_right hcm hκ.le
  -- everything is at most `10⁴ M⁵ κ ≤ G κ ≤ G² κ`
  have hM3 : ((k + n : ℕ) : ℝ) ^ 3 ≤ ((k + n : ℕ) : ℝ) ^ 5 := M_pow_le hk (by norm_num)
  have hM25 : ((k + n : ℕ) : ℝ) ^ 2 ≤ ((k + n : ℕ) : ℝ) ^ 5 := M_pow_le hk (by norm_num)
  have hM15 : ((k + n : ℕ) : ℝ) ^ 1 ≤ ((k + n : ℕ) : ℝ) ^ 5 := M_pow_le hk (by norm_num)
  have hG := Gof_ge (M := k + n) (by omega) 5 le_rfl
  have hG1 := Gof_one_le (M := k + n) (by omega)
  have hGG : Gof (k + n) ≤ Gof (k + n) ^ 2 := by nlinarith
  have hexp : (((k + n : ℕ) : ℝ) + 1) * (365 * ((k + n : ℕ) : ℝ) ^ 2 * κ) =
      365 * (((k + n : ℕ) : ℝ) ^ 3 * κ) + 365 * (((k + n : ℕ) : ℝ) ^ 2 * κ) := by ring
  have k3 : ((k + n : ℕ) : ℝ) ^ 3 * κ ≤ ((k + n : ℕ) : ℝ) ^ 5 * κ :=
    mul_le_mul_of_nonneg_right hM3 hκ.le
  have k2 : ((k + n : ℕ) : ℝ) ^ 2 * κ ≤ ((k + n : ℕ) : ℝ) ^ 5 * κ :=
    mul_le_mul_of_nonneg_right hM25 hκ.le
  have k1 : ((k + n : ℕ) : ℝ) * κ ≤ ((k + n : ℕ) : ℝ) ^ 5 * κ := by
    have := mul_le_mul_of_nonneg_right hM15 hκ.le; simpa using this
  have k0 : κ ≤ ((k + n : ℕ) : ℝ) ^ 5 * κ := by
    have : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 5 := one_le_pow₀ hM
    nlinarith
  have kG : 10 ^ 7 * ((k + n : ℕ) : ℝ) ^ 5 * κ ≤ Gof (k + n) ^ 2 * κ :=
    mul_le_mul_of_nonneg_right (hG.trans hGG) hκ.le
  have hκκ : κ * (1 + κ) / 16 ≤ κ := by nlinarith
  have hs2 : 1 * ((1 + s) * (2 * κ)) ≤ 4 * κ := by nlinarith
  linarith

end Frame

/-! ### The step constant -/

set_option maxHeartbeats 1000000 in
/-- **The step constant is affine in the tail constant with slope `1 + 1/M`.** For the
parameters of `level_exists` and a level with `κ Z(M) ≤ β₀ ≤ 1`:
`stepConst ≤ (1 + 1/M) C + 10 G(M)²`, `M = k + n`. -/
theorem stepConst_le {k n : ℕ} (hk : 1 ≤ k) {C κ Θ β₀ s : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hΘ : 1 ≤ Θ) (hβ₀ : 0 < β₀) (hβ1 : β₀ ≤ 1)
    (hZ : κ * Zof (k + n) ≤ β₀) :
    stepConst k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) C (1 / 4) κ κ Θ β₀ s ≤
      (1 + 1 / ((k + n : ℕ) : ℝ)) * C + 10 * Gof (k + n) ^ 2 := by
  have hM := M_one_le (n := n) hk
  have hG := Gof_one_le (M := k + n) (by omega)
  have hGG : Gof (k + n) ≤ Gof (k + n) ^ 2 := by nlinarith
  have hθ := thetaF_le_G (n := n) hk hs0 hs1 hκ.le hκ1
  have hθ0 : 0 ≤ thetaF s (r1F k n (1 / 4) κ κ) 1 (c1F k n) := by
    have := r1F_nonneg (k := k) (n := n) hκ.le
    have : 0 ≤ c1F k n := by unfold c1F; positivity
    unfold thetaF; positivity
  have hα := alphaF_le_G (n := n) hk hs0 hs1 hκ.le hκ1
  have hα0 : 0 ≤ alphaF s (r1F k n (1 / 4) κ κ) 1 κ (c1F k n) := by
    have := r1F_nonneg (k := k) (n := n) hκ.le
    have : 0 ≤ c1F k n := by unfold c1F; positivity
    unfold alphaF; positivity
  have hW := W_le_G (n := n) hk hs0 hs1 hκ.le hκ1
  have hW' := W'_le_G (n := n) hk hs0 hs1 hκ.le hκ1
  have hW0 : 0 ≤ 2 * κ + accA s (r1F k n (1 / 4) κ κ) 1 κ := by
    have := accA_nonneg hs0 (r1F_nonneg (k := k) (n := n) hκ.le) one_pos hκ.le; positivity
  have hW'0 : 0 ≤ 2 * (2 * κ) + accA s (r2F k n (1 / 4) κ κ) (1 - κ) (2 * κ) := by
    have := accA_nonneg hs0 (r2F_nonneg (k := k) (n := n) hκ.le)
      (show (0 : ℝ) < 1 - κ by linarith) (show (0 : ℝ) ≤ 2 * κ by linarith)
    positivity
  have hcq := cq_le_G (n := n) hk hκ.le hκ1 hΘ
  have hcq0 : 0 ≤ steinerConst (k + n) +
      ((k + n : ℕ) : ℝ) * (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) :=
    add_nonneg (steinerConst_nonneg _) (by have : (0 : ℝ) < Θ := by linarith
                                           positivity)
  have heD := eD_eq (k := k) (n := n) (κ := κ) hM hΘ
  have hGκ : κ ≤ Gof (k + n) * κ := by nlinarith
  have hDS : (1 + s) * (2 * (2 * κ)) ≤ Gof (k + n) * κ := by
    have := mul_le_mul_of_nonneg_right (G_ge_M2 (n := n) hk) hκ.le
    have hM2 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := one_le_pow₀ hM
    nlinarith
  have hε : κ * thetaF s (r1F k n (1 / 4) κ κ) 1 (c1F k n) ≤ Gof (k + n) * κ := by
    rw [mul_comm κ]; exact mul_le_mul_of_nonneg_right hθ hκ.le
  have hβ : 0 < β₀ * (1 - κ) := mul_pos hβ₀ (by linarith)
  have hZ' : κ * (21 * Gof (k + n) ^ 3 * ((k + n : ℕ) : ℝ)) ≤ β₀ * (1 - κ) := by
    have h1 : κ * (42 * Gof (k + n) ^ 3 * ((k + n : ℕ) : ℝ)) ≤ β₀ := hZ
    nlinarith
  have hCB : CBT k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) C 1 (1 / 4) κ κ Θ β₀ s ≤
      (1 + 1 / ((k + n : ℕ) : ℝ)) * C + 5 * Gof (k + n) ^ 2 := by
    unfold CBT
    refine lipBT_le hG hM hκ hκ1 hβ (by nlinarith) hC hcq0 hcq hα0 hα hθ0 hθ hW0 hW hW'0 hW'
      (by rw [heD]; positivity) (by rw [heD]; nlinarith) (by positivity) hDS
      (by positivity) hε hZ'
  have hpx := proxAT_le (n := n) hk hs0 hs1 hκ hκ1 hΘ
  have hpx' : 2 * (proxAT (k + n) k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) 1 s κ κ
      (Θ * (1 / 4 * (1 + κ))) / κ) ≤ 4 * Gof (k + n) ^ 2 := by
    have : proxAT (k + n) k n (κ * (1 / (16 * ((k + n : ℕ) : ℝ) * Θ))) 1 s κ κ
        (Θ * (1 / 4 * (1 + κ))) / κ ≤ 2 * Gof (k + n) ^ 2 := by
      rw [div_le_iff₀ hκ]; exact hpx
    linarith
  have hcM : steinerConst (k + n) ≤ Gof (k + n) := by
    have := steinerConst_le_M (n := n) hk
    have := G_ge_M2 (n := n) hk
    have hM2 : ((k + n : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := by nlinarith
    linarith
  unfold stepConst
  linarith

end PolyBounds
end DefinableSelector
