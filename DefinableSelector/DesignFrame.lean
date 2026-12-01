import DefinableSelector.ConeFrameDesign

/-!
# DefinableSelector.DesignFrame

Frame accuracy for the rational design matrix `N_ν(K, t)` (`ConeFrameDesign.designMatrix`).

* `pert_FF`, `pert_EE2`, `pert_EE`, `pert_EF`, `pert_FE`: a symmetric bilinear perturbation
  `|⟨(M' - M) a, b⟩| ≤ E |a| |b|` moves every block by at most `E`.
* `designFrame_accuracy`: under `FrameHyp`, the small-`σ` condition, `K ⊆ B(0, B)` and the design
  error condition `e_d (1 + B/t) ≤ Z/1000`, the top spectral subspace of `N_ν(K, t)` at threshold
  `λ_max/2` is the graph of a Riccati solution `T` with
  `w_P(T f) ≤ (24 k √(n+2) R_F + t/200) |f|`, and the threshold lies in `[0.474 Z, 0.5685 Z]`.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace DesignFrame

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph ConeFrameAccuracy GaussDesign
  ConeFrameDesign

section Perturb

variable {k n : ℕ}

lemma dot_self_eq {m : ℕ} (u : Fin m → ℝ) : dot u u = eucNormSq u := by
  unfold dot eucNormSq; exact Finset.sum_congr rfl fun i _ => by ring

lemma eucNorm_le_of_dot {m : ℕ} {u : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |dot u x| ≤ c * eucNorm x) : eucNorm u ≤ c := by
  rcases (eucNorm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hc
  · have h1 := (le_abs_self _).trans (h u)
    rw [dot_self_eq, ← eucNorm_sq, sq] at h1
    exact le_of_mul_le_mul_right h1 hpos

lemma eucNorm_zero_append (f : Fin n → ℝ) :
    eucNorm (Fin.append (0 : Fin k → ℝ) f) = eucNorm f := by
  unfold eucNorm; rw [ConeFrame.eucNormSq_append]; simp [eucNormSq]

lemma mul_self_eucNorm {m : ℕ} (x : Fin m → ℝ) : eucNorm x * eucNorm x = eucNormSq x := by
  rw [← eucNorm_sq, sq]

variable {M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {E : ℝ}

lemma pert_FF (hD : ∀ a b, |dot (M' *ᵥ a) b - dot (M *ᵥ a) b| ≤ E * (eucNorm a * eucNorm b))
    (f : Fin n → ℝ) :
    |dot (blkFF M' *ᵥ f) f - dot (blkFF M *ᵥ f) f| ≤ E * eucNormSq f := by
  rw [bridge_FF, bridge_FF]
  have := hD (Fin.append 0 f) (Fin.append 0 f)
  rwa [eucNorm_zero_append, mul_self_eucNorm] at this

lemma pert_EE2 (hD : ∀ a b, |dot (M' *ᵥ a) b - dot (M *ᵥ a) b| ≤ E * (eucNorm a * eucNorm b))
    (v : Fin k → ℝ) :
    |dot (blkEE M' *ᵥ v) v - dot (blkEE M *ᵥ v) v| ≤ E * eucNormSq v := by
  rw [bridge_EE, bridge_EE]
  have := hD (Fin.append v 0) (Fin.append v 0)
  rwa [eucNorm_append_zero, mul_self_eucNorm] at this

lemma pert_EE (hD : ∀ a b, |dot (M' *ᵥ a) b - dot (M *ᵥ a) b| ≤ E * (eucNorm a * eucNorm b))
    (hE : 0 ≤ E) (v : Fin k → ℝ) :
    eucNorm (blkEE M' *ᵥ v - blkEE M *ᵥ v) ≤ E * eucNorm v := by
  refine eucNorm_le_of_dot (mul_nonneg hE (eucNorm_nonneg v)) fun x => ?_
  rw [dot_sub_left, bridge_EE, bridge_EE]
  have := hD (Fin.append v 0) (Fin.append x 0)
  rwa [eucNorm_append_zero, eucNorm_append_zero, ← mul_assoc] at this

lemma pert_EF (hD : ∀ a b, |dot (M' *ᵥ a) b - dot (M *ᵥ a) b| ≤ E * (eucNorm a * eucNorm b))
    (hE : 0 ≤ E) (f : Fin n → ℝ) :
    eucNorm (blkEF M' *ᵥ f - blkEF M *ᵥ f) ≤ E * eucNorm f := by
  refine eucNorm_le_of_dot (mul_nonneg hE (eucNorm_nonneg f)) fun x => ?_
  rw [dot_sub_left, bridge_EF, bridge_EF]
  have := hD (Fin.append 0 f) (Fin.append x 0)
  rwa [eucNorm_zero_append, eucNorm_append_zero, ← mul_assoc] at this

lemma pert_FE (hD : ∀ a b, |dot (M' *ᵥ a) b - dot (M *ᵥ a) b| ≤ E * (eucNorm a * eucNorm b))
    (hE : 0 ≤ E) (v : Fin k → ℝ) :
    eucNorm (blkFE M' *ᵥ v - blkFE M *ᵥ v) ≤ E * eucNorm v := by
  refine eucNorm_le_of_dot (mul_nonneg hE (eucNorm_nonneg v)) fun x => ?_
  rw [dot_sub_left, bridge_FE, bridge_FE]
  have := hD (Fin.append v 0) (Fin.append 0 x)
  rwa [eucNorm_append_zero, eucNorm_zero_append, ← mul_assoc] at this

end Perturb

section Accuracy

variable {k n : ℕ}

/-- The design error constant of `abs_design_sub_le`. -/
noncomputable def designErr (m R : ℕ) (h ε : ℝ) (s : ℕ) (B t : ℝ) : ℝ :=
  (2 * s * B / t * (m * R ^ 2) + 2 * Real.sqrt m * R) * h + ε * (m * R ^ 2) +
    (m : ℝ) * (m + 2) / R ^ 2

lemma designErr_nonneg (m R : ℕ) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (s : ℕ) {B t : ℝ}
    (hB : 0 ≤ B) (ht : 0 < t) : 0 ≤ designErr m R h ε s B t := by
  unfold designErr; positivity

lemma ewid_le_two_B {K : CompactConvex (k + n)} {B : ℝ} (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (x : Fin k → ℝ) : ewid K x ≤ 2 * B * eucNorm x := by
  unfold ewid; rw [cw_eq_width]
  have := IntrinsicWidths.width_le_of_eucNorm_bound K hK (Fin.append x (0 : Fin n → ℝ))
  rwa [eucNorm_append_zero] at this

lemma B_nonneg {K : CompactConvex (k + n)} {B : ℝ} (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B) :
    0 ≤ B := by
  obtain ⟨p, hp⟩ := K.nonempty
  exact (eucNorm_nonneg p).trans (hK p hp)

lemma sqrt_two_le : Real.sqrt 2 ≤ 1415 / 1000 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

set_option maxHeartbeats 2000000 in
/-- **Frame accuracy, parametric form**: when the design error also satisfies
`B E ≤ κ t Z / 1000`, the accuracy term is `κ t / 200` instead of `t / 200`. -/
theorem matFrame_accuracy_kappa {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t B E : ℝ}
    (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hMs : Mᵀ = M) (hE0 : 0 ≤ E)
    (hD : ∀ a b, |dot (M *ᵥ a) b - dot (coneMatrix k K t *ᵥ a) b| ≤
      E * (eucNorm a * eucNorm b))
    (hF : FrameHyp K aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : E * (1 + B / t) ≤ refMass K t / 1000) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hBEκ : B * E ≤ κ * (t * refMass K t) / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid K (T *ᵥ f) ≤ (24 * k * Real.sqrt (n + 2) * RF + κ * t / 200) * eucNorm f) ∧
      blkEF (M) + blkEE (M) * T =
        T * (blkFF (M) + blkFE (M) * T) ∧
      specSub (M) (frameThreshold (M)) = graphSub T ∧
      specProj (M) (frameThreshold (M)) = graphProj T ∧
      474 / 1000 * refMass K t ≤ frameThreshold (M) ∧
      frameThreshold (M) ≤ 5685 / 10000 * refMass K t ∧
      ∃ α βw γ : ℝ, 95 / 100 * refMass K t ≤ α ∧ 0 ≤ βw ∧ βw ≤ 75 / 1000 * refMass K t ∧
        0 ≤ γ ∧ γ * (2 * ρ) ≤ 12 / 1000 * refMass K t ∧
        (∀ f, α * eucNormSq f ≤ dot (blkFF (M) *ᵥ f) f) ∧
        (∀ v, ewid K (blkEE (M) *ᵥ v) ≤ βw * ewid K v) ∧
        (∀ v, eucNorm (blkFE (M) *ᵥ v) ≤ γ * ewid K v) := by
  obtain ⟨W, -, hW⟩ := exists_ewid_le K
  have hρ := hF.hρ
  have ht := hF.ht
  have htρ := hF.htρ
  have hB := B_nonneg hK
  have hZ := refMass_pos K hF.hk ht
  have hG := baseMass_le_four_refMass K hF.hk ht (fun s lam _ hlam => baseMass_dilate K s hlam)
  have hG0 := baseMass_nonneg K t
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hF.hn
  have hτ := hF.hτ
  have hkτ : 0 ≤ (k : ℝ) * (2 * RF / t) := mul_nonneg hk0 hτ
  have hpoly0 : (1 : ℝ) ≤ (n + 2) * (n + 4) := by nlinarith
  have hpoly1 : (n : ℝ) ≤ n * (n + 2) * (n + 4) := by
    have := mul_le_mul_of_nonneg_left hpoly0 (by linarith : (0 : ℝ) ≤ n)
    linarith [show (n : ℝ) * (n + 2) * (n + 4) = n * ((n + 2) * (n + 4)) by ring]
  have hpoly2 : (n : ℝ) + 2 ≤ n * (n + 2) * (n + 4) := by
    have h1 : (1 : ℝ) ≤ n * (n + 4) := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n + 2)
    linarith [show (n : ℝ) * (n + 2) * (n + 4) = (n + 2) * (n * (n + 4)) by ring]
  have hsq1 : Real.sqrt n ≤ Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) :=
    Real.sqrt_le_sqrt hpoly1
  have hsq2 : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) :=
    Real.sqrt_le_sqrt hpoly2
  -- abbreviations
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = refMass K t := ⟨_, rfl⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = baseMass K t := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) := ⟨_, rfl⟩
  obtain ⟨σ₂, hσ₂d⟩ : ∃ σ₂, σ₂ = (k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2) :=
    ⟨_, rfl⟩
  obtain ⟨σ₃, hσ₃d⟩ : ∃ σ₃, σ₃ = (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t / (2 * ρ) := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = (k : ℝ) * Real.sqrt ((n : ℝ) + 2) * RF := ⟨_, rfl⟩
  have hσ₂σ : σ₂ ≤ σ := by
    rw [hσ₂d, hσd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)) hkτ
  have hσ₃σ : σ₃ ≤ σ := by
    rw [hσ₃d, hσd]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) hkτ
  have hσ₂0 : 0 ≤ σ₂ := by rw [hσ₂d]; exact mul_nonneg hkτ (by positivity)
  have hσ₃0 : 0 ≤ σ₃ := by rw [hσ₃d]; exact mul_nonneg hkτ (by positivity)
  have hσ0 : 0 ≤ σ := hσ₃0.trans hσ₃σ
  rw [← hσd] at hσ
  rw [← hZd] at hZ hG ⊢
  rw [← hGd] at hG hG0
  rw [← hZd] at hE
  obtain ⟨hFF, hEE, hEE2, hEF, hFE⟩ := frame_blocks hF
  rw [← hZd, ← hGd, ← hσd] at hFF
  rw [← hZd, ← hGd, ← hσ₂d, ← hq] at hEE hEE2
  rw [← hGd, ← hσ₃d] at hEF
  rw [← hGd, ← hσ₃d, ← hq] at hFE
  -- consequences of the design condition
  have hEBt0 : 0 ≤ E * (B / t) := mul_nonneg hE0 (div_nonneg hB ht.le)
  have hE' : E + E * (B / t) ≤ Z / 1000 := by rw [mul_add, mul_one] at hE; exact hE
  have hBρ : B / ρ ≤ B / t := div_le_div_of_nonneg_left hB ht (by linarith only [htρ, hρ])
  have hEBρ : E * (B / ρ) ≤ E * (B / t) := mul_le_mul_of_nonneg_left hBρ hE0
  have hEBρ0 : 0 ≤ E * (B / ρ) := mul_nonneg hE0 (div_nonneg hB hρ.le)
  have hBE : B * E ≤ κ * (t * Z) / 1000 := by rw [hZd]; exact hBEκ
  -- width facts
  have hw2B : ∀ x, ewid K x ≤ 2 * B * eucNorm x := ewid_le_two_B hK
  have hnv : ∀ v : Fin k → ℝ, eucNorm v ≤ ewid K v / (2 * ρ) := fun v => by
    rw [le_div_iff₀ (by linarith only [hρ])]; linarith only [hF.hbase v]
  have hρ2 : (2 * ρ) ≠ 0 := by linarith only [hρ]
  -- numeric bounds for the Gaussian constants
  have hq0 : 0 < q := by rw [hq]; exact div_pos ht (by linarith only [hρ])
  have hq1 : q ≤ 51 / 200 := by
    rw [hq, div_le_iff₀ (by linarith only [hρ])]; linarith only [htρ]
  have hGσ : G * σ ≤ 4 * Z * (1 / 100) := mul_le_mul hG hσ hσ0 (by linarith only [hZ])
  have hGσ₂ : G * σ₂ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₂σ.trans hσ) hσ₂0 (by linarith only [hZ])
  have hGσ₃ : G * σ₃ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₃σ.trans hσ) hσ₃0 (by linarith only [hZ])
  have hq2 : q ^ 2 ≤ (51 / 200) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
  have hβg : (Z + G * σ₂) * q ^ 2 ≤ 104 / 100 * Z * (51 / 200) ^ 2 :=
    mul_le_mul (by linarith only [hGσ₂]) hq2 (sq_nonneg _) (by linarith only [hZ])
  have hGq : G * σ₃ * q ≤ 4 * Z * (1 / 100) * (51 / 200) :=
    mul_le_mul hGσ₃ hq1 hq0.le (by linarith only [hZ])
  have hGσ0 : 0 ≤ G * σ := mul_nonneg hG0 hσ0
  have hβg0 : 0 ≤ (Z + G * σ₂) * q ^ 2 :=
    mul_nonneg (add_nonneg hZ.le (mul_nonneg hG0 hσ₂0)) (sq_nonneg _)
  have hGσ₃t0 : 0 ≤ G * σ₃ * t := mul_nonneg (mul_nonneg hG0 hσ₃0) ht.le
  have hGσ₃q0 : 0 ≤ G * σ₃ * q := mul_nonneg (mul_nonneg hG0 hσ₃0) hq0.le
  -- design block bounds
  obtain ⟨N, hNd⟩ : ∃ N, N = coneMatrix k K t := ⟨_, rfl⟩
  rw [← hNd] at hD
  rw [← hNd] at hFF hEE hEE2 hEF hFE
  have dFFlo : ∀ f, (Z - G * σ - E) * eucNormSq f ≤ dot (blkFF M *ᵥ f) f := by
    intro f
    have h1 := (abs_le.mp (hFF f)).1
    have h2 := (abs_le.mp (pert_FF hD f)).1
    linarith only [h1, h2]
  have dFFup : ∀ f, dot (blkFF M *ᵥ f) f ≤ (Z + G * σ + E) * eucNormSq f := by
    intro f
    have h1 := (abs_le.mp (hFF f)).2
    have h2 := (abs_le.mp (pert_FF hD f)).2
    linarith only [h1, h2]
  have dEE : ∀ v, ewid K (blkEE M *ᵥ v) ≤
      ((Z + G * σ₂) * q ^ 2 + E + E * (B / ρ)) * ewid K v := by
    intro v
    have h1 : blkEE M *ᵥ v = blkEE N *ᵥ v + (blkEE M *ᵥ v - blkEE N *ᵥ v) := by abel
    have h2 := ewid_add_le K (blkEE N *ᵥ v) (blkEE M *ᵥ v - blkEE N *ᵥ v)
    rw [← h1] at h2
    have h3 := hw2B (blkEE M *ᵥ v - blkEE N *ᵥ v)
    have h4 := pert_EE hD hE0 v
    have h6 : 2 * B * eucNorm (blkEE M *ᵥ v - blkEE N *ᵥ v) ≤ 2 * B * (E * eucNorm v) :=
      mul_le_mul_of_nonneg_left h4 (by linarith only [hB])
    have h7 : E * eucNorm v ≤ E * (ewid K v / (2 * ρ)) := mul_le_mul_of_nonneg_left (hnv v) hE0
    have h7' := mul_le_mul_of_nonneg_left h7 (by linarith only [hB] : (0 : ℝ) ≤ 2 * B)
    have h8 : 2 * B * (E * (ewid K v / (2 * ρ))) = E * (B / ρ) * ewid K v := by
      field_simp; ring
    have h9 := hEE v
    have h10 := mul_nonneg hE0 (ewid_nonneg K v)
    linarith only [h2, h3, h6, h7', h8, h9, h10]
  have dEE2 : ∀ v, |dot (blkEE M *ᵥ v) v| ≤
      ((Z + G * σ₂) * q ^ 2 + E + E * (B / ρ)) * eucNormSq v := by
    intro v
    have h1 := abs_sub_abs_le_abs_sub (dot (blkEE M *ᵥ v) v) (dot (blkEE N *ᵥ v) v)
    have h2 := pert_EE2 hD v
    have h3 := hEE2 v
    have h4 := mul_nonneg hEBρ0 (eucNormSq_nonneg v)
    linarith only [h1, h2, h3, h4]
  have dEF : ∀ f, ewid K (blkEF M *ᵥ f) ≤ (G * σ₃ * t + 2 * B * E) * eucNorm f := by
    intro f
    have h1 : blkEF M *ᵥ f = blkEF N *ᵥ f + (blkEF M *ᵥ f - blkEF N *ᵥ f) := by abel
    have h2 := ewid_add_le K (blkEF N *ᵥ f) (blkEF M *ᵥ f - blkEF N *ᵥ f)
    rw [← h1] at h2
    have h3 := hw2B (blkEF M *ᵥ f - blkEF N *ᵥ f)
    have h4 := pert_EF hD hE0 f
    have h6 : 2 * B * eucNorm (blkEF M *ᵥ f - blkEF N *ᵥ f) ≤ 2 * B * (E * eucNorm f) :=
      mul_le_mul_of_nonneg_left h4 (by linarith only [hB])
    have h9 := hEF f
    linarith only [h2, h3, h6, h9]
  have dFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ (G * σ₃ * q / (2 * ρ) + E / (2 * ρ)) * ewid K v := by
    intro v
    have h1 : blkFE M *ᵥ v = blkFE N *ᵥ v + (blkFE M *ᵥ v - blkFE N *ᵥ v) := by abel
    have h2 := eucNorm_add_le (blkFE N *ᵥ v) (blkFE M *ᵥ v - blkFE N *ᵥ v)
    rw [← h1] at h2
    have h4 := pert_FE hD hE0 v
    have h7 : E * eucNorm v ≤ E * (ewid K v / (2 * ρ)) := mul_le_mul_of_nonneg_left (hnv v) hE0
    have h8 : E * (ewid K v / (2 * ρ)) = E / (2 * ρ) * ewid K v := by ring
    have h9 := hFE v
    have h10 : G * σ₃ * q / (2 * ρ) * ewid K v = G * σ₃ * q / (2 * ρ) * ewid K v := rfl
    linarith only [h2, h4, h7, h8, h9]
  -- thresholds
  have he1 : (G * σ₃ * t + 2 * B * E) / (2 * ρ) ≤ 12 / 1000 * Z := by
    have e : (G * σ₃ * t + 2 * B * E) / (2 * ρ) = G * σ₃ * q + E * (B / ρ) := by
      rw [hq]; field_simp; ring
    rw [e]; linarith only [hGq, hEBρ, hE', hE0, hZ]
  have hγ1 : (G * σ₃ * q / (2 * ρ) + E / (2 * ρ)) * (2 * ρ) ≤ 12 / 1000 * Z := by
    have e : (G * σ₃ * q / (2 * ρ) + E / (2 * ρ)) * (2 * ρ) = G * σ₃ * q + E := by
      field_simp
    rw [e]; linarith only [hGq, hE', hEBt0, hZ]
  have tα : 95 / 100 * Z ≤ Z - G * σ - E := by linarith only [hGσ, hE', hEBt0, hZ]
  have tβ0 : 0 ≤ (Z + G * σ₂) * q ^ 2 + E + E * (B / ρ) := by linarith only [hβg0, hE0, hEBρ0]
  have tβ1 : (Z + G * σ₂) * q ^ 2 + E + E * (B / ρ) ≤ 75 / 1000 * Z := by
    linarith only [hβg, hE', hEBρ, hZ]
  have tγ0 : 0 ≤ G * σ₃ * q / (2 * ρ) + E / (2 * ρ) := by
    have h1 := div_nonneg hGσ₃q0 (by linarith only [hρ] : (0 : ℝ) ≤ 2 * ρ)
    have h2 := div_nonneg hE0 (by linarith only [hρ] : (0 : ℝ) ≤ 2 * ρ)
    linarith only [h1, h2]
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := abstract_accuracy_gen (ewid K) hρ (ewid_add_le K)
    (ewid_smul K) hF.hbase hW hF.hn hMs (Z := Z) hZ tα (by linarith only [hGσ0, hE0, hZ])
    (by linarith only [hGσ, hE', hEBt0, hZ]) tβ0 tβ1
    (by linarith only [hGσ₃t0, mul_nonneg hB hE0]) he1 tγ0 hγ1 dFFlo dFFup dEE dEE2 dEF dFE
  refine ⟨T, fun f => (h1 f).trans (mul_le_mul_of_nonneg_right ?_ (eucNorm_nonneg f)),
    h2, h3, h4, h5, h6, _, _, _, tα, tβ0, tβ1, tγ0, hγ1, dFFlo, dEE, dFE⟩
  -- the operator-norm constant
  have hA : 0 ≤ A := by rw [hAd]; exact mul_nonneg (mul_nonneg hk0 (Real.sqrt_nonneg _)) hF.hRF
  have hden : 95 / 100 * Z ≤ Z - G * σ - E := by linarith only [hGσ, hE', hEBt0, hZ]
  have hσ₃t : σ₃ * t = 2 * Real.sqrt 2 * A := by
    rw [hσ₃d, hAd]; field_simp; ring
  have hs2 := sqrt_two_le
  rw [div_le_iff₀ (by linarith only [hden, hZ])]
  have hX : 0 ≤ 24 * (k : ℝ) * Real.sqrt (n + 2) * RF + κ * t / 200 := by
    have : 24 * (k : ℝ) * Real.sqrt (n + 2) * RF = 24 * A := by rw [hAd]; ring
    rw [this]; linarith only [hA, mul_nonneg hκ0 ht.le]
  have hXα := mul_le_mul_of_nonneg_left hden hX
  have e1 : 2 * (G * σ₃ * t + 2 * B * E) = 4 * (Real.sqrt 2 * (G * A)) + 4 * (B * E) := by
    rw [mul_assoc G, hσ₃t]; ring
  have e2 : 24 * (k : ℝ) * Real.sqrt (n + 2) * RF = 24 * A := by rw [hAd]; ring
  rw [e1]
  rw [e2] at hXα ⊢
  have hGA : G * A ≤ 4 * Z * A := mul_le_mul_of_nonneg_right hG hA
  have hGA0 : 0 ≤ G * A := mul_nonneg hG0 hA
  have hsqrt2 : Real.sqrt 2 * (G * A) ≤ 1415 / 1000 * (G * A) :=
    mul_le_mul_of_nonneg_right hs2 hGA0
  have htZ : 0 ≤ κ * (t * Z) := mul_nonneg hκ0 (mul_nonneg ht.le hZ.le)
  have hAZ : 0 ≤ A * Z := mul_nonneg hA hZ.le
  have e3 : κ * t / 200 * (95 / 100 * Z) = 95 / 20000 * (κ * (t * Z)) := by ring
  have e4 : (24 * A + κ * t / 200) * (95 / 100 * Z) = 24 * A * (95 / 100 * Z) +
      κ * t / 200 * (95 / 100 * Z) := by ring
  rw [e4, e3] at hXα
  linarith only [hXα, hGA, hsqrt2, hBE, htZ, hAZ]

set_option maxHeartbeats 400000 in
/-- **Frame accuracy for any symmetric matrix close to the Gaussian cone matrix.** -/
theorem matFrame_accuracy {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t B E : ℝ}
    (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (hMs : Mᵀ = M) (hE0 : 0 ≤ E)
    (hD : ∀ a b, |dot (M *ᵥ a) b - dot (coneMatrix k K t *ᵥ a) b| ≤
      E * (eucNorm a * eucNorm b))
    (hF : FrameHyp K aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : E * (1 + B / t) ≤ refMass K t / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid K (T *ᵥ f) ≤ (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f) ∧
      blkEF (M) + blkEE (M) * T =
        T * (blkFF (M) + blkFE (M) * T) ∧
      specSub (M) (frameThreshold (M)) = graphSub T ∧
      specProj (M) (frameThreshold (M)) = graphProj T ∧
      474 / 1000 * refMass K t ≤ frameThreshold (M) ∧
      frameThreshold (M) ≤ 5685 / 10000 * refMass K t ∧
      ∃ α βw γ : ℝ, 95 / 100 * refMass K t ≤ α ∧ 0 ≤ βw ∧ βw ≤ 75 / 1000 * refMass K t ∧
        0 ≤ γ ∧ γ * (2 * ρ) ≤ 12 / 1000 * refMass K t ∧
        (∀ f, α * eucNormSq f ≤ dot (blkFF (M) *ᵥ f) f) ∧
        (∀ v, ewid K (blkEE (M) *ᵥ v) ≤ βw * ewid K v) ∧
        (∀ v, eucNorm (blkFE (M) *ᵥ v) ≤ γ * ewid K v) := by
  have ht := hF.ht
  have hB := B_nonneg hK
  have hBE : B * E ≤ 1 * (t * refMass K t) / 1000 := by
    have e : E * (B / t) * t = B * E := by field_simp; ring
    have hE' : E + E * (B / t) ≤ refMass K t / 1000 := by rw [mul_add, mul_one] at hE; exact hE
    have := mul_le_mul_of_nonneg_right
      (show E * (B / t) ≤ refMass K t / 1000 by linarith only [hE', hE0]) ht.le
    rw [e] at this; linarith only [this]
  have h := matFrame_accuracy_kappa M hMs hE0 hD hF hσ hK hE zero_le_one hBE
  simp only [one_mul] at h
  exact h


/-- **Design frame accuracy.** -/
theorem designFrame_accuracy {R : ℕ} (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (D : GaussDesignData (k + n) R h ε)
    {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t B : ℝ}
    (hF : FrameHyp K aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100)
    (hK : ∀ p ∈ K.carrier, eucNorm p ≤ B)
    (hE : designErr (k + n) R h ε k B t * (1 + B / t) ≤ refMass K t / 1000) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid K (T *ᵥ f) ≤ (24 * k * Real.sqrt (n + 2) * RF + t / 200) * eucNorm f) ∧
      blkEF (designMatrix D k K t) + blkEE (designMatrix D k K t) * T =
        T * (blkFF (designMatrix D k K t) + blkFE (designMatrix D k K t) * T) ∧
      specSub (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) = graphSub T ∧
      specProj (designMatrix D k K t) (frameThreshold (designMatrix D k K t)) = graphProj T ∧
      474 / 1000 * refMass K t ≤ frameThreshold (designMatrix D k K t) ∧
      frameThreshold (designMatrix D k K t) ≤ 5685 / 10000 * refMass K t ∧
      ∃ α βw γ : ℝ, 95 / 100 * refMass K t ≤ α ∧ 0 ≤ βw ∧ βw ≤ 75 / 1000 * refMass K t ∧
        0 ≤ γ ∧ γ * (2 * ρ) ≤ 12 / 1000 * refMass K t ∧
        (∀ f, α * eucNormSq f ≤ dot (blkFF (designMatrix D k K t) *ᵥ f) f) ∧
        (∀ v, ewid K (blkEE (designMatrix D k K t) *ᵥ v) ≤ βw * ewid K v) ∧
        (∀ v, eucNorm (blkFE (designMatrix D k K t) *ᵥ v) ≤ γ * ewid K v)  :=
  matFrame_accuracy (designMatrix D k K t) (designMatrix_symm D k K t)
    (designErr_nonneg _ _ hh hε _ (B_nonneg hK) hF.ht)
    (fun a b => abs_design_sub_le hR D k (B_nonneg hK) hF.ht hK a b) hF hσ hK hE

end Accuracy

end DesignFrame
end DefinableSelector
