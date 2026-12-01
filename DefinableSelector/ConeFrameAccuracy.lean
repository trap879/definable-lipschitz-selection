import DefinableSelector.ConeFrame
import DefinableSelector.SpectralGraph

/-!
# DefinableSelector.ConeFrameAccuracy

Frame accuracy for the Gaussian cone-moment matrix `N = N(K, t)` (Lemma A analogue).

The intrinsic frame is the spectral subspace `specSub N θ` at the threshold
`θ = frameThreshold N = λ_max(N) / 2`, where `λ_max` is the supremum of the Rayleigh quotient over
the unit sphere. Under `FrameHyp` and the smallness `k (2R_F/t) √(n(n+2)(n+4)) √2 ≤ 1/100`, this
subspace is the graph `{(T f, f)}` of a matrix `T : F → E` whose `ewid K`-operator norm is at most
`24 k √(n+2) R_F`. Its dot-orthogonal projector is `graphProj T`, `T` solves the Riccati equation,
and `θ ∈ [0.47 Z, 0.57 Z]` with `Z = refMass K t`.

The proof is split into an abstract spectral statement (`abstract_accuracy`), stated for any
symmetric matrix with block bounds, and its instantiation with the five cone-frame block estimates
of `ConeFrame`.
-/

open Set Finset MeasureTheory Matrix

namespace DefinableSelector
namespace ConeFrameAccuracy

open EuclideanGeometry GaussianSteiner ConeFrame SpectralGraph

/-- Largest Rayleigh quotient on the unit sphere. -/
noncomputable def topRayleigh {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sSup ((fun z => dot (M *ᵥ z) z) '' {z | eucNormSq z = 1})

/-- Intrinsic frame threshold `λ_max / 2`. -/
noncomputable def frameThreshold {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  topRayleigh M / 2

section Positivity

variable {k n : ℕ}

/-- The base sublevel mass `γ_k{w_P ≤ t}` is positive. -/
lemma baseMass_pos (K : CompactConvex (k + n)) {t : ℝ} (ht : 0 < t) : 0 < baseMass K t := by
  obtain ⟨W, hW0, hW⟩ := exists_ewid_le K
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set s : ℝ := min 1 (t / ((W + 1) * (k + 1))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hst : (W + 1) * (k + 1) * s ≤ t := by
    have : s ≤ t / ((W + 1) * (k + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hsub : (Set.univ.pi fun _ : Fin k => Set.Icc (-s) s) ⊆ {x | ewid K x ≤ t} := by
    intro x hx
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at hx
    have hsq : eucNormSq x ≤ ((k : ℝ) * s) ^ 2 := by
      have h1 : eucNormSq x ≤ ∑ _i : Fin k, s ^ 2 := by
        rw [eucNormSq_eq_dot]
        refine Finset.sum_le_sum fun i _ => ?_
        have := hx i
        nlinarith [this.1, this.2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (k : ℝ) * s ^ 2 ≤ ((k : ℝ) * s) ^ 2 := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · simp [hk]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [sq_nonneg s]
      linarith
    have hn : eucNorm x ≤ k * s := by
      unfold eucNorm
      calc Real.sqrt (eucNormSq x) ≤ Real.sqrt (((k : ℝ) * s) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = k * s := Real.sqrt_sq (by positivity)
    show ewid K x ≤ t
    have h3 : W * eucNorm x ≤ W * (k * s) := mul_le_mul_of_nonneg_left hn hW0
    have h4 : W * (k * s) ≤ (W + 1) * (k + 1) * s := by nlinarith
    linarith [hW x]
  have hmono : (stdGauss k (Set.univ.pi fun _ : Fin k => Set.Icc (-s) s)).toReal ≤
      baseMass K t :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hcube : (stdGauss k (Set.univ.pi fun _ : Fin k => Set.Icc (-s) s)).toReal =
      ∏ _i : Fin k, (stdGauss1 (Set.Icc (-s) s)).toReal := by
    unfold stdGauss; rw [Measure.pi_pi, ENNReal.toReal_prod]
  have hpos : 0 < ∏ _i : Fin k, (stdGauss1 (Set.Icc (-s) s)).toReal :=
    Finset.prod_pos fun _ _ => lt_of_lt_of_le (by positivity) (stdGauss1_Icc_symm hs0.le hs1)
  linarith

/-- The reference mass `Z = ∫ ψ̃ dγ_k` is positive. -/
lemma refMass_pos (K : CompactConvex (k + n)) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    0 < refMass K t := by
  have h4 := baseMass_le_four_refMass K hk ht (fun s lam _ hlam => baseMass_dilate K s hlam)
  linarith [baseMass_pos K ht]

end Positivity

section Bridges

variable {k n : ℕ}

lemma dot_mulVec_append_append (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (a c : Fin k → ℝ)
    (b d : Fin n → ℝ) :
    dot (M *ᵥ Fin.append a b) (Fin.append c d) =
      dot (blkEE M *ᵥ a + blkEF M *ᵥ b) c + dot (blkFE M *ᵥ a + blkFF M *ᵥ b) d := by
  rw [SpectralGraph.mulVec_append, SpectralGraph.dot_append]

lemma bridge_FF (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (f f' : Fin n → ℝ) :
    dot (blkFF M *ᵥ f) f' =
      dot (M *ᵥ Fin.append (0 : Fin k → ℝ) f) (Fin.append (0 : Fin k → ℝ) f') := by
  rw [dot_mulVec_append_append]; simp

lemma bridge_EF (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (f : Fin n → ℝ) (x : Fin k → ℝ) :
    dot (blkEF M *ᵥ f) x =
      dot (M *ᵥ Fin.append (0 : Fin k → ℝ) f) (Fin.append x (0 : Fin n → ℝ)) := by
  rw [dot_mulVec_append_append]; simp

lemma bridge_EE (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (v x : Fin k → ℝ) :
    dot (blkEE M *ᵥ v) x =
      dot (M *ᵥ Fin.append v (0 : Fin n → ℝ)) (Fin.append x (0 : Fin n → ℝ)) := by
  rw [dot_mulVec_append_append]; simp

lemma bridge_FE (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (v : Fin k → ℝ) (f : Fin n → ℝ) :
    dot (blkFE M *ᵥ v) f =
      dot (M *ᵥ Fin.append v (0 : Fin n → ℝ)) (Fin.append (0 : Fin k → ℝ) f) := by
  rw [dot_mulVec_append_append]; simp

end Bridges

section Abstract

variable {k n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Abstract frame accuracy with inequality-form block constants: a symmetric matrix whose
blocks obey these bounds has its top spectral subspace (threshold `λ_max/2`) equal to a Riccati
graph with small `w`-operator norm. -/
theorem abstract_accuracy_gen (w : (Fin k → ℝ) → ℝ) {ρ Wmax : ℝ} (hρ : 0 < ρ)
    (hw_add : ∀ x y, w (x + y) ≤ w x + w y) (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x) (hw_hi : ∀ x, w x ≤ Wmax * eucNorm x)
    (hn : 1 ≤ n) {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M)
    {Z α αu β ε γ : ℝ} (hZ : 0 < Z) (hα1 : 95 / 100 * Z ≤ α) (hαu0 : 0 ≤ αu)
    (hαu1 : αu ≤ 105 / 100 * Z) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 75 / 1000 * Z) (hε0 : 0 ≤ ε)
    (he1 : ε / (2 * ρ) ≤ 12 / 1000 * Z) (hγ0 : 0 ≤ γ) (hγ1 : γ * (2 * ρ) ≤ 12 / 1000 * Z)
    (hFFlo : ∀ f, α * eucNormSq f ≤ dot (blkFF M *ᵥ f) f)
    (hFFup : ∀ f, dot (blkFF M *ᵥ f) f ≤ αu * eucNormSq f)
    (hEE' : ∀ v, w (blkEE M *ᵥ v) ≤ β * w v)
    (hEE2' : ∀ v, |dot (blkEE M *ᵥ v) v| ≤ β * eucNormSq v)
    (hEF' : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hFE' : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ γ * w v) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, w (T *ᵥ f) ≤ 2 * ε / α * eucNorm f) ∧
      blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T) ∧
      specSub M (frameThreshold M) = graphSub T ∧ specProj M (frameThreshold M) = graphProj T ∧
      474 / 1000 * Z ≤ frameThreshold M ∧ frameThreshold M ≤ 5685 / 10000 * Z := by
  have hαpos : 0 < α := by linarith only [hα1, hZ]
  obtain ⟨e, he⟩ : ∃ e, e = ε / (2 * ρ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * ε / α := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * e / α := ⟨_, rfl⟩
  rw [← he] at he1
  have he0 : 0 ≤ e := by rw [he]; exact div_nonneg hε0 (by linarith only [hρ])
  have hs1 : s ≤ 26 / 1000 := by
    rw [hs, div_le_iff₀ hαpos]; linarith only [he1, hα1, hZ]
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [he0]) hαpos.le
  have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith only [hε0]) hαpos.le
  have hs2 : s ^ 2 ≤ 1 / 1000 := by
    have := mul_le_mul hs1 hs1 hs0 (by norm_num)
    rw [sq]; linarith only [this]
  have hes : e * s ≤ 12 / 1000 * Z * (26 / 1000) :=
    mul_le_mul he1 hs1 hs0 (by linarith only [hZ])
  have hβs : β * s ^ 2 ≤ 75 / 1000 * Z * (1 / 1000) :=
    mul_le_mul hβ1 hs2 (sq_nonneg _) (by linarith only [hZ])
  have hαus : αu * s ^ 2 ≤ 105 / 100 * Z * (1 / 1000) :=
    mul_le_mul hαu1 hs2 (sq_nonneg _) (by linarith only [hZ])
  have hγs : γ * (2 * ρ) * s ≤ 12 / 1000 * Z * (26 / 1000) :=
    mul_le_mul hγ1 hs1 hs0 (by linarith only [hZ])
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hα0 : α ≠ 0 := hαpos.ne'
  have hεr : ε * r / (2 * ρ ^ 2) = 2 * e * s := by
    rw [hr, hs, he]; field_simp; ring
  have hr2 : r ^ 2 / (4 * ρ ^ 2) = s ^ 2 := by
    rw [hr, hs, he]; field_simp; ring_nf; try simp
  have hβr : β * r ^ 2 / (4 * ρ ^ 2) = β * s ^ 2 := by rw [mul_div_assoc, hr2]
  have hαur : αu * r ^ 2 / (4 * ρ ^ 2) = αu * s ^ 2 := by rw [mul_div_assoc, hr2]
  have hγr : γ * (2 * ε / α) = γ * (2 * ρ) * s := by
    rw [hs, he]; field_simp; ring
  have hsm1 : β ≤ α / 4 := by linarith only [hβ1, hα1, hZ]
  have hsm2 : γ * (2 * ε / α) ≤ α / 8 := by rw [hγr]; linarith only [hγs, hα1, hZ]
  obtain ⟨T, hT, hR⟩ := exists_riccati_graph w hρ hw_add hw_smul hw_lo hw_hi M hαpos hβ0 hε0 hγ0
    hFFlo hEE' hEF' hFE' hsm1 hsm2
  have hT' : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f := fun f => by rw [hr]; exact hT f
  -- global Rayleigh upper bound
  have hglob : ∀ z, dot (M *ᵥ z) z ≤ (β + e + αu) * eucNormSq z := by
    intro z
    obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y := ⟨ePart z, fPart z, (append_parts z).symm⟩
    rw [dot_mulVec_append_append, SpectralGraph.eucNormSq_append, dot_add_left, dot_add_left]
    have hsymm : dot (blkFE M *ᵥ x) y = dot (blkEF M *ᵥ y) x := by
      rw [blkFE_eq_transpose hM, dot_mulVec_left, transpose_transpose, dot_comm]
    rw [hsymm]
    have h1 : dot (blkEE M *ᵥ x) x ≤ β * eucNormSq x := le_trans (le_abs_self _) (hEE2' x)
    have hEFn : eucNorm (blkEF M *ᵥ y) ≤ e * eucNorm y := by
      have hlo := hw_lo (blkEF M *ᵥ y)
      have hup := hEF' y
      have heq : 2 * ρ * (e * eucNorm y) = ε * eucNorm y := by
        rw [he]; field_simp
      have : 2 * ρ * eucNorm (blkEF M *ᵥ y) ≤ 2 * ρ * (e * eucNorm y) := by
        linarith only [hlo, hup, heq]
      exact le_of_mul_le_mul_left this (by linarith only [hρ])
    have h2 : dot (blkEF M *ᵥ y) x ≤ e * (eucNorm x * eucNorm y) := by
      calc _ ≤ eucNorm (blkEF M *ᵥ y) * eucNorm x := dot_le_eucNorm_mul _ _
        _ ≤ e * eucNorm y * eucNorm x := mul_le_mul_of_nonneg_right hEFn (eucNorm_nonneg _)
        _ = _ := by ring
    have h3 : dot (blkFF M *ᵥ y) y ≤ αu * eucNormSq y := hFFup y
    have h4 : 2 * (eucNorm x * eucNorm y) ≤ eucNormSq x + eucNormSq y := by
      have := two_mul_le_add_sq (eucNorm x) (eucNorm y)
      rw [eucNorm_sq, eucNorm_sq] at this; linarith only [this]
    have h5 := mul_le_mul_of_nonneg_left h4 he0
    have h6 := mul_nonneg hβ0 (eucNormSq_nonneg y)
    have h7 := mul_nonneg hαu0 (eucNormSq_nonneg x)
    linarith only [h1, h2, h3, h5, h6, h7]
  -- a unit vector in the graph
  have hz₀ : graphVec T (fun _ => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun (congrArg fPart h0) ⟨0, hn⟩
    rw [graphVec, fPart_append] at this
    simp [fPart] at this
  set z₀ := graphVec T (fun _ => (1 : ℝ)) with hz₀def
  have hz₀pos : 0 < eucNorm z₀ := eucNorm_pos_iff.mpr hz₀
  set z := (eucNorm z₀)⁻¹ • z₀ with hzdef
  have hz_mem : z ∈ graphSub T :=
    Submodule.smul_mem _ _ (mem_graphSub.mpr ⟨_, rfl⟩)
  have hz_unit : eucNormSq z = 1 := by
    rw [hzdef, eucNormSq_smul, ← eucNorm_sq z₀, inv_pow, inv_mul_cancel₀ (pow_pos hz₀pos 2).ne']
  have hbdd : BddAbove ((fun z => dot (M *ᵥ z) z) '' {z | eucNormSq z = 1}) := by
    refine ⟨β + e + αu, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := hglob y
    rw [show eucNormSq y = 1 from hy, mul_one] at this
    exact this
  -- lower Rayleigh bound on the graph
  have hnum : 949 / 1000 * Z ≤ α - 2 * e * s - β * s ^ 2 := by
    linarith only [hα1, hes, hβs, hZ]
  have haLo : 948 / 1000 * Z ≤ (α - ε * r / (2 * ρ ^ 2) - β * r ^ 2 / (4 * ρ ^ 2)) /
      (1 + r ^ 2 / (4 * ρ ^ 2)) := by
    rw [hεr, hβr, hr2, le_div_iff₀ (by positivity)]
    have : Z * s ^ 2 ≤ Z * (1 / 1000) := mul_le_mul_of_nonneg_left hs2 hZ.le
    linarith only [hnum, this, hZ]
  have hNnn : 0 ≤ α - ε * r / (2 * ρ ^ 2) - β * r ^ 2 / (4 * ρ ^ 2) := by
    rw [hεr, hβr]; linarith only [hnum, hZ]
  have hlow := graph_rayleigh_lower w hρ hw_lo hM T (α := α) (ε := ε) (β2 := β) (r := r)
    hε0 hβ0 hFFlo hEF' hEE2' hT' hNnn z hz_mem
  rw [hz_unit, mul_one] at hlow
  have hΛlo : (α - ε * r / (2 * ρ ^ 2) - β * r ^ 2 / (4 * ρ ^ 2)) /
      (1 + r ^ 2 / (4 * ρ ^ 2)) ≤ topRayleigh M :=
    hlow.trans (le_csSup hbdd ⟨z, hz_unit, rfl⟩)
  have hΛhi : topRayleigh M ≤ β + e + αu := by
    refine csSup_le ⟨_, z, hz_unit, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have := hglob y
    rw [show eucNormSq y = 1 from hy, mul_one] at this
    exact this
  have hθ1 : 474 / 1000 * Z ≤ frameThreshold M := by
    unfold frameThreshold; linarith only [hΛlo, haLo, hZ]
  have hθ2 : frameThreshold M ≤ 5685 / 10000 * Z := by
    unfold frameThreshold; linarith only [hΛhi, hβ1, he1, hαu1, hZ]
  have hθlo : β + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2) < frameThreshold M := by
    rw [hεr, hαur]; linarith only [hθ1, hβ1, hes, hαus, hZ]
  have hθhi : frameThreshold M < (α - ε * r / (2 * ρ ^ 2) - β * r ^ 2 / (4 * ρ ^ 2)) /
      (1 + r ^ 2 / (4 * ρ ^ 2)) := by
    linarith only [hθ2, haLo, hZ]
  obtain ⟨hS, hP⟩ := specSub_eq_graph w hρ hw_lo hM T (α := α) (ε := ε) (β2 := β) (r := r)
    (αu := αu) (θ := frameThreshold M) hε0 hr0 hβ0 hαu0 hR hFFlo hFFup hEF' hEE2' hT' hθlo hθhi
  exact ⟨T, hT, hR, hS, hP, hθ1, hθ2⟩

/-- Abstract frame accuracy: a symmetric matrix with these block bounds has its top spectral
subspace (threshold `λ_max/2`) equal to a Riccati graph with small `w`-operator norm. -/
theorem abstract_accuracy (w : (Fin k → ℝ) → ℝ) {ρ Wmax : ℝ} (hρ : 0 < ρ)
    (hw_add : ∀ x y, w (x + y) ≤ w x + w y) (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x) (hw_hi : ∀ x, w x ≤ Wmax * eucNorm x)
    (hn : 1 ≤ n) {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M)
    {Z G σ σ₂ σ₃ t : ℝ} (hZ : 0 < Z) (hG0 : 0 ≤ G) (hG : G ≤ 4 * Z)
    (hσ : σ ≤ 1 / 100) (hσ₂0 : 0 ≤ σ₂) (hσ₂ : σ₂ ≤ σ) (hσ₃0 : 0 ≤ σ₃) (hσ₃ : σ₃ ≤ σ)
    (ht : 0 < t) (htρ : t ≤ 51 / 100 * ρ)
    (hFF : ∀ f, |dot (blkFF M *ᵥ f) f - Z * eucNormSq f| ≤ G * σ * eucNormSq f)
    (hEE : ∀ v, w (blkEE M *ᵥ v) ≤ (Z + G * σ₂) * (t / (2 * ρ)) ^ 2 * w v)
    (hEE2 : ∀ v, |dot (blkEE M *ᵥ v) v| ≤ (Z + G * σ₂) * (t / (2 * ρ)) ^ 2 * eucNormSq v)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ G * σ₃ * t * eucNorm f)
    (hFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ G * σ₃ * (t / (2 * ρ)) / (2 * ρ) * w v) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, w (T *ᵥ f) ≤ 2 * (G * σ₃ * t) / (Z - G * σ) * eucNorm f) ∧
      blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T) ∧
      specSub M (frameThreshold M) = graphSub T ∧ specProj M (frameThreshold M) = graphProj T ∧
      47 / 100 * Z ≤ frameThreshold M ∧ frameThreshold M ≤ 57 / 100 * Z := by
  have hσ0 : 0 ≤ σ := hσ₂0.trans hσ₂
  obtain ⟨q, hq⟩ : ∃ q, q = t / (2 * ρ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos ht (by linarith only [hρ])
  have hq1 : q ≤ 51 / 200 := by
    rw [hq, div_le_iff₀ (by linarith only [hρ])]; linarith only [htρ]
  have hGσ : G * σ ≤ 4 * Z * (1 / 100) := mul_le_mul hG hσ hσ0 (by linarith only [hZ])
  have hGσ₂ : G * σ₂ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₂.trans hσ) hσ₂0 (by linarith only [hZ])
  have hGσ₃ : G * σ₃ ≤ 4 * Z * (1 / 100) :=
    mul_le_mul hG (hσ₃.trans hσ) hσ₃0 (by linarith only [hZ])
  have hq2 : q ^ 2 ≤ (51 / 200) ^ 2 := pow_le_pow_left₀ hq0.le hq1 2
  have hβ1 : (Z + G * σ₂) * q ^ 2 ≤ 75 / 1000 * Z := by
    have : (Z + G * σ₂) * q ^ 2 ≤ 104 / 100 * Z * (51 / 200) ^ 2 :=
      mul_le_mul (by linarith only [hGσ₂]) hq2 (sq_nonneg _) (by linarith only [hZ])
    linarith only [this, hZ]
  have hGq : G * σ₃ * q ≤ 4 * Z * (1 / 100) * (51 / 200) :=
    mul_le_mul hGσ₃ hq1 hq0.le (by linarith only [hZ])
  have hρ2 : (2 * ρ) ≠ 0 := by linarith only [hρ]
  have he1 : G * σ₃ * t / (2 * ρ) ≤ 12 / 1000 * Z := by
    rw [show G * σ₃ * t / (2 * ρ) = G * σ₃ * q by rw [hq]; ring]; linarith only [hGq, hZ]
  have hγ1 : G * σ₃ * q / (2 * ρ) * (2 * ρ) ≤ 12 / 1000 * Z := by
    rw [div_mul_cancel₀ _ hρ2]; linarith only [hGq, hZ]
  obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ := abstract_accuracy_gen w hρ hw_add hw_smul hw_lo hw_hi hn
    hM (α := Z - G * σ) (αu := Z + G * σ) (β := (Z + G * σ₂) * q ^ 2) (ε := G * σ₃ * t)
    (γ := G * σ₃ * q / (2 * ρ)) hZ (by linarith only [hGσ, hZ])
    (by linarith only [mul_nonneg hG0 hσ0, hZ]) (by linarith only [hGσ, hZ])
    (mul_nonneg (add_nonneg hZ.le (mul_nonneg hG0 hσ₂0)) (sq_nonneg _)) hβ1
    (mul_nonneg (mul_nonneg hG0 hσ₃0) ht.le) he1
    (div_nonneg (mul_nonneg (mul_nonneg hG0 hσ₃0) hq0.le) (by linarith only [hρ])) hγ1
    (fun f => by have := (abs_le.mp (hFF f)).1; linarith only [this])
    (fun f => by have := (abs_le.mp (hFF f)).2; linarith only [this])
    (fun v => by rw [hq]; exact hEE v) (fun v => by rw [hq]; exact hEE2 v) hEF
    (fun v => by rw [hq]; exact hFE v)
  exact ⟨T, h1, h2, h3, h4, by linarith only [h5, hZ], by linarith only [h6, hZ]⟩

end Abstract

section Instance

variable {k n : ℕ}

/-- The five block bounds of `N(K, t)` in the form used by `abstract_accuracy` and the
Sylvester frame-change bound. -/
theorem frame_blocks {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}
    (h : FrameHyp K aF ρ RF t) :
    (∀ f : Fin n → ℝ,
      |dot (blkFF (coneMatrix k K t) *ᵥ f) f - refMass K t * eucNormSq f| ≤
        baseMass K t * ((k : ℝ) * (2 * RF / t) *
          (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2)) * eucNormSq f) ∧
    (∀ v : Fin k → ℝ, ewid K (blkEE (coneMatrix k K t) *ᵥ v) ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        (t / (2 * ρ)) ^ 2 * ewid K v) ∧
    (∀ v : Fin k → ℝ, |dot (blkEE (coneMatrix k K t) *ᵥ v) v| ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        (t / (2 * ρ)) ^ 2 * eucNormSq v) ∧
    (∀ f : Fin n → ℝ, ewid K (blkEF (coneMatrix k K t) *ᵥ f) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2)) * t *
        eucNorm f) ∧
    (∀ v : Fin k → ℝ, eucNorm (blkFE (coneMatrix k K t) *ᵥ v) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2)) *
        (t / (2 * ρ)) / (2 * ρ) * ewid K v) := by
  have hρ := h.hρ
  have ht := h.ht
  have hZ := refMass_pos K h.hk ht
  have hG0 := baseMass_nonneg K t
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hτ := h.hτ
  have hkτ : 0 ≤ (k : ℝ) * (2 * RF / t) := mul_nonneg hk0 hτ
  have hσ₂0 : 0 ≤ (k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2) :=
    mul_nonneg hkτ (by positivity)
  have hσ₃0 : 0 ≤ (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) :=
    mul_nonneg hkτ (by positivity)
  -- `t |v| ≤ (t / 2ρ) w_P(v)`
  have htv : ∀ v : Fin k → ℝ, t * eucNorm v ≤ t / (2 * ρ) * ewid K v := by
    intro v
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [h.hbase v]
  have hnv : ∀ v : Fin k → ℝ, eucNorm v ≤ ewid K v / (2 * ρ) := by
    intro v
    rw [le_div_iff₀ (by positivity)]
    linarith [h.hbase v]
  -- block bounds
  have hFF : ∀ f : Fin n → ℝ,
      |dot (blkFF (coneMatrix k K t) *ᵥ f) f - refMass K t * eucNormSq f| ≤
        baseMass K t * ((k : ℝ) * (2 * RF / t) *
          (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2)) * eucNormSq f := by
    intro f
    have h0 := h.frame_FF f f
    rw [← bridge_FF, ← eucNormSq_eq_dot] at h0
    refine h0.trans_eq ?_
    rw [← eucNorm_sq]; ring
  have hEE : ∀ v : Fin k → ℝ, ewid K (blkEE (coneMatrix k K t) *ᵥ v) ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        (t / (2 * ρ)) ^ 2 * ewid K v := by
    intro v
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_ewid_eq K (blkEE (coneMatrix k K t) *ᵥ v)
    rw [← hpq, bridge_EE]
    have h0 := h.frame_EEw v hp hq
    have hc : 0 ≤ refMass K t +
        baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2)) :=
      add_nonneg hZ.le (mul_nonneg hG0 hσ₂0)
    have h1 : t / (2 * ρ) * t * eucNorm v ≤ (t / (2 * ρ)) ^ 2 * ewid K v := by
      have := mul_le_mul_of_nonneg_left (htv v) (div_nonneg ht.le (by linarith) : 0 ≤ t / (2 * ρ))
      calc _ = t / (2 * ρ) * (t * eucNorm v) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc
      _ = _ := by ring
  have hEE2 : ∀ v : Fin k → ℝ, |dot (blkEE (coneMatrix k K t) *ᵥ v) v| ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        (t / (2 * ρ)) ^ 2 * eucNormSq v := by
    intro v
    rw [bridge_EE]
    refine (h.frame_EE2 v v).trans_eq ?_
    rw [← eucNorm_sq]; ring
  have hEF : ∀ f : Fin n → ℝ, ewid K (blkEF (coneMatrix k K t) *ᵥ f) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2)) * t *
        eucNorm f := by
    intro f
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_ewid_eq K (blkEF (coneMatrix k K t) *ᵥ f)
    rw [← hpq, bridge_EF]
    refine (le_abs_self _).trans ((h.frame_EF f hp hq).trans_eq ?_)
    ring
  have hFE : ∀ v : Fin k → ℝ, eucNorm (blkFE (coneMatrix k K t) *ᵥ v) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2)) *
        (t / (2 * ρ)) / (2 * ρ) * ewid K v := by
    intro v
    set c := baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2)) *
      (t / (2 * ρ)) with hc
    have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hG0 hσ₃0) (div_nonneg ht.le (by linarith))
    have hsq : eucNorm (blkFE (coneMatrix k K t) *ᵥ v) ^ 2 ≤
        (c * eucNorm v) * eucNorm (blkFE (coneMatrix k K t) *ᵥ v) := by
      rw [eucNorm_sq, eucNormSq_eq_dot, bridge_FE]
      refine (le_abs_self _).trans ((h.frame_FE v _).trans_eq ?_)
      rw [hc]; ring
    have h1 := le_of_sq_le_mul (eucNorm_nonneg _) (mul_nonneg hc0 (eucNorm_nonneg _)) hsq
    calc _ ≤ c * eucNorm v := h1
      _ ≤ c * (ewid K v / (2 * ρ)) := mul_le_mul_of_nonneg_left (hnv v) hc0
      _ = _ := by ring
  exact ⟨hFF, hEE, hEE2, hEF, hFE⟩

set_option maxHeartbeats 1000000 in
/-- **Cone-frame accuracy.** Under `FrameHyp` and the smallness `σ ≤ 1/100`, the intrinsic frame
`specSub N (λ_max/2)` of `N = N(K, t)` is the graph of `T : F → E` with
`ewid K (T f) ≤ 24 k √(n+2) R_F |f|`; its projector is `graphProj T`, `T` solves the Riccati
equation, and the threshold lies in `[0.47 Z, 0.57 Z]`. -/
theorem coneFrame_accuracy {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}
    (h : FrameHyp K aF ρ RF t)
    (hσ : (k : ℝ) * (2 * RF / t) *
      (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) ≤ 1 / 100) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ,
      (∀ f, ewid K (T *ᵥ f) ≤ 24 * k * Real.sqrt (n + 2) * RF * eucNorm f) ∧
      blkEF (coneMatrix k K t) + blkEE (coneMatrix k K t) * T =
        T * (blkFF (coneMatrix k K t) + blkFE (coneMatrix k K t) * T) ∧
      specSub (coneMatrix k K t) (frameThreshold (coneMatrix k K t)) = graphSub T ∧
      specProj (coneMatrix k K t) (frameThreshold (coneMatrix k K t)) = graphProj T ∧
      47 / 100 * refMass K t ≤ frameThreshold (coneMatrix k K t) ∧
      frameThreshold (coneMatrix k K t) ≤ 57 / 100 * refMass K t := by
  obtain ⟨W, -, hW⟩ := exists_ewid_le K
  have hρ := h.hρ
  have ht := h.ht
  have hZ := refMass_pos K h.hk ht
  have hG := baseMass_le_four_refMass K h.hk ht (fun s lam _ hlam => baseMass_dilate K s hlam)
  have hG0 := baseMass_nonneg K t
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hτ := h.hτ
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
  have hσ₂ : (k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2) ≤
      (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)) hkτ
  have hσ₃ : (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) ≤
      (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) hkτ
  have hσ₂0 : 0 ≤ (k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2) :=
    mul_nonneg hkτ (by positivity)
  have hσ₃0 : 0 ≤ (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) :=
    mul_nonneg hkτ (by positivity)
  obtain ⟨hFF, hEE, hEE2, hEF, hFE⟩ := frame_blocks h
  obtain ⟨T, hT, hR, hS, hP, hθ1, hθ2⟩ := abstract_accuracy (ewid K) hρ (ewid_add_le K)
    (ewid_smul K) h.hbase hW h.hn (coneMatrix_symm k K t) hZ hG0 hG hσ hσ₂0 hσ₂ hσ₃0 hσ₃ ht
    h.htρ hFF hEE hEE2 hEF hFE
  refine ⟨T, fun f => (hT f).trans (mul_le_mul_of_nonneg_right ?_ (eucNorm_nonneg f)),
    hR, hS, hP, hθ1, hθ2⟩
  -- the operator-norm constant
  set σ := (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) * (n + 2) * (n + 4)) * Real.sqrt 2)
  set σ₃ := (k : ℝ) * (2 * RF / t) * (Real.sqrt ((n : ℝ) + 2) * Real.sqrt 2) with hσ₃def
  set A := (k : ℝ) * Real.sqrt ((n : ℝ) + 2) * RF with hAdef
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hk0 (Real.sqrt_nonneg _)) h.hRF
  have hσ0 : 0 ≤ σ := hσ₃0.trans hσ₃
  have hGσ : baseMass K t * σ ≤ 4 * refMass K t * (1 / 100) := mul_le_mul hG hσ hσ0 (by linarith)
  have hden : 0 < refMass K t - baseMass K t * σ := by linarith
  have hσ₃t : σ₃ * t = 2 * Real.sqrt 2 * A := by
    rw [hσ₃def, hAdef]; field_simp; ring
  have hs2 : Real.sqrt 2 ≤ 1415 / 1000 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [div_le_iff₀ hden]
  have e1 : 2 * (baseMass K t * σ₃ * t) = 4 * (Real.sqrt 2 * (baseMass K t * A)) := by
    rw [mul_assoc (baseMass K t), hσ₃t]; ring
  have e2 : 24 * (k : ℝ) * Real.sqrt ((n : ℝ) + 2) * RF = 24 * A := by rw [hAdef]; ring
  rw [e1, e2]
  have hGA : baseMass K t * A ≤ 4 * refMass K t * A := mul_le_mul_of_nonneg_right hG hA
  have hGA0 : 0 ≤ baseMass K t * A := mul_nonneg hG0 hA
  have hsqrt2 : Real.sqrt 2 * (baseMass K t * A) ≤ 1415 / 1000 * (baseMass K t * A) :=
    mul_le_mul_of_nonneg_right hs2 hGA0
  have hGσA : baseMass K t * σ * A ≤ 4 * refMass K t * (1 / 100) * A :=
    mul_le_mul_of_nonneg_right hGσ hA
  linarith

end Instance

end ConeFrameAccuracy
end DefinableSelector
