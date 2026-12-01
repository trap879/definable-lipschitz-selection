import DefinableSelector.GaussianSteiner
import DefinableSelector.GaussianTools
import DefinableSelector.IntrinsicWidths

/-!
# DefinableSelector.ConeFrame

Gaussian cone-moment frame for the general-position selector of Theorem 1.

Ambient space `ℝ^(k+n) = E ⊕ F`, `E` = first `k` coordinates, `F` = last `n` coordinates
(`Fin.append x y`). For a compact convex `K` the cone-moment matrix is
`N(K, t) = ∫ ψ_k (w_K(z) / t) z zᵀ dγ(z)` with `γ` the standard Gaussian, `w_K(z) = h_K(z) + h_K(-z)`
and `ψ_k(a) = min 1 (max 0 (k (1 - a)))`.

This file contains the elementary layer:
* the splitting `dot (Fin.append x y) p = dot x (eP p) + dot y (fP p)`;
* the base-width function `ewid K v = w_K(v, 0)` (width of `π_E K` in direction `v`), its seminorm
  properties, and Jensen-type bounds `ewid K (∫ F) ≤ ∫ ewid K F`, `|∫ F| ≤ ∫ |F|`;
* the thin-fibre width estimate `|w_K(x, y) - ewid K x| ≤ 2 R_F |y|`;
* the weight `coneWeight`.
-/

open Set Finset MeasureTheory

namespace DefinableSelector
namespace ConeFrame

open EuclideanGeometry

section Splitting

variable {k n : ℕ}

/-- `E`-coordinates (first `k`) of a vector in `ℝ^(k+n)`. -/
def eP (p : Fin (k + n) → ℝ) : Fin k → ℝ := fun i => p (Fin.castAdd n i)

/-- `F`-coordinates (last `n`) of a vector in `ℝ^(k+n)`. -/
def fP (p : Fin (k + n) → ℝ) : Fin n → ℝ := fun j => p (Fin.natAdd k j)

@[simp] lemma eP_append (x : Fin k → ℝ) (y : Fin n → ℝ) : eP (Fin.append x y) = x := by
  funext i; simp [eP, Fin.append_left]

@[simp] lemma fP_append (x : Fin k → ℝ) (y : Fin n → ℝ) : fP (Fin.append x y) = y := by
  funext j; simp [fP, Fin.append_right]

lemma append_eP_fP (p : Fin (k + n) → ℝ) : Fin.append (eP p) (fP p) = p := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [eP, Fin.append_left]
  · simp [fP, Fin.append_right]

lemma dot_append (x : Fin k → ℝ) (y : Fin n → ℝ) (p : Fin (k + n) → ℝ) :
    dot (Fin.append x y) p = dot x (eP p) + dot y (fP p) := by
  unfold dot eP fP
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma append_neg (x : Fin k → ℝ) (y : Fin n → ℝ) :
    Fin.append (-x) (-y) = -(Fin.append x y) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma append_add (x x' : Fin k → ℝ) (y y' : Fin n → ℝ) :
    Fin.append (x + x') (y + y') = Fin.append x y + Fin.append x' y' := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma append_smul (a : ℝ) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    Fin.append (a • x) (a • y) = a • Fin.append x y := by
  funext i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma append_zero_zero : Fin.append (0 : Fin k → ℝ) (0 : Fin n → ℝ) = 0 := by
  funext i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

lemma eucNormSq_append (x : Fin k → ℝ) (y : Fin n → ℝ) :
    eucNormSq (Fin.append x y) = eucNormSq x + eucNormSq y := by
  unfold eucNormSq
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma eucNorm_le_append_left (x : Fin k → ℝ) (y : Fin n → ℝ) :
    eucNorm x ≤ eucNorm (Fin.append x y) := by
  unfold eucNorm
  apply Real.sqrt_le_sqrt
  rw [eucNormSq_append]; linarith [eucNormSq_nonneg y]

lemma eucNorm_le_append_right (x : Fin k → ℝ) (y : Fin n → ℝ) :
    eucNorm y ≤ eucNorm (Fin.append x y) := by
  unfold eucNorm
  apply Real.sqrt_le_sqrt
  rw [eucNormSq_append]; linarith [eucNormSq_nonneg x]

lemma eucNorm_append_le (x : Fin k → ℝ) (y : Fin n → ℝ) :
    eucNorm (Fin.append x y) ≤ eucNorm x + eucNorm y := by
  have h : Fin.append x y = Fin.append x (0 : Fin n → ℝ) + Fin.append (0 : Fin k → ℝ) y := by
    rw [← append_add]; simp
  rw [h]
  refine le_trans (eucNorm_add_le _ _) (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · unfold eucNorm; rw [eucNormSq_append]; simp [eucNormSq]
  · unfold eucNorm; rw [eucNormSq_append]; simp [eucNormSq]

end Splitting

section Widths

variable {m : ℕ}

/-- Ambient width `w_K(u) = h_K(u) + h_K(-u)`. -/
noncomputable def cw (K : CompactConvex m) (u : Fin m → ℝ) : ℝ := supp K u + supp K (-u)

lemma cw_nonneg (K : CompactConvex m) (u : Fin m → ℝ) : 0 ≤ cw K u := by
  obtain ⟨x, hx, -⟩ := exists_mem_supp K u
  have h1 := dot_le_supp K u hx
  have h2 := dot_le_supp K (-u) hx
  rw [dot_neg_right] at h2
  unfold cw; linarith

lemma cw_neg (K : CompactConvex m) (u : Fin m → ℝ) : cw K (-u) = cw K u := by
  unfold cw; rw [neg_neg, add_comm]

lemma cw_smul (K : CompactConvex m) (a : ℝ) (u : Fin m → ℝ) : cw K (a • u) = |a| * cw K u := by
  rcases le_or_lt 0 a with ha | ha
  · unfold cw
    rw [abs_of_nonneg ha, ← smul_neg, supp_smul_nonneg K ha, supp_smul_nonneg K ha]; ring
  · have hna : 0 ≤ -a := by linarith
    have h1 : a • u = (-a) • (-u) := by rw [neg_smul, smul_neg, neg_neg]
    unfold cw
    rw [abs_of_neg ha, h1, ← smul_neg, neg_neg, supp_smul_nonneg K hna, supp_smul_nonneg K hna]
    ring

lemma cw_add_le (K : CompactConvex m) (u v : Fin m → ℝ) : cw K (u + v) ≤ cw K u + cw K v := by
  unfold cw
  rw [neg_add]
  linarith [supp_add_le K u v, supp_add_le K (-u) (-v)]

/-- `dot p u - dot q u ≤ w_K(u)` for `p q ∈ K`. -/
lemma dot_sub_le_cw (K : CompactConvex m) (u : Fin m → ℝ) {p q : Fin m → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) : dot p u - dot q u ≤ cw K u := by
  have h1 := dot_le_supp K u hp
  have h2 := dot_le_supp K (-u) hq
  rw [dot_neg_right] at h2
  unfold cw; linarith

lemma continuous_cw (K : CompactConvex m) : Continuous (cw K) :=
  (continuous_supp K).add ((continuous_supp K).comp continuous_neg)

lemma abs_cw_sub_le {K L : CompactConvex m} {δ : ℝ} (hH : EucHausdorffLe K L δ)
    (u : Fin m → ℝ) : |cw K u - cw L u| ≤ 2 * δ * eucNorm u := by
  have h1 := supp_diff_le hH u
  have h2 := supp_diff_le hH (-u)
  rw [eucNorm_neg] at h2
  unfold cw
  calc |supp K u + supp K (-u) - (supp L u + supp L (-u))|
      = |(supp K u - supp L u) + (supp K (-u) - supp L (-u))| := by ring_nf
    _ ≤ |supp K u - supp L u| + |supp K (-u) - supp L (-u)| := abs_add _ _
    _ ≤ δ * eucNorm u + δ * eucNorm u := add_le_add h1 h2
    _ = 2 * δ * eucNorm u := by ring

end Widths

section BaseWidth

variable {k n : ℕ}

/-- Base width `w_P(v) = w_K(v, 0)`: the width of `π_E K` in direction `v ∈ E`. -/
noncomputable def ewid (K : CompactConvex (k + n)) (v : Fin k → ℝ) : ℝ :=
  cw K (Fin.append v 0)

lemma ewid_nonneg (K : CompactConvex (k + n)) (v : Fin k → ℝ) : 0 ≤ ewid K v :=
  cw_nonneg K _

lemma ewid_smul (K : CompactConvex (k + n)) (a : ℝ) (v : Fin k → ℝ) :
    ewid K (a • v) = |a| * ewid K v := by
  unfold ewid
  have : Fin.append (a • v) (0 : Fin n → ℝ) = a • Fin.append v 0 := by
    rw [← append_smul]; simp
  rw [this, cw_smul]

lemma ewid_neg (K : CompactConvex (k + n)) (v : Fin k → ℝ) : ewid K (-v) = ewid K v := by
  have := ewid_smul K (-1) v
  simpa using this

lemma ewid_add_le (K : CompactConvex (k + n)) (u v : Fin k → ℝ) :
    ewid K (u + v) ≤ ewid K u + ewid K v := by
  unfold ewid
  have : Fin.append (u + v) (0 : Fin n → ℝ) = Fin.append u 0 + Fin.append v 0 := by
    rw [← append_add]; simp
  rw [this]; exact cw_add_le K _ _

lemma ewid_sub_le (K : CompactConvex (k + n)) (u v : Fin k → ℝ) :
    ewid K (u - v) ≤ ewid K u + ewid K v := by
  rw [sub_eq_add_neg]
  exact le_trans (ewid_add_le K u (-v)) (by rw [ewid_neg])

lemma continuous_ewid (K : CompactConvex (k + n)) : Continuous (ewid K) := by
  unfold ewid
  refine (continuous_cw K).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]; exact continuous_apply a
  · simp only [Fin.append_right]; exact continuous_const

/-- Duality: `dot v (eP p - eP q) ≤ w_P(v)` for `p q ∈ K`. -/
lemma dot_eP_sub_le_ewid (K : CompactConvex (k + n)) (v : Fin k → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) : dot v (eP p - eP q) ≤ ewid K v := by
  have h := dot_sub_le_cw K (Fin.append v 0) hp hq
  rw [dot_comm p, dot_comm q, dot_append, dot_append] at h
  simp only [dot_zero_left, add_zero] at h
  rw [dot_sub_right]; exact h

/-- `w_P(v)` is attained as `dot v (eP p - eP q)` for some `p q ∈ K`. -/
lemma exists_ewid_eq (K : CompactConvex (k + n)) (v : Fin k → ℝ) :
    ∃ p ∈ K.carrier, ∃ q ∈ K.carrier, dot v (eP p - eP q) = ewid K v := by
  obtain ⟨p, hp, hpv⟩ := exists_mem_supp K (Fin.append v 0)
  obtain ⟨q, hq, hqv⟩ := exists_mem_supp K (-(Fin.append v 0))
  refine ⟨p, hp, q, hq, ?_⟩
  unfold ewid cw
  rw [← hpv, ← hqv, dot_neg_right, dot_comm p, dot_comm q, dot_append, dot_append]
  simp only [dot_zero_left, add_zero]
  rw [dot_sub_right]; ring

/-- Jensen-type bound: `w_P(∫ F) ≤ ∫ w_P(F)`. -/
lemma ewid_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : CompactConvex (k + n)) (F : Ω → Fin k → ℝ) (hF : ∀ i, Integrable (fun ω => F ω i) μ)
    (hw : Integrable (fun ω => ewid K (F ω)) μ) :
    ewid K (fun i => ∫ ω, F ω i ∂μ) ≤ ∫ ω, ewid K (F ω) ∂μ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_ewid_eq K (fun i => ∫ ω, F ω i ∂μ)
  rw [← hpq]
  set d := eP p - eP q
  have hlin : dot (fun i => ∫ ω, F ω i ∂μ) d = ∫ ω, dot (F ω) d ∂μ := by
    unfold dot
    rw [integral_finset_sum _ (fun i _ => (hF i).mul_const (d i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_right]
  rw [hlin]
  have hint : Integrable (fun ω => dot (F ω) d) μ := by
    unfold dot
    exact integrable_finset_sum _ fun i _ => (hF i).mul_const (d i)
  exact integral_mono hint hw fun ω => dot_eP_sub_le_ewid K (F ω) hp hq

/-- Euclidean Jensen-type bound: `|∫ F| ≤ ∫ |F|`. -/
lemma eucNorm_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (F : Ω → Fin d → ℝ) (hF : ∀ i, Integrable (fun ω => F ω i) μ)
    (hn : Integrable (fun ω => eucNorm (F ω)) μ) :
    eucNorm (fun i => ∫ ω, F ω i ∂μ) ≤ ∫ ω, eucNorm (F ω) ∂μ := by
  set v : Fin d → ℝ := fun i => ∫ ω, F ω i ∂μ
  have hlin : dot v v = ∫ ω, dot (F ω) v ∂μ := by
    unfold dot
    rw [integral_finset_sum _ (fun i _ => (hF i).mul_const (v i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_right]
  have hint : Integrable (fun ω => dot (F ω) v) μ := by
    unfold dot
    exact integrable_finset_sum _ fun i _ => (hF i).mul_const (v i)
  have hle : dot v v ≤ (∫ ω, eucNorm (F ω) ∂μ) * eucNorm v := by
    rw [hlin, ← integral_mul_right]
    exact integral_mono hint (hn.mul_const _) fun ω => dot_le_eucNorm_mul _ _
  rcases eq_or_lt_of_le (eucNorm_nonneg v) with h0 | hpos
  · rw [← h0]; exact integral_nonneg fun ω => eucNorm_nonneg _
  · have hvv : dot v v = eucNorm v * eucNorm v := by
      rw [← eucNormSq_eq_dot]; unfold eucNorm; rw [Real.mul_self_sqrt (eucNormSq_nonneg v)]
    rw [hvv] at hle
    exact le_of_mul_le_mul_right hle hpos

end BaseWidth

section ThinFibre

variable {k n : ℕ}

/-- `K` has thin `F`-part: every point has `F`-coordinates within `R_F` of `a_F`. -/
def ThinF (K : CompactConvex (k + n)) (aF : Fin n → ℝ) (RF : ℝ) : Prop :=
  ∀ p ∈ K.carrier, eucNorm (fP p - aF) ≤ RF

lemma supp_append_le {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    supp K (Fin.append x y) ≤ supp K (Fin.append x 0) + dot y aF + RF * eucNorm y := by
  obtain ⟨p, hp, hpv⟩ := exists_mem_supp K (Fin.append x y)
  rw [← hpv, dot_comm, dot_append]
  have h1 := dot_le_supp K (Fin.append x 0) hp
  rw [dot_comm, dot_append, dot_zero_left, add_zero] at h1
  have h2 : dot y (fP p) ≤ dot y aF + RF * eucNorm y := by
    have h3 : dot y (fP p - aF) ≤ eucNorm y * eucNorm (fP p - aF) := dot_le_eucNorm_mul _ _
    rw [dot_sub_right] at h3
    nlinarith [hthin p hp, eucNorm_nonneg y]
  linarith

lemma le_supp_append {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    supp K (Fin.append x 0) + dot y aF - RF * eucNorm y ≤ supp K (Fin.append x y) := by
  obtain ⟨p, hp, hpv⟩ := exists_mem_supp K (Fin.append x 0)
  rw [← hpv]
  have h1 := dot_le_supp K (Fin.append x y) hp
  rw [dot_comm, dot_append] at h1
  rw [dot_comm, dot_append, dot_zero_left, add_zero]
  have h2 : dot y aF - RF * eucNorm y ≤ dot y (fP p) := by
    have h3 : |dot y (fP p - aF)| ≤ eucNorm y * eucNorm (fP p - aF) := abs_dot_le_eucNorm_mul _ _
    rw [dot_sub_right] at h3
    have := (abs_le.mp h3).1
    nlinarith [hthin p hp, eucNorm_nonneg y]
  linarith

/-- **Thin-fibre width estimate:** `|w_K(x, y) - w_P(x)| ≤ 2 R_F |y|`. -/
theorem abs_cw_append_sub_ewid_le {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    |cw K (Fin.append x y) - ewid K x| ≤ 2 * RF * eucNorm y := by
  have hneg : -(Fin.append x y) = Fin.append (-x) (-y) := (append_neg x y).symm
  have hneg0 : -(Fin.append x (0 : Fin n → ℝ)) = Fin.append (-x) 0 := by
    rw [← append_neg]; simp
  have a1 := supp_append_le hthin x y
  have a2 := le_supp_append hthin x y
  have b1 := supp_append_le hthin (-x) (-y)
  have b2 := le_supp_append hthin (-x) (-y)
  rw [dot_neg_left, eucNorm_neg] at b1 b2
  unfold ewid cw
  rw [hneg, hneg0]
  rw [abs_le]; constructor <;> linarith

end ThinFibre

section Weight

/-- Cone weight `ψ_s(a) = min 1 (max 0 (s (1 - a)))`. -/
noncomputable def coneWeight (s : ℕ) (a : ℝ) : ℝ := min 1 (max 0 ((s : ℝ) * (1 - a)))

lemma coneWeight_nonneg (s : ℕ) (a : ℝ) : 0 ≤ coneWeight s a :=
  le_min zero_le_one (le_max_left _ _)

lemma coneWeight_le_one (s : ℕ) (a : ℝ) : coneWeight s a ≤ 1 := min_le_left _ _

lemma coneWeight_eq_zero {s : ℕ} {a : ℝ} (ha : 1 ≤ a) : coneWeight s a = 0 := by
  unfold coneWeight
  have : (s : ℝ) * (1 - a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) (by linarith)
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma coneWeight_pos_imp {s : ℕ} {a : ℝ} (h : 0 < coneWeight s a) : a < 1 := by
  by_contra hc; push_neg at hc
  rw [coneWeight_eq_zero hc] at h; exact lt_irrefl _ h

lemma coneWeight_ge_half {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : a ≤ 1 - 1 / (2 * s)) :
    1 / 2 ≤ coneWeight s a := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold coneWeight
  have h1 : (1 : ℝ) / 2 ≤ (s : ℝ) * (1 - a) := by
    have : 1 / (2 * (s : ℝ)) ≤ 1 - a := by linarith
    have h2 : (s : ℝ) * (1 / (2 * s)) = 1 / 2 := by field_simp; ring
    calc (1 : ℝ) / 2 = (s : ℝ) * (1 / (2 * s)) := h2.symm
      _ ≤ (s : ℝ) * (1 - a) := mul_le_mul_of_nonneg_left this (by linarith)
  exact le_min (by norm_num) (le_trans h1 (le_max_right _ _))

lemma coneWeight_lipschitz (s : ℕ) (a b : ℝ) :
    |coneWeight s a - coneWeight s b| ≤ (s : ℝ) * |a - b| := by
  unfold coneWeight
  have h1 : |min 1 (max 0 ((s : ℝ) * (1 - a))) - min 1 (max 0 ((s : ℝ) * (1 - b)))| ≤
      |max 0 ((s : ℝ) * (1 - a)) - max 0 ((s : ℝ) * (1 - b))| := abs_min_sub_min_le_max _ _ _ _ |>.trans
        (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h2 : |max 0 ((s : ℝ) * (1 - a)) - max 0 ((s : ℝ) * (1 - b))| ≤
      |(s : ℝ) * (1 - a) - (s : ℝ) * (1 - b)| := abs_max_sub_max_le_max _ _ _ _ |>.trans
        (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h3 : |(s : ℝ) * (1 - a) - (s : ℝ) * (1 - b)| = (s : ℝ) * |a - b| := by
    rw [show (s : ℝ) * (1 - a) - (s : ℝ) * (1 - b) = (s : ℝ) * (b - a) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg s), abs_sub_comm]
  linarith

lemma continuous_coneWeight (s : ℕ) : Continuous (coneWeight s) := by
  unfold coneWeight
  exact continuous_const.min (continuous_const.max (continuous_const.mul
    (continuous_const.sub continuous_id)))

/-- If both weights vanish-or-not, the difference is supported where one argument is `< 1`. -/
lemma coneWeight_sub_eq_zero_of {s : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    coneWeight s a - coneWeight s b = 0 := by
  rw [coneWeight_eq_zero ha, coneWeight_eq_zero hb, sub_self]

end Weight


section ConeMatrix

open GaussianSteiner Matrix

variable {m : ℕ}

/-- Gaussian cone-moment matrix `N(K, t)_{ij} = ∫ ψ_s(w_K(z)/t) z_i z_j dγ(z)`. -/
noncomputable def coneMatrix (s : ℕ) (K : CompactConvex m) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∫ z, coneWeight s (cw K z / t) * (z i * z j) ∂stdGauss m

lemma continuous_coneWeight_cw (s : ℕ) (K : CompactConvex m) (t : ℝ) :
    Continuous (fun z : Fin m → ℝ => coneWeight s (cw K z / t)) :=
  (continuous_coneWeight s).comp ((continuous_cw K).div_const t)

lemma abs_mul_le_eucNormSq (z : Fin m → ℝ) (i j : Fin m) : |z i * z j| ≤ eucNormSq z := by
  have hi := abs_apply_le_eucNorm z i
  have hj := abs_apply_le_eucNorm z j
  rw [abs_mul, ← eucNorm_sq]
  nlinarith [abs_nonneg (z i), abs_nonneg (z j)]

/-- Integrability of `z ↦ φ(z) * (dot z a * dot z b)` for bounded continuous `φ`. -/
lemma integrable_bdd_mul_dot_dot {φ : (Fin m → ℝ) → ℝ} (hφc : Continuous φ)
    (hφb : ∀ z, |φ z| ≤ 1) (a b : Fin m → ℝ) :
    Integrable (fun z => φ z * (dot z a * dot z b)) (stdGauss m) := by
  refine ((integrable_eucNormSq_stdGauss m).mul_const (eucNorm a * eucNorm b)).mono'
    (hφc.mul ((continuous_dot_left a).mul (continuous_dot_left b))).aestronglyMeasurable ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := abs_dot_le_eucNorm_mul z a
    have h2 := abs_dot_le_eucNorm_mul z b
    have hz : eucNorm z * eucNorm z = eucNormSq z := by rw [← sq, eucNorm_sq]
    calc |φ z| * (|dot z a| * |dot z b|) ≤ 1 * ((eucNorm z * eucNorm a) * (eucNorm z * eucNorm b)) := by
          apply mul_le_mul (hφb z) (mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))) (by positivity) zero_le_one
      _ = eucNormSq z * (eucNorm a * eucNorm b) := by rw [← hz]; ring

lemma integrable_coneMatrix_entry (s : ℕ) (K : CompactConvex m) (t : ℝ) (i j : Fin m) :
    Integrable (fun z : Fin m → ℝ => coneWeight s (cw K z / t) * (z i * z j)) (stdGauss m) := by
  refine (integrable_eucNormSq_stdGauss m).mono'
    ((continuous_coneWeight_cw s K t).mul ((continuous_apply i).mul
      (continuous_apply j))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coneWeight_nonneg _ _)]
  calc coneWeight s (cw K z / t) * |z i * z j| ≤ 1 * eucNormSq z :=
        mul_le_mul (coneWeight_le_one _ _) (abs_mul_le_eucNormSq z i j) (abs_nonneg _) zero_le_one
    _ = eucNormSq z := one_mul _

/-- Bilinear form of the cone matrix: `⟨N a, b⟩ = ∫ ψ ⟨z, a⟩ ⟨z, b⟩ dγ`. -/
theorem dot_coneMatrix_mulVec (s : ℕ) (K : CompactConvex m) (t : ℝ) (a b : Fin m → ℝ) :
    dot (coneMatrix s K t *ᵥ a) b =
      ∫ z, coneWeight s (cw K z / t) * (dot z a * dot z b) ∂stdGauss m := by
  have hexp : ∀ z : Fin m → ℝ, coneWeight s (cw K z / t) * (dot z a * dot z b) =
      ∑ i : Fin m, ∑ j : Fin m, coneWeight s (cw K z / t) * (z i * z j) * a j * b i := by
    intro z
    unfold dot
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    ((integrable_coneMatrix_entry s K t i j).mul_const (a j)).mul_const (b i))]
  have hmv : ∀ i, (coneMatrix s K t *ᵥ a) i = ∑ j, coneMatrix s K t i j * a j := fun i => rfl
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ =>
    ((integrable_coneMatrix_entry s K t i j).mul_const (a j)).mul_const (b i))]
  rw [hmv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_right, integral_mul_right]
  rfl

lemma coneMatrix_symm (s : ℕ) (K : CompactConvex m) (t : ℝ) :
    (coneMatrix s K t).transpose = coneMatrix s K t := by
  ext i j
  simp only [Matrix.transpose_apply, coneMatrix]
  congr 1; funext z; ring

end ConeMatrix

section ConeIntegral

open GaussianSteiner

variable {k n : ℕ}

/-- Gaussian measure of the base sublevel set `G(s) = γ_k {x | w_P(x) ≤ s}`. -/
noncomputable def baseMass (K : CompactConvex (k + n)) (s : ℝ) : ℝ :=
  (stdGauss k {x | ewid K x ≤ s}).toReal

lemma measurableSet_ewid_le (K : CompactConvex (k + n)) (s : ℝ) :
    MeasurableSet {x : Fin k → ℝ | ewid K x ≤ s} :=
  measurableSet_le (continuous_ewid K).measurable measurable_const

/-- **Cone-integral bound.** If `Φ(x, y) ≥ 0` vanishes unless `w_P(x) ≤ s (1 + τ |y|)` and
`Φ(x, y) ≤ φ(y)`, then `∫ Φ ≤ G(s) ∫ φ(y) (1 + τ |y|)^k`, given the Gaussian dilation inequality
for the sublevel sets of `w_P`. -/
theorem coneIntegral_le (K : CompactConvex (k + n)) {s τ : ℝ} (hτ : 0 ≤ τ)
    (hdil : ∀ lam : ℝ, 1 ≤ lam → baseMass K (lam * s) ≤ lam ^ k * baseMass K s)
    (Φ : (Fin k → ℝ) × (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (hΦnn : ∀ p, 0 ≤ Φ p) (hΦint : Integrable Φ ((stdGauss k).prod (stdGauss n)))
    (hsupp : ∀ x y, Φ (x, y) ≠ 0 → ewid K x ≤ s * (1 + τ * eucNorm y))
    (hbd : ∀ x y, Φ (x, y) ≤ φ y)
    (hφint : Integrable (fun y => φ y * (1 + τ * eucNorm y) ^ k) (stdGauss n)) :
    ∫ p, Φ p ∂((stdGauss k).prod (stdGauss n)) ≤
      baseMass K s * ∫ y, φ y * (1 + τ * eucNorm y) ^ k ∂stdGauss n := by
  rw [integral_prod_symm _ hΦint, ← integral_mul_left]
  refine integral_mono hΦint.integral_prod_right (hφint.const_mul _) fun y => ?_
  have hφnn : 0 ≤ φ y := le_trans (hΦnn (0, y)) (hbd 0 y)
  set S : Set (Fin k → ℝ) := {x | ewid K x ≤ (1 + τ * eucNorm y) * s}
  have hSmeas : MeasurableSet S := measurableSet_ewid_le K _
  have hlam : 1 ≤ 1 + τ * eucNorm y := by nlinarith [eucNorm_nonneg y]
  have hinner : ∫ x, Φ (x, y) ∂stdGauss k ≤ ∫ x, S.indicator (fun _ => φ y) x ∂stdGauss k := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => hΦnn (x, y))
      ((integrable_const (φ y)).indicator hSmeas) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact hbd x y
    · rw [Set.indicator_of_not_mem hx]
      by_contra hc
      push_neg at hc
      apply hx
      have := hsupp x y (ne_of_gt (lt_of_le_of_lt (le_refl _) hc))
      change ewid K x ≤ (1 + τ * eucNorm y) * s
      linarith
  rw [integral_indicator_const _ hSmeas, smul_eq_mul] at hinner
  have hmass : (stdGauss k S).toReal ≤ (1 + τ * eucNorm y) ^ k * baseMass K s := hdil _ hlam
  calc ∫ x, Φ (x, y) ∂stdGauss k ≤ (stdGauss k S).toReal * φ y := hinner
    _ ≤ ((1 + τ * eucNorm y) ^ k * baseMass K s) * φ y :=
        mul_le_mul_of_nonneg_right hmass hφnn
    _ = baseMass K s * (φ y * (1 + τ * eucNorm y) ^ k) := by ring

end ConeIntegral

section Reference

open GaussianSteiner

variable {k n : ℕ}

/-- Reference weight `ψ̃(x) = ψ_k(w_P(x)/t)` (depends on the base coordinates only). -/
noncomputable def refWeight (K : CompactConvex (k + n)) (t : ℝ) (x : Fin k → ℝ) : ℝ :=
  coneWeight k (ewid K x / t)

/-- Reference mass `Z = ∫ ψ̃ dγ_k`. -/
noncomputable def refMass (K : CompactConvex (k + n)) (t : ℝ) : ℝ :=
  ∫ x, refWeight K t x ∂stdGauss k

lemma refWeight_nonneg (K : CompactConvex (k + n)) (t : ℝ) (x : Fin k → ℝ) :
    0 ≤ refWeight K t x := coneWeight_nonneg _ _

lemma refWeight_le_one (K : CompactConvex (k + n)) (t : ℝ) (x : Fin k → ℝ) :
    refWeight K t x ≤ 1 := coneWeight_le_one _ _

lemma continuous_refWeight (K : CompactConvex (k + n)) (t : ℝ) : Continuous (refWeight K t) :=
  (continuous_coneWeight k).comp ((continuous_ewid K).div_const t)

lemma integrable_refWeight (K : CompactConvex (k + n)) (t : ℝ) :
    Integrable (refWeight K t) (stdGauss k) := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_refWeight K t).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (refWeight_nonneg K t x)]
  exact refWeight_le_one K t x

lemma refMass_nonneg (K : CompactConvex (k + n)) (t : ℝ) : 0 ≤ refMass K t :=
  integral_nonneg fun x => refWeight_nonneg K t x

lemma ewid_lt_of_refWeight_ne_zero {K : CompactConvex (k + n)} {t : ℝ} (ht : 0 < t)
    {x : Fin k → ℝ} (h : refWeight K t x ≠ 0) : ewid K x < t := by
  have hpos : 0 < refWeight K t x := lt_of_le_of_ne (refWeight_nonneg K t x) (Ne.symm h)
  have := coneWeight_pos_imp hpos
  rwa [div_lt_one ht] at this

/-- `|ψ(w_K(x,y)/t) - ψ̃(x)| ≤ k (2 R_F / t) |y|`. -/
lemma abs_weight_sub_ref_le {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) {t : ℝ} (ht : 0 < t) (x : Fin k → ℝ) (y : Fin n → ℝ) :
    |coneWeight k (cw K (Fin.append x y) / t) - refWeight K t x| ≤
      (k : ℝ) * (2 * RF / t) * eucNorm y := by
  unfold refWeight
  refine le_trans (coneWeight_lipschitz k _ _) ?_
  rw [← sub_div, abs_div, abs_of_pos ht]
  have h := abs_cw_append_sub_ewid_le hthin x y
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  rw [div_le_iff₀ ht]
  calc |cw K (Fin.append x y) - ewid K x| ≤ 2 * RF * eucNorm y := h
    _ = 2 * RF / t * eucNorm y * t := by field_simp

/-- The weight difference is supported in `{w_P(x) ≤ t (1 + (2 R_F / t) |y|)}`. -/
lemma ewid_le_of_weight_sub_ref_ne_zero {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {RF : ℝ}
    (hthin : ThinF K aF RF) {t : ℝ} (ht : 0 < t) (x : Fin k → ℝ) (y : Fin n → ℝ)
    (h : coneWeight k (cw K (Fin.append x y) / t) - refWeight K t x ≠ 0) :
    ewid K x ≤ t * (1 + 2 * RF / t * eucNorm y) := by
  by_contra hc
  push_neg at hc
  have hexp : t * (1 + 2 * RF / t * eucNorm y) = t + 2 * RF * eucNorm y := by field_simp
  rw [hexp] at hc
  have hRFy : 0 ≤ 2 * RF * eucNorm y := by
    have := abs_cw_append_sub_ewid_le hthin x y
    linarith [abs_nonneg (cw K (Fin.append x y) - ewid K x)]
  have hcw := abs_cw_append_sub_ewid_le hthin x y
  have h1 : 1 ≤ ewid K x / t := by rw [le_div_iff₀ ht]; linarith
  have h2 : 1 ≤ cw K (Fin.append x y) / t := by
    rw [le_div_iff₀ ht]; linarith [(abs_le.mp hcw).1]
  apply h
  unfold refWeight
  exact coneWeight_sub_eq_zero_of h2 h1

/-- Gaussian bilinear second moment: `∫ ⟨y, f⟩ ⟨y, f'⟩ dγ_n = ⟨f, f'⟩`. -/
lemma integral_dot_mul_dot_stdGauss (f f' : Fin n → ℝ) :
    ∫ y, dot y f * dot y f' ∂stdGauss n = dot f f' := by
  have hint : ∀ i j : Fin n, Integrable (fun y : Fin n → ℝ => y i * y j) (stdGauss n) := by
    intro i j
    refine (integrable_eucNormSq_stdGauss n).mono'
      ((continuous_apply i).mul (continuous_apply j)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]; exact abs_mul_le_eucNormSq y i j
  have hexp : ∀ y : Fin n → ℝ, dot y f * dot y f' =
      ∑ i : Fin n, ∑ j : Fin n, (y i * y j) * (f i * f' j) := by
    intro y; unfold dot
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hint i j).mul_const _]
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => (hint i j).mul_const _]
  rw [Finset.sum_eq_single i]
  · rw [integral_mul_right]
    have : ∫ y : Fin n → ℝ, y i * y i ∂stdGauss n = 1 := by
      rw [← integral_coord_sq_stdGauss i]; congr 1; funext y; ring
    rw [this, one_mul]
  · intro j _ hji
    rw [integral_mul_right, integral_coord_mul_ne_stdGauss (Ne.symm hji), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma integral_dot_stdGauss (f : Fin n → ℝ) : ∫ y, dot y f ∂stdGauss n = 0 := by
  unfold dot
  rw [integral_finset_sum _ fun i _ => (integrable_coord_stdGauss i).mul_const _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_mul_right, integral_coord_stdGauss, zero_mul]

/-- **(R1)** `∫ ψ̃(x) ⟨y, f⟩ ⟨y, f'⟩ = Z ⟨f, f'⟩` on `γ_k ⊗ γ_n`. -/
lemma integral_ref_FF (K : CompactConvex (k + n)) (t : ℝ) (f f' : Fin n → ℝ) :
    ∫ p, refWeight K t p.1 * (dot p.2 f * dot p.2 f') ∂((stdGauss k).prod (stdGauss n)) =
      refMass K t * dot f f' := by
  rw [integral_prod_mul (fun x => refWeight K t x) (fun y => dot y f * dot y f'),
    integral_dot_mul_dot_stdGauss]
  rfl

/-- **(R2)** `∫ ψ̃(x) ⟨x, v⟩ ⟨y, f⟩ = 0` on `γ_k ⊗ γ_n`. -/
lemma integral_ref_EF (K : CompactConvex (k + n)) (t : ℝ) (v : Fin k → ℝ) (f : Fin n → ℝ) :
    ∫ p, refWeight K t p.1 * (dot p.1 v * dot p.2 f) ∂((stdGauss k).prod (stdGauss n)) = 0 := by
  have : (fun p : (Fin k → ℝ) × (Fin n → ℝ) => refWeight K t p.1 * (dot p.1 v * dot p.2 f)) =
      fun p => (refWeight K t p.1 * dot p.1 v) * dot p.2 f := by funext p; ring
  rw [this, integral_prod_mul (fun x => refWeight K t x * dot x v) (fun y => dot y f),
    integral_dot_stdGauss, mul_zero]

/-- **(R3)** `|∫ ψ̃(x) ⟨x, v⟩ ⟨x, v'⟩ dγ_k| ≤ Z (t / (2ρ))^2 |v| |v'|`. -/
lemma abs_integral_ref_EE_le {K : CompactConvex (k + n)} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v) (v v' : Fin k → ℝ) :
    |∫ x, refWeight K t x * (dot x v * dot x v') ∂stdGauss k| ≤
      refMass K t * ((t / (2 * ρ)) ^ 2 * (eucNorm v * eucNorm v')) := by
  have hint : Integrable (fun x => refWeight K t x * (dot x v * dot x v')) (stdGauss k) :=
    integrable_bdd_mul_dot_dot (continuous_refWeight K t)
      (fun x => by rw [abs_of_nonneg (refWeight_nonneg K t x)]; exact refWeight_le_one K t x) v v'
  refine le_trans (abs_integral_le_integral_abs) ?_
  unfold refMass
  rw [← integral_mul_right]
  refine integral_mono hint.abs ((integrable_refWeight K t).mul_const _) fun x => ?_
  dsimp only
  rw [abs_mul, abs_of_nonneg (refWeight_nonneg K t x)]
  by_cases h0 : refWeight K t x = 0
  · rw [h0]; simp
  · have hlt := ewid_lt_of_refWeight_ne_zero ht h0
    have hx : eucNorm x ≤ t / (2 * ρ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [hbase x]
    have hdd : |dot x v * dot x v'| ≤ (t / (2 * ρ)) ^ 2 * (eucNorm v * eucNorm v') := by
      rw [abs_mul]
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_eucNorm_mul x v'
      have hxn := eucNorm_nonneg x
      calc |dot x v| * |dot x v'| ≤ (eucNorm x * eucNorm v) * (eucNorm x * eucNorm v') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hxn (eucNorm_nonneg _))
        _ = eucNorm x ^ 2 * (eucNorm v * eucNorm v') := by ring
        _ ≤ (t / (2 * ρ)) ^ 2 * (eucNorm v * eucNorm v') := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
            exact pow_le_pow_left₀ hxn hx 2
    exact mul_le_mul_of_nonneg_left hdd (refWeight_nonneg K t x)

/-- `(1 - 1/(2k))^k ≥ 1/2` (Bernoulli). -/
lemma one_sub_inv_two_mul_pow_ge (hk : 1 ≤ k) : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * k)) ^ k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := one_add_mul_le_pow (a := -(1 / (2 * (k : ℝ)))) (by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith) k
  have heq : (1 : ℝ) + k * -(1 / (2 * k)) = 1 / 2 := by field_simp; ring
  rw [heq, ← sub_eq_add_neg] at hb
  exact hb

/-- **`G(t) ≤ 4 Z`**: the base sublevel mass at scale `t` is at most four times the reference mass. -/
theorem baseMass_le_four_refMass (K : CompactConvex (k + n)) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t)
    (hdil : ∀ s lam : ℝ, 0 ≤ s → 1 ≤ lam → baseMass K (lam * s) ≤ lam ^ k * baseMass K s) :
    baseMass K t ≤ 4 * refMass K t := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := 1 - 1 / (2 * k)
  have hc_pos : 0 < c := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    simp only [c]; linarith
  have hc_le : c ≤ 1 := by
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    simp only [c]; linarith
  have hpow := one_sub_inv_two_mul_pow_ge hk
  -- Step 1: `G(t) ≤ 2 G(c t)`
  have hstep1 : baseMass K t ≤ 2 * baseMass K (c * t) := by
    have hlam : 1 ≤ c⁻¹ := one_le_inv_iff₀.mpr ⟨hc_pos, hc_le⟩ |>.trans_eq' rfl
    have h := hdil (c * t) c⁻¹ (by positivity) hlam
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h
    have hcp : c⁻¹ ^ k ≤ 2 := by
      rw [inv_pow]
      have hck : 0 < c ^ k := pow_pos hc_pos k
      rw [inv_le_comm₀ hck (by norm_num)]
      linarith
    have hnn : 0 ≤ baseMass K (c * t) := ENNReal.toReal_nonneg
    calc baseMass K t ≤ c⁻¹ ^ k * baseMass K (c * t) := h
      _ ≤ 2 * baseMass K (c * t) := mul_le_mul_of_nonneg_right hcp hnn
  -- Step 2: `G(c t) ≤ 2 Z`
  have hstep2 : baseMass K (c * t) ≤ 2 * refMass K t := by
    have hmeas := measurableSet_ewid_le K (c * t)
    have hind : ∫ x, {x | ewid K x ≤ c * t}.indicator (fun _ => (1 / 2 : ℝ)) x ∂stdGauss k ≤
        refMass K t := by
      refine integral_mono ((integrable_const _).indicator hmeas) (integrable_refWeight K t)
        fun x => ?_
      by_cases hx : x ∈ {x | ewid K x ≤ c * t}
      · rw [Set.indicator_of_mem hx]
        unfold refWeight
        apply coneWeight_ge_half hk
        rw [div_le_iff₀ ht]
        exact hx
      · rw [Set.indicator_of_not_mem hx]; exact refWeight_nonneg K t x
    rw [integral_indicator_const _ hmeas, smul_eq_mul] at hind
    unfold baseMass
    linarith
  linarith

end Reference

section PairPerturbation

variable {k n : ℕ}

/-- Common hypotheses for comparing `N(K, t)` with `N(L, t')`. -/
structure PairHyp (K L : CompactConvex (k + n)) (aF : Fin n → ℝ) (ρ RF δ t t' : ℝ) : Prop where
  hk : 1 ≤ k
  hρ : 0 < ρ
  hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v
  hthin : ThinF K aF RF
  hH : EucHausdorffLe K L δ
  hδ : 0 ≤ δ
  hRF : 0 ≤ RF
  ht : 0 < t
  htt' : |t - t'| ≤ δ
  hδt : 400 * (k : ℝ) * δ ≤ t
  hRFt : 400 * (k : ℝ) * RF ≤ t
  htρ : t ≤ 51 / 100 * ρ

namespace PairHyp

variable {K L : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF δ t t' : ℝ}

lemma hk1 (h : PairHyp K L aF ρ RF δ t t') : (1 : ℝ) ≤ k := by exact_mod_cast h.hk

lemma δ_le (h : PairHyp K L aF ρ RF δ t t') : δ ≤ t / 400 := by
  have := h.hk1; have := h.hδ; nlinarith [h.hδt]

lemma RF_le (h : PairHyp K L aF ρ RF δ t t') : RF ≤ t / 400 := by
  have := h.hk1; have := h.hRF; nlinarith [h.hRFt]

lemma ht' (h : PairHyp K L aF ρ RF δ t t') : 0 < t' := by
  have := (abs_le.mp h.htt').2
  linarith [h.δ_le, h.ht]

lemma t'_ge (h : PairHyp K L aF ρ RF δ t t') : 399 / 400 * t ≤ t' := by
  have := (abs_le.mp h.htt').2
  linarith [h.δ_le]

lemma t'_le (h : PairHyp K L aF ρ RF δ t t') : t' ≤ t + δ := by
  have := (abs_le.mp h.htt').1
  linarith

lemma eucNorm_le_ewid (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) :
    eucNorm x ≤ ewid K x / (2 * ρ) := by
  rw [le_div_iff₀ (by linarith [h.hρ])]; nlinarith [h.hbase x]

/-- On the support of the weight change, `w_K(z) ≤ t + δ + 2 δ (|x| + |y|)`. -/
lemma cw_le_of_ne (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) (y : Fin n → ℝ)
    (hne : coneWeight k (cw L (Fin.append x y) / t') -
      coneWeight k (cw K (Fin.append x y) / t) ≠ 0) :
    cw K (Fin.append x y) ≤ t + δ + 2 * δ * (eucNorm x + eucNorm y) := by
  set z := Fin.append x y
  have hz := eucNorm_append_le x y
  have hdiff := abs_cw_sub_le h.hH z
  have hδz : 2 * δ * eucNorm z ≤ 2 * δ * (eucNorm x + eucNorm y) :=
    mul_le_mul_of_nonneg_left hz (by linarith [h.hδ])
  by_contra hc
  push_neg at hc
  have hKt : 1 ≤ cw K z / t := by
    rw [le_div_iff₀ h.ht]; nlinarith [h.hδ, eucNorm_nonneg x, eucNorm_nonneg y]
  have hLt : 1 ≤ cw L z / t' := by
    rw [le_div_iff₀ h.ht']
    have := (abs_le.mp hdiff).2
    linarith [h.t'_le]
  exact hne (coneWeight_sub_eq_zero_of hLt hKt)

/-- **Support of the pair weight change:**
`w_P(x) ≤ t (1 + 1/(200 k)) + 5 (δ + R_F) |y|`. -/
lemma ewid_le_of_ne (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) (y : Fin n → ℝ)
    (hne : coneWeight k (cw L (Fin.append x y) / t') -
      coneWeight k (cw K (Fin.append x y) / t) ≠ 0) :
    ewid K x ≤ t * (1 + 1 / (200 * k)) + 5 * (δ + RF) * eucNorm y := by
  have hcw := h.cw_le_of_ne x y hne
  have hthin := abs_cw_append_sub_ewid_le h.hthin x y
  have hE : ewid K x ≤ cw K (Fin.append x y) + 2 * RF * eucNorm y := by
    linarith [(abs_le.mp hthin).1]
  have hk1 := h.hk1
  have hx := h.hbase x
  have hρ := h.hρ
  have hy := eucNorm_nonneg y
  have hxn := eucNorm_nonneg x
  have hδ := h.hδ
  have hRF := h.hRF
  have ht := h.ht
  set E := ewid K x
  set X := (δ + RF) * eucNorm y
  have hX : 0 ≤ X := mul_nonneg (by linarith) hy
  -- `800 k δ |x| ≤ (51/100) E`
  have h8 : 800 * (k : ℝ) * δ * eucNorm x ≤ 51 / 100 * E := by
    have h1 : 400 * (k : ℝ) * δ ≤ 51 / 100 * ρ := le_trans h.hδt h.htρ
    have h2 : 400 * (k : ℝ) * δ * (2 * eucNorm x) ≤ 51 / 100 * ρ * (2 * eucNorm x) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  have hE1 : E ≤ t + δ + 2 * X + 2 * δ * eucNorm x := by
    have : 2 * RF * eucNorm y + 2 * δ * eucNorm y = 2 * X := by simp only [X]; ring
    nlinarith
  have hk0 : (0 : ℝ) < k := by linarith
  -- `(400 k - 0.51) E ≤ (400 k + 1) t + 800 k X`
  have hE2 : (400 * (k : ℝ) - 51 / 100) * E ≤ (400 * k + 1) * t + 800 * k * X := by
    have h3 : 400 * (k : ℝ) * E ≤ 400 * k * (t + δ + 2 * X + 2 * δ * eucNorm x) :=
      mul_le_mul_of_nonneg_left hE1 (by linarith)
    nlinarith [h.hδt]
  have hA : (0 : ℝ) < 400 * k - 51 / 100 := by linarith
  have htarget : 200 * (k : ℝ) * E ≤ (200 * k + 1) * t + 1000 * k * X := by
    have h4 : (400 * (k : ℝ) - 51 / 100) * (200 * k * E) ≤
        (400 * (k : ℝ) - 51 / 100) * ((200 * k + 1) * t + 1000 * k * X) := by
      have h5 : 200 * (k : ℝ) * ((400 * k - 51 / 100) * E) ≤
          200 * k * ((400 * k + 1) * t + 800 * k * X) :=
        mul_le_mul_of_nonneg_left hE2 (by linarith)
      have h6 : 200 * (k : ℝ) * ((400 * k + 1) * t + 800 * k * X) ≤
          (400 * (k : ℝ) - 51 / 100) * ((200 * k + 1) * t + 1000 * k * X) := by
        nlinarith [mul_nonneg hk0.le ht.le, mul_nonneg hk0.le hX, mul_nonneg (mul_nonneg hk0.le hk0.le) hX]
      nlinarith
    exact le_of_mul_le_mul_left h4 hA
  have hgoal : t * (1 + 1 / (200 * k)) + 5 * (δ + RF) * eucNorm y =
      ((200 * k + 1) * t + 1000 * k * X) / (200 * k) := by
    simp only [X]; field_simp; ring
  rw [hgoal, le_div_iff₀ (by linarith)]
  linarith

lemma eucNorm_le_of_ne (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) (y : Fin n → ℝ)
    (hne : coneWeight k (cw L (Fin.append x y) / t') -
      coneWeight k (cw K (Fin.append x y) / t) ≠ 0) :
    eucNorm x ≤ 2563 / 10000 + 64 / 10000 * eucNorm y := by
  have h1 := h.ewid_le_of_ne x y hne
  have h2 := h.eucNorm_le_ewid x
  have hρ := h.hρ
  have hy := eucNorm_nonneg y
  have hk1 := h.hk1
  rw [le_div_iff₀ (by linarith)] at h2
  have hinv : 1 / (200 * (k : ℝ)) ≤ 1 / 200 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have htt : t * (1 + 1 / (200 * k)) ≤ 201 / 200 * t := by nlinarith [h.ht]
  have hδρ : δ + RF ≤ 51 / 20000 * ρ := by linarith [h.δ_le, h.RF_le, h.htρ]
  have h3 : eucNorm x * (2 * ρ) ≤ (2563 / 10000 + 64 / 10000 * eucNorm y) * (2 * ρ) := by
    nlinarith [mul_le_mul_of_nonneg_right hδρ hy, h.htρ]
  exact le_of_mul_le_mul_right h3 (by linarith)

/-- **Size of the pair weight change:** `|ψ(w_L(z)/t') - ψ(w_K(z)/t)| ≤ k (δ/t) (2 + 3 |y|)`. -/
lemma abs_weight_pair_le (h : PairHyp K L aF ρ RF δ t t') (x : Fin k → ℝ) (y : Fin n → ℝ) :
    |coneWeight k (cw L (Fin.append x y) / t') - coneWeight k (cw K (Fin.append x y) / t)| ≤
      (k : ℝ) * (δ / t) * (2 + 3 * eucNorm y) := by
  by_cases hne : coneWeight k (cw L (Fin.append x y) / t') -
      coneWeight k (cw K (Fin.append x y) / t) = 0
  · rw [hne, abs_zero]
    have : 0 ≤ δ / t := div_nonneg h.hδ h.ht.le
    have := eucNorm_nonneg y
    positivity
  set z := Fin.append x y
  have hcw := h.cw_le_of_ne x y hne
  have hxb := h.eucNorm_le_of_ne x y hne
  have hdiff := abs_cw_sub_le h.hH z
  have hz := eucNorm_append_le x y
  have ht := h.ht
  have ht' := h.ht'
  have ht'ge := h.t'_ge
  have hcwK := cw_nonneg K z
  refine le_trans (coneWeight_lipschitz k _ _) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  have hsplit : cw L z / t' - cw K z / t =
      (cw L z - cw K z) / t' + cw K z * (t - t') / (t * t') := by
    field_simp; ring
  rw [hsplit]
  have hA : |(cw L z - cw K z) / t'| ≤ 2 * δ * (eucNorm x + eucNorm y) / t' := by
    rw [abs_div, abs_of_pos ht']
    apply div_le_div_of_nonneg_right _ ht'.le
    rw [abs_sub_comm]
    exact le_trans hdiff (mul_le_mul_of_nonneg_left hz (by linarith [h.hδ]))
  have hB : |cw K z * (t - t') / (t * t')| ≤
      (t + δ + 2 * δ * (eucNorm x + eucNorm y)) * δ / (t * t') := by
    rw [abs_div, abs_mul, abs_of_nonneg hcwK, abs_of_pos (mul_pos ht ht')]
    apply div_le_div_of_nonneg_right _ (mul_pos ht ht').le
    exact mul_le_mul hcw h.htt' (abs_nonneg _) (by nlinarith [h.hδ, eucNorm_nonneg x, eucNorm_nonneg y])
  refine le_trans (abs_add _ _) (le_trans (add_le_add hA hB) ?_)
  have hy := eucNorm_nonneg y
  have hx := eucNorm_nonneg x
  have hδ := h.hδ
  have hδt := h.δ_le
  rw [div_add_div _ _ ht'.ne' (mul_pos ht ht').ne', div_le_iff₀ (mul_pos ht' (mul_pos ht ht'))]
  have e1 : δ / t * (2 + 3 * eucNorm y) * (t' * (t * t')) =
      δ * (2 + 3 * eucNorm y) * t' * t' := by field_simp; ring
  rw [e1]
  have hS : eucNorm x + eucNorm y ≤ 2563 / 10000 + 10064 / 10000 * eucNorm y := by linarith
  have hlhs : 2 * δ * (eucNorm x + eucNorm y) * (t * t') +
      t' * ((t + δ + 2 * δ * (eucNorm x + eucNorm y)) * δ) =
      δ * t' * (2 * (eucNorm x + eucNorm y) * t + t + δ + 2 * δ * (eucNorm x + eucNorm y)) := by ring
  rw [hlhs]
  have hinner : 2 * (eucNorm x + eucNorm y) * t + t + δ + 2 * δ * (eucNorm x + eucNorm y) ≤
      (2 + 3 * eucNorm y) * t' := by
    have hδS : 2 * δ * (eucNorm x + eucNorm y) ≤ 2 * (t / 400) * (eucNorm x + eucNorm y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hδt' : 0 ≤ δ * t' := mul_nonneg hδ ht'.le
  calc δ * t' * (2 * (eucNorm x + eucNorm y) * t + t + δ + 2 * δ * (eucNorm x + eucNorm y))
      ≤ δ * t' * ((2 + 3 * eucNorm y) * t') := mul_le_mul_of_nonneg_left hinner hδt'
    _ = δ * (2 + 3 * eucNorm y) * t' * t' := by ring

end PairHyp

end PairPerturbation

section Equivariance

open GaussianSteiner Matrix

variable {m : ℕ}

lemma cw_orthImageCC (Q : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) (K : CompactConvex m) (u : Fin m → ℝ) :
    cw (orthImageCC Q K) u = cw K (Q.symm u) := by
  unfold cw
  rw [supp_orthImageCC Q hQ, supp_orthImageCC Q hQ, map_neg]

lemma dot_orth_of_eucNormSq (Q : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) (x y : Fin m → ℝ) : dot (Q x) (Q y) = dot x y := by
  have h := hQ (x + y)
  rw [map_add, eucNormSq_add, eucNormSq_add, hQ x, hQ y] at h; linarith

/-- **Equivariance:** `⟨N(Q K) a, b⟩ = ⟨N(K) Q⁻¹ a, Q⁻¹ b⟩` for orthogonal `Q`. -/
theorem dot_coneMatrix_orth (s : ℕ) (Q : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hQ : ∀ x, eucNormSq (Q x) = eucNormSq x) (K : CompactConvex m) (t : ℝ) (a b : Fin m → ℝ) :
    dot (coneMatrix s (orthImageCC Q K) t *ᵥ a) b =
      dot (coneMatrix s K t *ᵥ Q.symm a) (Q.symm b) := by
  have hQs : ∀ x, eucNormSq (Q.symm x) = eucNormSq x := fun x => by
    have h := hQ (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
  rw [dot_coneMatrix_mulVec, dot_coneMatrix_mulVec]
  simp_rw [cw_orthImageCC Q hQ K]
  have hmp := measurePreserving_orth_stdGauss Q.symm hQs
  have hdot : ∀ g c : Fin m → ℝ, dot g c = dot (Q.symm g) (Q.symm c) := fun g c =>
    (dot_orth_of_eucNormSq Q.symm hQs g c).symm
  have hcomp : (fun z : Fin m → ℝ => coneWeight s (cw K (Q.symm z) / t) * (dot z a * dot z b)) =
      fun z => (fun g : Fin m → ℝ => coneWeight s (cw K g / t) *
        (dot g (Q.symm a) * dot g (Q.symm b))) (Q.symm z) := by
    funext z; dsimp only; rw [hdot z a, hdot z b]
  rw [hcomp]
  exact mp_integral_comp hmp ((continuous_coneWeight_cw s K t).mul
    ((continuous_dot_left _).mul (continuous_dot_left _))).aestronglyMeasurable

end Equivariance

section Moments

open GaussianSteiner

variable {k n : ℕ}

lemma one_add_mul_pow_le_exp {τ r : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) (p : ℕ) :
    (1 + τ * r) ^ p ≤ Real.exp (p * τ * r) := by
  have h := Real.add_one_le_exp (τ * r)
  calc (1 + τ * r) ^ p ≤ (Real.exp (τ * r)) ^ p :=
        pow_le_pow_left₀ (by positivity) (by linarith) p
    _ = Real.exp (p * τ * r) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Tilted Cauchy–Schwarz:** `∫ A(y) (1 + τ|y|)^p ≤ √(∫ A²) √2` when `n (2 P τ)^2 ≤ 1/4`, `p ≤ P`. -/
theorem integral_mul_tilt_le (hn : 1 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ) {p P : ℕ} (hpP : p ≤ P)
    (hsmall : (n : ℝ) * (2 * P * τ) ^ 2 ≤ 1 / 4)
    {A : (Fin n → ℝ) → ℝ} (hAc : Continuous A) (hA0 : ∀ y, 0 ≤ A y)
    (hA2 : Integrable (fun y => A y ^ 2) (stdGauss n)) :
    Integrable (fun y => A y * (1 + τ * eucNorm y) ^ p) (stdGauss n) ∧
      ∫ y, A y * (1 + τ * eucNorm y) ^ p ∂stdGauss n ≤
        Real.sqrt (∫ y, A y ^ 2 ∂stdGauss n) * Real.sqrt 2 := by
  set B : (Fin n → ℝ) → ℝ := fun y => Real.exp (P * τ * eucNorm y)
  have hBc : Continuous B := (continuous_const.mul continuous_eucNorm).rexp
  have hB0 : ∀ y, 0 ≤ B y := fun y => (Real.exp_pos _).le
  have hB2eq : (fun y => B y ^ 2) = fun y => Real.exp ((2 * P * τ) * eucNorm y) := by
    funext y; simp only [B]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hB2 : Integrable (fun y => B y ^ 2) (stdGauss n) := by
    rw [hB2eq]; exact GaussianTools.integrable_exp_mul_eucNorm n _
  have hAB : Integrable (fun y => A y * B y) (stdGauss n) := by
    refine ((hA2.add hB2).div_const 2).mono' (hAc.mul hBc).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA0 y) (hB0 y))]
    show A y * B y ≤ (A y ^ 2 + B y ^ 2) / 2
    nlinarith [sq_nonneg (A y - B y)]
  have hpt : ∀ y, A y * (1 + τ * eucNorm y) ^ p ≤ A y * B y := by
    intro y
    apply mul_le_mul_of_nonneg_left _ (hA0 y)
    refine le_trans (one_add_mul_pow_le_exp hτ (eucNorm_nonneg y) p) ?_
    apply Real.exp_le_exp.mpr
    have h1 : (p : ℝ) ≤ P := by exact_mod_cast hpP
    have h2 := eucNorm_nonneg y
    have h3 : 0 ≤ τ * eucNorm y := mul_nonneg hτ h2
    have h4 : (p : ℝ) * (τ * eucNorm y) ≤ P * (τ * eucNorm y) := mul_le_mul_of_nonneg_right h1 h3
    linarith [show (p : ℝ) * τ * eucNorm y = p * (τ * eucNorm y) by ring,
      show (P : ℝ) * τ * eucNorm y = P * (τ * eucNorm y) by ring]
  have hint : Integrable (fun y => A y * (1 + τ * eucNorm y) ^ p) (stdGauss n) := by
    refine hAB.mono' (hAc.mul ((continuous_const.add
      (continuous_const.mul continuous_eucNorm)).pow p)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA0 y) (pow_nonneg (by
      have := eucNorm_nonneg y; positivity) p))]
    exact hpt y
  refine ⟨hint, ?_⟩
  have hcs := GaussianTools.integral_mul_le_sqrt_mul_sqrt hAc.aestronglyMeasurable
    hBc.aestronglyMeasurable hA0 hB0 hA2 hB2
  have hB2le : ∫ y, B y ^ 2 ∂stdGauss n ≤ 2 := by
    rw [hB2eq]; exact GaussianTools.integral_exp_mul_eucNorm_le_two hn hsmall
  calc ∫ y, A y * (1 + τ * eucNorm y) ^ p ∂stdGauss n ≤ ∫ y, A y * B y ∂stdGauss n :=
        integral_mono hint hAB hpt
    _ ≤ Real.sqrt (∫ y, A y ^ 2 ∂stdGauss n) * Real.sqrt (∫ y, B y ^ 2 ∂stdGauss n) := hcs
    _ ≤ Real.sqrt (∫ y, A y ^ 2 ∂stdGauss n) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB2le) (Real.sqrt_nonneg _)

/-- Integrability from a quadratic bound. -/
lemma integrable_of_le_eucNormSq {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ z, |g z| ≤ C * eucNormSq z) : Integrable g (stdGauss m) := by
  refine ((integrable_eucNormSq_stdGauss m).const_mul C).mono' hg.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]; exact hC z

end Moments

section PertIntegral

open GaussianSteiner

variable {k n : ℕ}

/-- **Generic perturbation integral bound on `ℝ^(k+n)`.** -/
theorem pertIntegral_le (K : CompactConvex (k + n)) {s τ η A₀ A₁ : ℝ} (hτ : 0 ≤ τ)
    (hη : 0 ≤ η) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hdil : ∀ lam : ℝ, 1 ≤ lam → baseMass K (lam * s) ≤ lam ^ k * baseMass K s)
    (ε Ψ : (Fin (k + n) → ℝ) → ℝ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    (hint : Integrable (fun z => |ε z| * Ψ z) (stdGauss (k + n)))
    (hεbd : ∀ x y, |ε (Fin.append x y)| ≤ (k : ℝ) * η * (A₀ + A₁ * eucNorm y))
    (hεsupp : ∀ x y, ε (Fin.append x y) ≠ 0 → ewid K x ≤ s * (1 + τ * eucNorm y))
    (χ : (Fin n → ℝ) → ℝ) (hχ0 : ∀ y, 0 ≤ χ y)
    (hΨχ : ∀ x y, ewid K x ≤ s * (1 + τ * eucNorm y) → Ψ (Fin.append x y) ≤ χ y)
    (hχint : Integrable (fun y => (A₀ + A₁ * eucNorm y) * χ y * (1 + τ * eucNorm y) ^ k)
      (stdGauss n)) :
    ∫ z, |ε z| * Ψ z ∂stdGauss (k + n) ≤
      baseMass K s * ((k : ℝ) * η *
        ∫ y, (A₀ + A₁ * eucNorm y) * χ y * (1 + τ * eucNorm y) ^ k ∂stdGauss n) := by
  have hmp := GaussianTools.measurePreserving_append k n
  rw [← mp_integral_comp hmp hint.aestronglyMeasurable]
  set Φ : (Fin k → ℝ) × (Fin n → ℝ) → ℝ := fun p => |ε (Fin.append p.1 p.2)| * Ψ (Fin.append p.1 p.2)
  have hΦint : Integrable Φ ((stdGauss k).prod (stdGauss n)) :=
    GaussianTools.integrable_stdGauss_append_iff.mp hint
  have hcoef0 : ∀ y : Fin n → ℝ, 0 ≤ (k : ℝ) * η * (A₀ + A₁ * eucNorm y) := fun y => by
    have := eucNorm_nonneg y; positivity
  have h := coneIntegral_le K hτ hdil Φ (fun y => (k : ℝ) * η * (A₀ + A₁ * eucNorm y) * χ y)
    (fun p => mul_nonneg (abs_nonneg _) (hΨ0 _)) hΦint
    (fun x y hne => by
      apply hεsupp x y
      intro h0; apply hne; simp only [Φ]; rw [h0, abs_zero, zero_mul])
    (fun x y => by
      simp only [Φ]
      by_cases h0 : ε (Fin.append x y) = 0
      · rw [h0, abs_zero, zero_mul]; exact mul_nonneg (hcoef0 y) (hχ0 y)
      · have hs := hεsupp x y h0
        exact mul_le_mul (hεbd x y) (hΨχ x y hs) (hΨ0 _) (hcoef0 y))
    (by
      have := hχint.const_mul ((k : ℝ) * η)
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring)
  refine le_trans h (le_of_eq ?_)
  congr 1
  rw [← integral_mul_left]
  congr 1; funext y; ring

end PertIntegral

section FrameBlocks

open GaussianSteiner Matrix

variable {k n : ℕ}

lemma dot_append_zero_left (z : Fin (k + n) → ℝ) (f : Fin n → ℝ) :
    dot z (Fin.append (0 : Fin k → ℝ) f) = dot (fP z) f := by
  rw [dot_comm, dot_append, dot_zero_left, zero_add, dot_comm]

lemma dot_append_zero_right (z : Fin (k + n) → ℝ) (v : Fin k → ℝ) :
    dot z (Fin.append v (0 : Fin n → ℝ)) = dot (eP z) v := by
  rw [dot_comm, dot_append, dot_zero_left, add_zero, dot_comm]

lemma cw_eq_width {m : ℕ} (K : CompactConvex m) (u : Fin m → ℝ) :
    cw K u = IntrinsicWidths.width K u := rfl

lemma eucNorm_append_zero (x : Fin k → ℝ) : eucNorm (Fin.append x (0 : Fin n → ℝ)) = eucNorm x := by
  unfold eucNorm; rw [eucNormSq_append]; simp [eucNormSq]

/-- `w_P(x) ≤ W |x|` for some `W ≥ 0`. -/
lemma exists_ewid_le (K : CompactConvex (k + n)) : ∃ W : ℝ, 0 ≤ W ∧ ∀ x, ewid K x ≤ W * eucNorm x := by
  obtain ⟨R, hR0, hR⟩ := IntrinsicWidths.exists_eucNorm_bound K
  refine ⟨2 * R, by linarith, fun x => ?_⟩
  have := IntrinsicWidths.width_le_of_eucNorm_bound K hR (Fin.append x 0)
  unfold ewid; rw [cw_eq_width]; rwa [eucNorm_append_zero] at this

lemma baseMass_dilate (K : CompactConvex (k + n)) (s : ℝ) {lam : ℝ} (hlam : 1 ≤ lam) :
    baseMass K (lam * s) ≤ lam ^ k * baseMass K s :=
  GaussianTools.stdGauss_sublevel_dilate_le (continuous_ewid K).measurable
    (fun a x ha => by rw [ewid_smul, abs_of_nonneg ha]) s hlam

lemma baseMass_nonneg (K : CompactConvex (k + n)) (s : ℝ) : 0 ≤ baseMass K s :=
  ENNReal.toReal_nonneg

/-- Reference perturbation `ε(z) = ψ(w_K(z)/t) - ψ̃(z_E)`. -/
noncomputable def refEps (K : CompactConvex (k + n)) (t : ℝ) (z : Fin (k + n) → ℝ) : ℝ :=
  coneWeight k (cw K z / t) - refWeight K t (eP z)

lemma continuous_eP : Continuous (eP (k := k) (n := n)) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_fP : Continuous (fP (k := k) (n := n)) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_refEps (K : CompactConvex (k + n)) (t : ℝ) : Continuous (refEps K t) :=
  (continuous_coneWeight_cw k K t).sub ((continuous_refWeight K t).comp continuous_eP)

lemma abs_refEps_le_one (K : CompactConvex (k + n)) (t : ℝ) (z : Fin (k + n) → ℝ) :
    |refEps K t z| ≤ 1 := by
  unfold refEps
  have h1 := coneWeight_nonneg k (cw K z / t)
  have h2 := coneWeight_le_one k (cw K z / t)
  have h3 := refWeight_nonneg K t (eP z)
  have h4 := refWeight_le_one K t (eP z)
  rw [abs_le]; constructor <;> linarith

/-- Hypotheses of the cone-frame block estimates. -/
structure FrameHyp (K : CompactConvex (k + n)) (aF : Fin n → ℝ) (ρ RF t : ℝ) : Prop where
  hk : 1 ≤ k
  hn : 1 ≤ n
  hρ : 0 < ρ
  hbase : ∀ v, 2 * ρ * eucNorm v ≤ ewid K v
  hthin : ThinF K aF RF
  hRF : 0 ≤ RF
  ht : 0 < t
  htρ : t ≤ 51 / 100 * ρ
  hsmall : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (2 * RF / t)) ^ 2 ≤ 1 / 4

namespace FrameHyp

variable {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}

lemma hτ (h : FrameHyp K aF ρ RF t) : 0 ≤ 2 * RF / t := div_nonneg (by linarith [h.hRF]) h.ht.le

/-- The bilinear form split into reference and perturbation. -/
lemma bilin_split (h : FrameHyp K aF ρ RF t) (a b : Fin (k + n) → ℝ) :
    dot (coneMatrix k K t *ᵥ a) b =
      (∫ z, refWeight K t (eP z) * (dot z a * dot z b) ∂stdGauss (k + n)) +
        ∫ z, refEps K t z * (dot z a * dot z b) ∂stdGauss (k + n) := by
  have hI1 : Integrable (fun z => refWeight K t (eP z) * (dot z a * dot z b)) (stdGauss (k + n)) :=
    integrable_bdd_mul_dot_dot ((continuous_refWeight K t).comp continuous_eP)
      (fun z => by
        show |refWeight K t (eP z)| ≤ 1
        rw [abs_of_nonneg (refWeight_nonneg _ _ _)]; exact refWeight_le_one _ _ _) a b
  have hI2 : Integrable (fun z => refEps K t z * (dot z a * dot z b)) (stdGauss (k + n)) :=
    integrable_bdd_mul_dot_dot (continuous_refEps K t) (abs_refEps_le_one K t) a b
  rw [dot_coneMatrix_mulVec, ← integral_add hI1 hI2]
  congr 1; funext z; unfold refEps; ring

/-- Product form of a reference integral. -/
lemma ref_integral_prod (g : (Fin (k + n) → ℝ) → ℝ) (hg : AEStronglyMeasurable g (stdGauss (k + n))) :
    ∫ z, g z ∂stdGauss (k + n) =
      ∫ p, g (Fin.append p.1 p.2) ∂((stdGauss k).prod (stdGauss n)) :=
  (mp_integral_comp (GaussianTools.measurePreserving_append k n) hg).symm

/-- Bound on the perturbation part of the bilinear form. -/
lemma abs_eps_part_le (h : FrameHyp K aF ρ RF t) (a b : Fin (k + n) → ℝ)
    (Ψ : (Fin (k + n) → ℝ) → ℝ) (hΨc : Continuous Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    (hΨ : ∀ z, |dot z a * dot z b| ≤ Ψ z) {C : ℝ} (hΨC : ∀ z, Ψ z ≤ C * eucNormSq z)
    (χ : (Fin n → ℝ) → ℝ) (hχ0 : ∀ y, 0 ≤ χ y)
    (hΨχ : ∀ x y, ewid K x ≤ t * (1 + 2 * RF / t * eucNorm y) → Ψ (Fin.append x y) ≤ χ y)
    (hχint : Integrable (fun y => (0 + 1 * eucNorm y) * χ y * (1 + 2 * RF / t * eucNorm y) ^ k)
      (stdGauss n)) :
    |∫ z, refEps K t z * (dot z a * dot z b) ∂stdGauss (k + n)| ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) *
        ∫ y, (0 + 1 * eucNorm y) * χ y * (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n) := by
  have hint : Integrable (fun z => |refEps K t z| * Ψ z) (stdGauss (k + n)) := by
    refine integrable_of_le_eucNormSq ((continuous_refEps K t).abs.mul hΨc) (C := C) fun z => ?_
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hΨ0 z))]
    calc |refEps K t z| * Ψ z ≤ 1 * Ψ z :=
          mul_le_mul_of_nonneg_right (abs_refEps_le_one K t z) (hΨ0 z)
      _ ≤ C * eucNormSq z := by rw [one_mul]; exact hΨC z
  refine le_trans (abs_integral_le_integral_abs) ?_
  refine le_trans (integral_mono (integrable_bdd_mul_dot_dot (continuous_refEps K t)
    (abs_refEps_le_one K t) a b).abs hint fun z => ?_) ?_
  · dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΨ z) (abs_nonneg _)
  refine pertIntegral_le K h.hτ h.hτ le_rfl zero_le_one (fun lam hlam => baseMass_dilate K t hlam)
    (refEps K t) Ψ hΨ0 hint ?_ ?_ χ hχ0 hΨχ hχint
  · intro x y
    have := abs_weight_sub_ref_le h.hthin h.ht x y
    unfold refEps; rw [eP_append]; linarith
  · intro x y hne
    have := ewid_le_of_weight_sub_ref_ne_zero h.hthin h.ht x y (by
      unfold refEps at hne; rwa [eP_append] at hne)
    exact this

end FrameHyp

end FrameBlocks

section FrameBlockBounds

open GaussianSteiner Matrix

variable {k n : ℕ} {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}

namespace FrameHyp

lemma eucNorm_fP_le (z : Fin (k + n) → ℝ) : eucNorm (fP z) ≤ eucNorm z := by
  conv_rhs => rw [← append_eP_fP z]
  exact eucNorm_le_append_right _ _

lemma eucNorm_eP_le (z : Fin (k + n) → ℝ) : eucNorm (eP z) ≤ eucNorm z := by
  conv_rhs => rw [← append_eP_fP z]
  exact eucNorm_le_append_left _ _

lemma eucNorm_sq_eq (z : Fin (k + n) → ℝ) : eucNorm z * eucNorm z = eucNormSq z := by
  rw [← sq, eucNorm_sq]

/-- Tilted moment with `P = k + 2`. -/
lemma tilt (h : FrameHyp K aF ρ RF t) {p : ℕ} (hp : p ≤ k + 2)
    {A : (Fin n → ℝ) → ℝ} (hAc : Continuous A) (hA0 : ∀ y, 0 ≤ A y)
    (hA2 : Integrable (fun y => A y ^ 2) (stdGauss n)) :
    Integrable (fun y => A y * (1 + 2 * RF / t * eucNorm y) ^ p) (stdGauss n) ∧
      ∫ y, A y * (1 + 2 * RF / t * eucNorm y) ^ p ∂stdGauss n ≤
        Real.sqrt (∫ y, A y ^ 2 ∂stdGauss n) * Real.sqrt 2 :=
  integral_mul_tilt_le h.hn h.hτ hp h.hsmall hAc hA0 hA2

lemma eucNorm_le_of_supp (h : FrameHyp K aF ρ RF t) {x : Fin k → ℝ} {y : Fin n → ℝ}
    (hs : ewid K x ≤ t * (1 + 2 * RF / t * eucNorm y)) :
    eucNorm x ≤ t / (2 * ρ) * (1 + 2 * RF / t * eucNorm y) := by
  have h1 := h.hbase x
  have hρ := h.hρ
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

lemma one_add_tau_nonneg (h : FrameHyp K aF ρ RF t) (y : Fin n → ℝ) :
    0 ≤ 1 + 2 * RF / t * eucNorm y := by
  have := mul_nonneg h.hτ (eucNorm_nonneg y); linarith

/-- **(FF) block:** `|⟨N(0,f),(0,f')⟩ - Z⟨f,f'⟩| ≤ G k τ √(n(n+2)(n+4)) √2 |f||f'|`. -/
theorem frame_FF (h : FrameHyp K aF ρ RF t) (f f' : Fin n → ℝ) :
    |dot (coneMatrix k K t *ᵥ Fin.append 0 f) (Fin.append 0 f') - refMass K t * dot f f'| ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) *
        (Real.sqrt (n * (n + 2) * (n + 4)) * Real.sqrt 2 * (eucNorm f * eucNorm f'))) := by
  rw [h.bilin_split]
  have href : ∫ z, refWeight K t (eP z) * (dot z (Fin.append 0 f) * dot z (Fin.append 0 f'))
      ∂stdGauss (k + n) = refMass K t * dot f f' := by
    simp_rw [dot_append_zero_left]
    have hcont : Continuous (fun z : Fin (k + n) → ℝ =>
        refWeight K t (eP z) * (dot (fP z) f * dot (fP z) f')) :=
      ((continuous_refWeight K t).comp continuous_eP).mul
        (((continuous_dot_left f).comp continuous_fP).mul
          ((continuous_dot_left f').comp continuous_fP))
    rw [ref_integral_prod _ hcont.aestronglyMeasurable]
    simp only [eP_append, fP_append]
    exact integral_ref_FF K t f f'
  rw [href, add_sub_cancel_left]
  set c := eucNorm f * eucNorm f'
  have hc : 0 ≤ c := mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)
  have hA := h.tilt (p := k) (by omega) (A := fun y => eucNorm y ^ 3)
    (continuous_eucNorm.pow 3) (fun y => pow_nonneg (eucNorm_nonneg y) 3)
    (by
      have := GaussianTools.integrable_eucNormSq_pow n 3
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; rw [← eucNorm_sq]; ring)
  have hA2 : ∫ y, (eucNorm y ^ 3) ^ 2 ∂stdGauss n = n * (n + 2) * (n + 4) := by
    rw [← GaussianTools.integral_eucNormSq_cube_stdGauss n]
    congr 1; funext y; rw [← eucNorm_sq]; ring
  have hmain := abs_eps_part_le h (Fin.append 0 f) (Fin.append 0 f')
    (fun z => |dot (fP z) f| * |dot (fP z) f'|)
    (((continuous_dot_left f).comp continuous_fP).abs.mul
      ((continuous_dot_left f').comp continuous_fP).abs)
    (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun z => by rw [dot_append_zero_left, dot_append_zero_left, abs_mul])
    (C := c) (fun z => by
      have h1 := abs_dot_le_eucNorm_mul (fP z) f
      have h2 := abs_dot_le_eucNorm_mul (fP z) f'
      have h3 := eucNorm_fP_le z
      have := eucNorm_nonneg (fP z)
      calc |dot (fP z) f| * |dot (fP z) f'| ≤ (eucNorm (fP z) * eucNorm f) * (eucNorm (fP z) * eucNorm f') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ ≤ (eucNorm z * eucNorm f) * (eucNorm z * eucNorm f') := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _))
              (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _))
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = c * eucNormSq z := by rw [← eucNorm_sq_eq]; ring)
    (fun y => eucNormSq y * c) (fun y => mul_nonneg (eucNormSq_nonneg y) hc)
    (fun x y _ => by
      simp only [fP_append]
      have h1 := abs_dot_le_eucNorm_mul y f
      have h2 := abs_dot_le_eucNorm_mul y f'
      have := eucNorm_nonneg y
      calc |dot y f| * |dot y f'| ≤ (eucNorm y * eucNorm f) * (eucNorm y * eucNorm f') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNormSq y * c := by rw [← eucNorm_sq]; ring)
    (by
      refine (hA.1.mul_const c).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; rw [← eucNorm_sq]; ring)
  refine le_trans hmain ?_
  apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K t)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hτ)
  have heq : ∫ y, (0 + 1 * eucNorm y) * (eucNormSq y * c) * (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n
      = c * ∫ y, eucNorm y ^ 3 * (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n := by
    rw [← integral_mul_left]; congr 1; funext y; rw [← eucNorm_sq]; ring
  rw [heq]
  have := hA.2
  rw [hA2] at this
  calc c * ∫ y, eucNorm y ^ 3 * (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n
      ≤ c * (Real.sqrt (n * (n + 2) * (n + 4)) * Real.sqrt 2) := mul_le_mul_of_nonneg_left this hc
    _ = Real.sqrt (n * (n + 2) * (n + 4)) * Real.sqrt 2 * c := by ring

end FrameHyp

end FrameBlockBounds

section FrameBlockBounds2

open GaussianSteiner Matrix

variable {k n : ℕ} {K : CompactConvex (k + n)} {aF : Fin n → ℝ} {ρ RF t : ℝ}

namespace FrameHyp

lemma abs_dot_le_ewid (K : CompactConvex (k + n)) {p q : Fin (k + n) → ℝ} (hp : p ∈ K.carrier)
    (hq : q ∈ K.carrier) (x : Fin k → ℝ) : |dot x (eP p - eP q)| ≤ ewid K x := by
  have h1 := dot_eP_sub_le_ewid K x hp hq
  have h2 := dot_eP_sub_le_ewid K x hq hp
  have : dot x (eP q - eP p) = -dot x (eP p - eP q) := by
    rw [dot_sub_right, dot_sub_right]; ring
  rw [this] at h2
  rw [abs_le]; constructor <;> linarith

/-- Reference integrals of base-only integrands. -/
lemma abs_ref_base_le (h : FrameHyp K aF ρ RF t) (g : (Fin k → ℝ) → ℝ) (hg : Continuous g)
    {C : ℝ} (hgC : ∀ x, |g x| ≤ C * eucNormSq x) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ x, ewid K x < t → |g x| ≤ c) :
    |∫ z, refWeight K t (eP z) * g (eP z) ∂stdGauss (k + n)| ≤ c * refMass K t := by
  have hcont : Continuous (fun z : Fin (k + n) → ℝ => refWeight K t (eP z) * g (eP z)) :=
    ((continuous_refWeight K t).comp continuous_eP).mul (hg.comp continuous_eP)
  rw [ref_integral_prod _ hcont.aestronglyMeasurable]
  simp only [eP_append]
  have hprod := integral_prod_mul (μ := stdGauss k) (ν := stdGauss n)
    (fun x => refWeight K t x * g x) (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, measure_univ, ENNReal.one_toReal, smul_eq_mul] at hprod
  rw [hprod]
  have hgi : Integrable (fun x => refWeight K t x * g x) (stdGauss k) := by
    refine ((integrable_eucNormSq_stdGauss k).const_mul C).mono'
      ((continuous_refWeight K t).mul hg).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (refWeight_nonneg K t x)]
    calc refWeight K t x * |g x| ≤ 1 * |g x| :=
          mul_le_mul_of_nonneg_right (refWeight_le_one K t x) (abs_nonneg _)
      _ ≤ C * eucNormSq x := by rw [one_mul]; exact hgC x
  refine le_trans abs_integral_le_integral_abs ?_
  unfold refMass
  rw [← integral_mul_left]
  refine integral_mono hgi.abs ((integrable_refWeight K t).const_mul c) fun x => ?_
  dsimp only
  rw [abs_mul, abs_of_nonneg (refWeight_nonneg K t x)]
  by_cases h0 : refWeight K t x = 0
  · rw [h0]; simp
  · have hlt := ewid_lt_of_refWeight_ne_zero h.ht h0
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hbd x hlt) (refWeight_nonneg K t x)

/-- **(EF) block:** `|⟨N(0,f), (eP p - eP q, 0)⟩| ≤ G k τ t √(n+2) √2 |f|`. -/
theorem frame_EF (h : FrameHyp K aF ρ RF t) (f : Fin n → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) :
    |dot (coneMatrix k K t *ᵥ Fin.append 0 f) (Fin.append (eP p - eP q) 0)| ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) *
        (t * (Real.sqrt (n + 2) * Real.sqrt 2 * eucNorm f))) := by
  set d := eP p - eP q
  obtain ⟨W, hW0, hW⟩ := exists_ewid_le K
  rw [h.bilin_split]
  have href : ∫ z, refWeight K t (eP z) * (dot z (Fin.append 0 f) * dot z (Fin.append d 0))
      ∂stdGauss (k + n) = 0 := by
    simp_rw [dot_append_zero_left, dot_append_zero_right]
    have hcont : Continuous (fun z : Fin (k + n) → ℝ =>
        refWeight K t (eP z) * (dot (fP z) f * dot (eP z) d)) :=
      ((continuous_refWeight K t).comp continuous_eP).mul
        (((continuous_dot_left f).comp continuous_fP).mul
          ((continuous_dot_left d).comp continuous_eP))
    rw [ref_integral_prod _ hcont.aestronglyMeasurable]
    simp only [eP_append, fP_append]
    have : (fun p : (Fin k → ℝ) × (Fin n → ℝ) => refWeight K t p.1 * (dot p.2 f * dot p.1 d)) =
        fun p => refWeight K t p.1 * (dot p.1 d * dot p.2 f) := by funext p; ring
    rw [this]; exact integral_ref_EF K t d f
  rw [href, zero_add]
  have hA := h.tilt (p := k + 1) (by omega) (A := fun y => eucNorm y * |dot y f|)
    (continuous_eucNorm.mul (continuous_dot_left f).abs)
    (fun y => mul_nonneg (eucNorm_nonneg y) (abs_nonneg _))
    (by
      refine (GaussianTools.integrable_eucNormSq_mul_dot_sq_stdGauss n f).congr
        (Filter.Eventually.of_forall fun y => ?_)
      simp only; rw [mul_pow, sq_abs, eucNorm_sq])
  have hA2 : ∫ y, (eucNorm y * |dot y f|) ^ 2 ∂stdGauss n = (n + 2) * eucNormSq f := by
    rw [← GaussianTools.integral_eucNormSq_mul_dot_sq_stdGauss n f]
    congr 1; funext y; rw [mul_pow, sq_abs, eucNorm_sq]
  have hmain := abs_eps_part_le h (Fin.append 0 f) (Fin.append d 0)
    (fun z => |dot (fP z) f| * ewid K (eP z))
    (((continuous_dot_left f).comp continuous_fP).abs.mul ((continuous_ewid K).comp continuous_eP))
    (fun z => mul_nonneg (abs_nonneg _) (ewid_nonneg _ _))
    (fun z => by
      rw [dot_append_zero_left, dot_append_zero_right, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dot_le_ewid K hp hq _) (abs_nonneg _))
    (C := W * eucNorm f) (fun z => by
      have h1 := abs_dot_le_eucNorm_mul (fP z) f
      have h3 := eucNorm_fP_le z
      have h4 := eucNorm_eP_le z
      have h5 := hW (eP z)
      calc |dot (fP z) f| * ewid K (eP z) ≤ (eucNorm z * eucNorm f) * (W * eucNorm z) := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _)))
              (le_trans h5 (mul_le_mul_of_nonneg_left h4 hW0)) (ewid_nonneg _ _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = W * eucNorm f * eucNormSq z := by rw [← eucNorm_sq_eq]; ring)
    (fun y => |dot y f| * (t * (1 + 2 * RF / t * eucNorm y)))
    (fun y => mul_nonneg (abs_nonneg _) (mul_nonneg h.ht.le (h.one_add_tau_nonneg y)))
    (fun x y hs => by
      simp only [fP_append, eP_append]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    (by
      refine (hA.1.const_mul t).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring)
  refine le_trans hmain ?_
  apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K t)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hτ)
  have heq : ∫ y, (0 + 1 * eucNorm y) * (|dot y f| * (t * (1 + 2 * RF / t * eucNorm y))) *
      (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n =
      t * ∫ y, eucNorm y * |dot y f| * (1 + 2 * RF / t * eucNorm y) ^ (k + 1) ∂stdGauss n := by
    rw [← integral_mul_left]; congr 1; funext y; ring
  rw [heq]
  have := hA.2
  rw [hA2, Real.sqrt_mul (by positivity), ← eucNorm] at this
  exact mul_le_mul_of_nonneg_left (by linarith) h.ht.le

/-- **(FE) block:** `|⟨N(v,0), (0,f)⟩| ≤ G k τ (t/(2ρ)) √(n+2) √2 |v| |f|`. -/
theorem frame_FE (h : FrameHyp K aF ρ RF t) (v : Fin k → ℝ) (f : Fin n → ℝ) :
    |dot (coneMatrix k K t *ᵥ Fin.append v 0) (Fin.append 0 f)| ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) *
        (t / (2 * ρ) * (Real.sqrt (n + 2) * Real.sqrt 2 * (eucNorm v * eucNorm f)))) := by
  rw [h.bilin_split]
  have href : ∫ z, refWeight K t (eP z) * (dot z (Fin.append v 0) * dot z (Fin.append 0 f))
      ∂stdGauss (k + n) = 0 := by
    simp_rw [dot_append_zero_left, dot_append_zero_right]
    have hcont : Continuous (fun z : Fin (k + n) → ℝ =>
        refWeight K t (eP z) * (dot (eP z) v * dot (fP z) f)) :=
      ((continuous_refWeight K t).comp continuous_eP).mul
        (((continuous_dot_left v).comp continuous_eP).mul
          ((continuous_dot_left f).comp continuous_fP))
    rw [ref_integral_prod _ hcont.aestronglyMeasurable]
    simp only [eP_append, fP_append]
    exact integral_ref_EF K t v f
  rw [href, zero_add]
  have hρ := h.hρ
  set c := t / (2 * ρ) * eucNorm v
  have hc : 0 ≤ c := mul_nonneg (div_nonneg h.ht.le (by linarith)) (eucNorm_nonneg _)
  have hA := h.tilt (p := k + 1) (by omega) (A := fun y => eucNorm y * |dot y f|)
    (continuous_eucNorm.mul (continuous_dot_left f).abs)
    (fun y => mul_nonneg (eucNorm_nonneg y) (abs_nonneg _))
    (by
      refine (GaussianTools.integrable_eucNormSq_mul_dot_sq_stdGauss n f).congr
        (Filter.Eventually.of_forall fun y => ?_)
      simp only; rw [mul_pow, sq_abs, eucNorm_sq])
  have hA2 : ∫ y, (eucNorm y * |dot y f|) ^ 2 ∂stdGauss n = (n + 2) * eucNormSq f := by
    rw [← GaussianTools.integral_eucNormSq_mul_dot_sq_stdGauss n f]
    congr 1; funext y; rw [mul_pow, sq_abs, eucNorm_sq]
  have hmain := abs_eps_part_le h (Fin.append v 0) (Fin.append 0 f)
    (fun z => |dot (eP z) v| * |dot (fP z) f|)
    (((continuous_dot_left v).comp continuous_eP).abs.mul
      ((continuous_dot_left f).comp continuous_fP).abs)
    (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun z => by rw [dot_append_zero_left, dot_append_zero_right, abs_mul])
    (C := eucNorm v * eucNorm f) (fun z => by
      have h1 := abs_dot_le_eucNorm_mul (eP z) v
      have h2 := abs_dot_le_eucNorm_mul (fP z) f
      have h3 := eucNorm_fP_le z
      have h4 := eucNorm_eP_le z
      calc |dot (eP z) v| * |dot (fP z) f| ≤ (eucNorm z * eucNorm v) * (eucNorm z * eucNorm f) := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg _)))
              (le_trans h2 (mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg _))) (abs_nonneg _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm v * eucNorm f * eucNormSq z := by rw [← eucNorm_sq_eq]; ring)
    (fun y => c * (1 + 2 * RF / t * eucNorm y) * |dot y f|)
    (fun y => mul_nonneg (mul_nonneg hc (h.one_add_tau_nonneg y)) (abs_nonneg _))
    (fun x y hs => by
      simp only [fP_append, eP_append]
      have hx := h.eucNorm_le_of_supp hs
      have h1 := abs_dot_le_eucNorm_mul x v
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc |dot x v| ≤ eucNorm x * eucNorm v := h1
        _ ≤ (t / (2 * ρ) * (1 + 2 * RF / t * eucNorm y)) * eucNorm v :=
            mul_le_mul_of_nonneg_right hx (eucNorm_nonneg _)
        _ = c * (1 + 2 * RF / t * eucNorm y) := by simp only [c]; ring)
    (by
      refine (hA.1.const_mul c).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring)
  refine le_trans hmain ?_
  apply mul_le_mul_of_nonneg_left _ (baseMass_nonneg K t)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) h.hτ)
  have heq : ∫ y, (0 + 1 * eucNorm y) * (c * (1 + 2 * RF / t * eucNorm y) * |dot y f|) *
      (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n =
      c * ∫ y, eucNorm y * |dot y f| * (1 + 2 * RF / t * eucNorm y) ^ (k + 1) ∂stdGauss n := by
    rw [← integral_mul_left]; congr 1; funext y; ring
  rw [heq]
  have := hA.2
  rw [hA2, Real.sqrt_mul (by positivity), ← eucNorm] at this
  calc c * ∫ y, eucNorm y * |dot y f| * (1 + 2 * RF / t * eucNorm y) ^ (k + 1) ∂stdGauss n
      ≤ c * (Real.sqrt (n + 2) * eucNorm f * Real.sqrt 2) := mul_le_mul_of_nonneg_left this hc
    _ = t / (2 * ρ) * (Real.sqrt (n + 2) * Real.sqrt 2 * (eucNorm v * eucNorm f)) := by
        simp only [c]; ring

/-- Base-only tilted moment `∫ |y| (1 + τ|y|)^(k+2) ≤ √n √2`. -/
lemma tilt_base (h : FrameHyp K aF ρ RF t) :
    Integrable (fun y => eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2)) (stdGauss n) ∧
      ∫ y, eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2) ∂stdGauss n ≤
        Real.sqrt n * Real.sqrt 2 := by
  have hA := h.tilt (p := k + 2) le_rfl (A := fun y => eucNorm y) continuous_eucNorm
    (fun y => eucNorm_nonneg y)
    (by
      refine (integrable_eucNormSq_stdGauss n).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; rw [eucNorm_sq])
  refine ⟨hA.1, ?_⟩
  have h2 : ∫ y, (eucNorm y) ^ 2 ∂stdGauss n = n := by
    rw [← integral_eucNormSq_stdGauss n]; congr 1; funext y; rw [eucNorm_sq]
  have := hA.2
  rwa [h2] at this

/-- **(EE, weighted) block:**
`|⟨N(v,0), (eP p - eP q, 0)⟩| ≤ (Z + G k τ √n √2) (t/(2ρ)) t |v|`. -/
theorem frame_EEw (h : FrameHyp K aF ρ RF t) (v : Fin k → ℝ) {p q : Fin (k + n) → ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) :
    |dot (coneMatrix k K t *ᵥ Fin.append v 0) (Fin.append (eP p - eP q) 0)| ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        (t / (2 * ρ) * t * eucNorm v) := by
  set d := eP p - eP q
  obtain ⟨W, hW0, hW⟩ := exists_ewid_le K
  have hρ := h.hρ
  set c := t / (2 * ρ) * t * eucNorm v
  have hc : 0 ≤ c :=
    mul_nonneg (mul_nonneg (div_nonneg h.ht.le (by linarith)) h.ht.le) (eucNorm_nonneg _)
  rw [h.bilin_split]
  refine le_trans (abs_add _ _) ?_
  have href : |∫ z, refWeight K t (eP z) * (dot z (Fin.append v 0) * dot z (Fin.append d 0))
      ∂stdGauss (k + n)| ≤ c * refMass K t := by
    simp_rw [dot_append_zero_right]
    refine abs_ref_base_le h (fun x => dot x v * dot x d)
      ((continuous_dot_left v).mul (continuous_dot_left d)) (C := eucNorm v * W) ?_ hc ?_
    · intro x
      rw [abs_mul]
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_ewid K hp hq x
      calc |dot x v| * |dot x d| ≤ (eucNorm x * eucNorm v) * (W * eucNorm x) :=
            mul_le_mul h1 (le_trans h2 (hW x)) (abs_nonneg _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm v * W * eucNormSq x := by rw [← eucNorm_sq]; ring
    · intro x hx
      rw [abs_mul]
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_ewid K hp hq x
      have hxn : eucNorm x ≤ t / (2 * ρ) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [h.hbase x]
      calc |dot x v| * |dot x d| ≤ (t / (2 * ρ) * eucNorm v) * t := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right hxn (eucNorm_nonneg _)))
              (le_trans h2 hx.le) (abs_nonneg _)
              (mul_nonneg (div_nonneg h.ht.le (by linarith)) (eucNorm_nonneg _))
        _ = c := by simp only [c]; ring
  have hB := h.tilt_base
  have hmain := abs_eps_part_le h (Fin.append v 0) (Fin.append d 0)
    (fun z => |dot (eP z) v| * ewid K (eP z))
    (((continuous_dot_left v).comp continuous_eP).abs.mul ((continuous_ewid K).comp continuous_eP))
    (fun z => mul_nonneg (abs_nonneg _) (ewid_nonneg _ _))
    (fun z => by
      rw [dot_append_zero_right, dot_append_zero_right, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_dot_le_ewid K hp hq _) (abs_nonneg _))
    (C := eucNorm v * W) (fun z => by
      have h1 := abs_dot_le_eucNorm_mul (eP z) v
      have h4 := eucNorm_eP_le z
      have h5 := hW (eP z)
      calc |dot (eP z) v| * ewid K (eP z) ≤ (eucNorm z * eucNorm v) * (W * eucNorm z) := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg _)))
              (le_trans h5 (mul_le_mul_of_nonneg_left h4 hW0)) (ewid_nonneg _ _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm v * W * eucNormSq z := by rw [← eucNorm_sq_eq]; ring)
    (fun y => c * (1 + 2 * RF / t * eucNorm y) ^ 2)
    (fun y => mul_nonneg hc (pow_nonneg (h.one_add_tau_nonneg y) 2))
    (fun x y hs => by
      simp only [eP_append]
      have hx := h.eucNorm_le_of_supp hs
      have h1 := abs_dot_le_eucNorm_mul x v
      have hτ1 := h.one_add_tau_nonneg y
      calc |dot x v| * ewid K x ≤ ((t / (2 * ρ) * (1 + 2 * RF / t * eucNorm y)) * eucNorm v) *
            (t * (1 + 2 * RF / t * eucNorm y)) := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right hx (eucNorm_nonneg _))) hs
              (ewid_nonneg _ _)
            exact mul_nonneg (mul_nonneg (div_nonneg h.ht.le (by linarith)) hτ1) (eucNorm_nonneg _)
        _ = c * (1 + 2 * RF / t * eucNorm y) ^ 2 := by simp only [c]; ring)
    (by
      refine (hB.1.const_mul c).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring)
  have heq : ∫ y, (0 + 1 * eucNorm y) * (c * (1 + 2 * RF / t * eucNorm y) ^ 2) *
      (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n =
      c * ∫ y, eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2) ∂stdGauss n := by
    rw [← integral_mul_left]; congr 1; funext y; ring
  rw [heq] at hmain
  have hG := baseMass_nonneg K t
  have hkτ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h.hτ
  have h3 : baseMass K t * ((k : ℝ) * (2 * RF / t) *
      (c * ∫ y, eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2) ∂stdGauss n)) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2)) * c := by
    have := mul_le_mul_of_nonneg_left hB.2 hc
    have := mul_le_mul_of_nonneg_left this hkτ
    have := mul_le_mul_of_nonneg_left this hG
    linarith
  nlinarith [href, hmain, h3]

/-- **(EE, Euclidean) block:**
`|⟨N(v,0), (v',0)⟩| ≤ (Z + G k τ √n √2) (t/(2ρ))^2 |v| |v'|`. -/
theorem frame_EE2 (h : FrameHyp K aF ρ RF t) (v v' : Fin k → ℝ) :
    |dot (coneMatrix k K t *ᵥ Fin.append v 0) (Fin.append v' 0)| ≤
      (refMass K t + baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2))) *
        ((t / (2 * ρ)) ^ 2 * (eucNorm v * eucNorm v')) := by
  have hρ := h.hρ
  set c := (t / (2 * ρ)) ^ 2 * (eucNorm v * eucNorm v')
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
  rw [h.bilin_split]
  refine le_trans (abs_add _ _) ?_
  have href : |∫ z, refWeight K t (eP z) * (dot z (Fin.append v 0) * dot z (Fin.append v' 0))
      ∂stdGauss (k + n)| ≤ c * refMass K t := by
    simp_rw [dot_append_zero_right]
    refine abs_ref_base_le h (fun x => dot x v * dot x v')
      ((continuous_dot_left v).mul (continuous_dot_left v')) (C := eucNorm v * eucNorm v') ?_ hc ?_
    · intro x
      rw [abs_mul]
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_eucNorm_mul x v'
      calc |dot x v| * |dot x v'| ≤ (eucNorm x * eucNorm v) * (eucNorm x * eucNorm v') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm v * eucNorm v' * eucNormSq x := by rw [← eucNorm_sq]; ring
    · intro x hx
      rw [abs_mul]
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_eucNorm_mul x v'
      have hxn : eucNorm x ≤ t / (2 * ρ) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [h.hbase x]
      have hxn0 := eucNorm_nonneg x
      calc |dot x v| * |dot x v'| ≤ (eucNorm x * eucNorm v) * (eucNorm x * eucNorm v') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm x ^ 2 * (eucNorm v * eucNorm v') := by ring
        _ ≤ c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxn0 hxn 2)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
  have hB := h.tilt_base
  have hmain := abs_eps_part_le h (Fin.append v 0) (Fin.append v' 0)
    (fun z => |dot (eP z) v| * |dot (eP z) v'|)
    (((continuous_dot_left v).comp continuous_eP).abs.mul
      ((continuous_dot_left v').comp continuous_eP).abs)
    (fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun z => by rw [dot_append_zero_right, dot_append_zero_right, abs_mul])
    (C := eucNorm v * eucNorm v') (fun z => by
      have h1 := abs_dot_le_eucNorm_mul (eP z) v
      have h2 := abs_dot_le_eucNorm_mul (eP z) v'
      have h4 := eucNorm_eP_le z
      calc |dot (eP z) v| * |dot (eP z) v'| ≤ (eucNorm z * eucNorm v) * (eucNorm z * eucNorm v') := by
            apply mul_le_mul (le_trans h1 (mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg _)))
              (le_trans h2 (mul_le_mul_of_nonneg_right h4 (eucNorm_nonneg _))) (abs_nonneg _)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm v * eucNorm v' * eucNormSq z := by rw [← eucNorm_sq_eq]; ring)
    (fun y => c * (1 + 2 * RF / t * eucNorm y) ^ 2)
    (fun y => mul_nonneg hc (pow_nonneg (h.one_add_tau_nonneg y) 2))
    (fun x y hs => by
      simp only [eP_append]
      have hx := h.eucNorm_le_of_supp hs
      have h1 := abs_dot_le_eucNorm_mul x v
      have h2 := abs_dot_le_eucNorm_mul x v'
      have hxn0 := eucNorm_nonneg x
      calc |dot x v| * |dot x v'| ≤ (eucNorm x * eucNorm v) * (eucNorm x * eucNorm v') :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = eucNorm x ^ 2 * (eucNorm v * eucNorm v') := by ring
        _ ≤ (t / (2 * ρ) * (1 + 2 * RF / t * eucNorm y)) ^ 2 * (eucNorm v * eucNorm v') :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxn0 hx 2)
              (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        _ = c * (1 + 2 * RF / t * eucNorm y) ^ 2 := by simp only [c]; ring)
    (by
      refine (hB.1.const_mul c).congr (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring)
  have heq : ∫ y, (0 + 1 * eucNorm y) * (c * (1 + 2 * RF / t * eucNorm y) ^ 2) *
      (1 + 2 * RF / t * eucNorm y) ^ k ∂stdGauss n =
      c * ∫ y, eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2) ∂stdGauss n := by
    rw [← integral_mul_left]; congr 1; funext y; ring
  rw [heq] at hmain
  have hG := baseMass_nonneg K t
  have hkτ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h.hτ
  have h3 : baseMass K t * ((k : ℝ) * (2 * RF / t) *
      (c * ∫ y, eucNorm y * (1 + 2 * RF / t * eucNorm y) ^ (k + 2) ∂stdGauss n)) ≤
      baseMass K t * ((k : ℝ) * (2 * RF / t) * (Real.sqrt n * Real.sqrt 2)) * c := by
    have := mul_le_mul_of_nonneg_left hB.2 hc
    have := mul_le_mul_of_nonneg_left this hkτ
    have := mul_le_mul_of_nonneg_left this hG
    linarith
  nlinarith [href, hmain, h3]

end FrameHyp

end FrameBlockBounds2

end ConeFrame
end DefinableSelector
