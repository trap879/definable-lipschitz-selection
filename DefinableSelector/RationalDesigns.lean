import DefinableSelector.GaussianSteiner
import Mathlib.Order.Disjointed
import Mathlib.Topology.Compactness.Compact

/-!
# DefinableSelector.RationalDesigns

Existence of finite `B_k`-invariant rational spherical designs (**Lemma 4.2**) and
the bounded-aspect design Steiner selector (**Theorem 9.2**):
* `SignedPerm k`: hyperoctahedral group `B_k` acting orthogonally on `ℝ^k` and `ℚ^k`;
* `exists_rat_unit_close`: density of `ℚ^k ∩ S^{k-1}` in `S^{k-1}` via stereographic projection;
* `RationalDesign k η`: finite rational unit vectors `u_j ∈ ℚ^k` and positive rational weights
  `w_j ∈ ℚ_{>0}` with exact isotropy `∑ w_j u_j u_jᵀ = I_k`, permutation equivariance,
  Lipschitz bound `≤ c_k + k η`, and quadrature error `≤ 2 k η D` relative to `steinerPoint`;
* `exists_Bk_invariant_rational_design` (**Lemma 4.2**): existence for every `k ≥ 1`, `η > 0`;
* `RationalDesign.eval_mem_and_depth` (**Theorem 9.2**): membership and depth `≥ fDepth k Λ * r`.
-/

open Set Finset MeasureTheory Filter
open scoped ENNReal NNReal Real Topology

namespace DefinableSelector
namespace RationalDesigns

open EuclideanGeometry GaussianSteiner

section HyperoctahedralAndDensity

/-- Elements of the hyperoctahedral group `B_k`: sign flips and coordinate permutations. -/
abbrev SignedPerm (k : ℕ) := (Fin k → Bool) × Equiv.Perm (Fin k)

/-- Action of `B_k` on `Fin k → ℝ`. -/
def applySignedPerm {k : ℕ} (g : SignedPerm k) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (if g.1 i then (1 : ℝ) else -1) * x (g.2 i)

/-- Action of `B_k` on `Fin k → ℚ`. -/
def applySignedPermQ {k : ℕ} (g : SignedPerm k) (x : Fin k → ℚ) : Fin k → ℚ :=
  fun i => (if g.1 i then (1 : ℚ) else -1) * x (g.2 i)

lemma applySignedPermQ_cast {k : ℕ} (g : SignedPerm k) (x : Fin k → ℚ) (i : Fin k) :
    (applySignedPermQ g x i : ℝ) = applySignedPerm g (fun j => (x j : ℝ)) i := by
  unfold applySignedPermQ applySignedPerm
  cases g.1 i <;> simp

lemma eucNormSq_applySignedPerm {k : ℕ} (g : SignedPerm k) (x : Fin k → ℝ) :
    eucNormSq (applySignedPerm g x) = eucNormSq x := by
  unfold eucNormSq applySignedPerm
  have hsq : ∀ i : Fin k, ((if g.1 i then (1 : ℝ) else -1) * x (g.2 i)) ^ 2 = (x (g.2 i)) ^ 2 := by
    intro i; cases g.1 i <;> simp
  simp_rw [hsq]
  exact Equiv.sum_comp g.2 (fun i => (x i) ^ 2)

/-- `applySignedPerm g` as an orthogonal linear equivalence on `Fin k → ℝ`. -/
noncomputable def signedPermEquiv {k : ℕ} (g : SignedPerm k) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) where
  toFun := applySignedPerm g
  invFun := fun y i => (if g.1 (g.2.symm i) then (1 : ℝ) else -1) * y (g.2.symm i)
  map_add' x y := by funext i; unfold applySignedPerm; simp [mul_add]
  map_smul' a x := by funext i; unfold applySignedPerm; simp [mul_left_comm]
  left_inv x := by
    funext i; unfold applySignedPerm
    simp only [Equiv.symm_apply_apply]
    cases g.1 (g.2.symm i) <;> simp
  right_inv y := by
    funext i; unfold applySignedPerm
    simp only [Equiv.symm_apply_apply]
    cases g.1 i <;> simp

lemma signedPermEquiv_orth {k : ℕ} (g : SignedPerm k) (x : Fin k → ℝ) :
    eucNormSq (signedPermEquiv g x) = eucNormSq x :=
  eucNormSq_applySignedPerm g x

lemma dot_applySignedPerm {k : ℕ} (g : SignedPerm k) (x y : Fin k → ℝ) :
    dot (applySignedPerm g x) (applySignedPerm g y) = dot x y := by
  have h := eucNormSq_applySignedPerm g (x + y)
  have hadd : applySignedPerm g (x + y) = applySignedPerm g x + applySignedPerm g y :=
    (signedPermEquiv g).map_add x y
  rw [hadd, eucNormSq_add, eucNormSq_add, eucNormSq_applySignedPerm, eucNormSq_applySignedPerm] at h
  linarith

/-- `B_k`-averaging isotropy for any unit vector `u ∈ S^{k-1}` (`k ≥ 1`). -/
lemma sum_signedPerm_mul {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} (hu : eucNormSq u = 1)
    (a b : Fin k) :
    ∑ g : SignedPerm k, applySignedPerm g u a * applySignedPerm g u b =
      if a = b then (Fintype.card (SignedPerm k) : ℝ) / (k : ℝ) else 0 := by
  classical
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    -- All diagonal sums are equal by swapping coordinate `a` with any `c`.
    have heq : ∀ c : Fin k,
        ∑ g : SignedPerm k, (applySignedPerm g u a) ^ 2 =
          ∑ g : SignedPerm k, (applySignedPerm g u c) ^ 2 := by
      intro c
      let sw : SignedPerm k ≃ SignedPerm k :=
        { toFun := fun g => (g.1 ∘ Equiv.swap a c, (Equiv.swap a c).trans g.2)
          invFun := fun g => (g.1 ∘ Equiv.swap a c, (Equiv.swap a c).trans g.2)
          left_inv := fun ⟨s, σ⟩ => by
            ext i
            · simp [Function.comp_apply]
            · simp [Equiv.trans_apply]
          right_inv := fun ⟨s, σ⟩ => by
            ext i
            · simp [Function.comp_apply]
            · simp [Equiv.trans_apply] }
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [sw, applySignedPerm, Function.comp_apply, Equiv.trans_apply]
    have hsum_all : ∑ c : Fin k, ∑ g : SignedPerm k, (applySignedPerm g u c) ^ 2 =
        (Fintype.card (SignedPerm k) : ℝ) := by
      rw [Finset.sum_comm]
      have h1 : ∀ g : SignedPerm k, ∑ c : Fin k, (applySignedPerm g u c) ^ 2 = 1 := fun g => by
        change eucNormSq (applySignedPerm g u) = 1
        rw [eucNormSq_applySignedPerm, hu]
      simp [h1]
    have hconst : (k : ℝ) * ∑ g : SignedPerm k, (applySignedPerm g u a) ^ 2 =
        (Fintype.card (SignedPerm k) : ℝ) := by
      calc (k : ℝ) * ∑ g : SignedPerm k, (applySignedPerm g u a) ^ 2
          = ∑ _c : Fin k, ∑ g : SignedPerm k, (applySignedPerm g u a) ^ 2 := by
            simp [Finset.sum_const]
        _ = ∑ c : Fin k, ∑ g : SignedPerm k, (applySignedPerm g u c) ^ 2 :=
            Finset.sum_congr rfl fun c _ => heq c
        _ = (Fintype.card (SignedPerm k) : ℝ) := hsum_all
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq_eq : ∑ g : SignedPerm k, applySignedPerm g u a * applySignedPerm g u a =
        ∑ g : SignedPerm k, (applySignedPerm g u a) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => (sq _).symm
    rw [hsq_eq, eq_div_iff hk0, mul_comm]
    exact hconst
  · rw [if_neg hab]
    -- Flipping sign `a` negates the `(a, b)` product when `a ≠ b`.
    let fl : SignedPerm k ≃ SignedPerm k :=
      { toFun := fun g => (fun i => if i = a then !g.1 i else g.1 i, g.2)
        invFun := fun g => (fun i => if i = a then !g.1 i else g.1 i, g.2)
        left_inv := fun ⟨s, σ⟩ => by
          ext i
          · by_cases hi : i = a <;> simp [hi]
          · rfl
        right_inv := fun ⟨s, σ⟩ => by
          ext i
          · by_cases hi : i = a <;> simp [hi]
          · rfl }
    have hneg : ∑ g : SignedPerm k, applySignedPerm g u a * applySignedPerm g u b =
        -(∑ g : SignedPerm k, applySignedPerm g u a * applySignedPerm g u b) := by
      conv_lhs => rw [← Equiv.sum_comp fl]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hba : b ≠ a := Ne.symm hab
      simp only [fl, Equiv.coe_fn_mk, applySignedPerm, ↓reduceIte, hba]
      cases g.1 a <;> cases g.1 b <;> simp
    linarith

/-- Forward stereographic projection `ℝ^n → S^n`. -/
noncomputable def stereo {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons ((eucNormSq y - 1) / (eucNormSq y + 1)) (fun j => (2 * y j) / (eucNormSq y + 1))

/-- Rational stereographic projection `ℚ^n → ℚ^{n+1} ∩ S^n`. -/
def stereoQ {n : ℕ} (y : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  let s : ℚ := ∑ j : Fin n, (y j) ^ 2
  Fin.cons ((s - 1) / (s + 1)) (fun j => (2 * y j) / (s + 1))

lemma stereoQ_cast {n : ℕ} (y : Fin n → ℚ) (i : Fin (n + 1)) :
    (stereoQ y i : ℝ) = stereo (fun j => (y j : ℝ)) i := by
  refine Fin.cases ?_ ?_ i
  · simp [stereoQ, stereo, eucNormSq]
  · intro j; simp [stereoQ, stereo, eucNormSq]

lemma eucNormSq_stereo {n : ℕ} (y : Fin n → ℝ) : eucNormSq (stereo y) = 1 := by
  unfold eucNormSq stereo
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hden : 0 < eucNormSq y + 1 := by linarith [eucNormSq_nonneg y]
  have hsum : ∑ j : Fin n, (2 * y j / (eucNormSq y + 1)) ^ 2 =
      4 * eucNormSq y / (eucNormSq y + 1) ^ 2 := by
    have : ∀ j : Fin n, (2 * y j / (eucNormSq y + 1)) ^ 2 =
        (4 / (eucNormSq y + 1) ^ 2) * (y j) ^ 2 := fun j => by rw [div_pow]; ring
    simp_rw [this, ← Finset.mul_sum]
    unfold eucNormSq; ring
  rw [hsum]
  field_simp [hden.ne']
  ring

lemma continuous_stereo {n : ℕ} : Continuous (stereo (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ ?_ i
  · simp only [stereo, Fin.cons_zero]
    exact (continuous_eucNormSq.sub continuous_const).div
      (continuous_eucNormSq.add continuous_const)
      (fun y => ne_of_gt (by linarith [eucNormSq_nonneg y]))
  · intro j
    simp only [stereo, Fin.cons_succ]
    exact (continuous_const.mul (continuous_apply j)).div
      (continuous_eucNormSq.add continuous_const)
      (fun y => ne_of_gt (by linarith [eucNormSq_nonneg y]))

/-- Density of `ℚ^k ∩ S^{k-1}` in `S^{k-1}` for every `k ≥ 1`. -/
theorem exists_rat_unit_close {k : ℕ} (hk : 1 ≤ k) {x : Fin k → ℝ} (hx : eucNormSq x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Fin k → ℚ,
      eucNormSq (fun i => (q i : ℝ)) = 1 ∧ eucNorm ((fun i => (q i : ℝ)) - x) < ε := by
  cases k with
  | zero => omega
  | succ n =>
    by_cases hx0 : x 0 = 1
    · let q0 : Fin (n + 1) → ℚ := fun i => if i = 0 then 1 else 0
      have hcast : (fun i : Fin (n + 1) => (q0 i : ℝ)) = stdBasis 0 := by
        funext i; by_cases hi : i = 0 <;> simp [q0, stdBasis, Pi.single_apply, hi]
      refine ⟨q0, ?_, ?_⟩
      · rw [hcast, eucNormSq_stdBasis]
      · have hx_eq : x = stdBasis 0 := by
          have htail : ∑ j : Fin n, (x j.succ) ^ 2 = 0 := by
            unfold eucNormSq at hx
            rw [Fin.sum_univ_succ, hx0, one_pow] at hx
            linarith
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [stdBasis, Pi.single_apply, hx0]
          · intro j
            have hj : (x j.succ) ^ 2 = 0 := by
              have hle := Finset.single_le_sum (f := fun r : Fin n => (x r.succ) ^ 2)
                (fun r _ => sq_nonneg _) (Finset.mem_univ j)
              dsimp only at hle
              linarith [sq_nonneg (x j.succ)]
            simp [stdBasis, Pi.single_apply, sq_eq_zero_iff.mp hj, Fin.succ_ne_zero]
        rw [hcast, hx_eq, sub_self, eucNorm_zero]
        exact hε
    · have hx0_le : x 0 ≤ 1 := by
        have h1 : (x 0) ^ 2 ≤ 1 := by
          rw [← hx]
          exact Finset.single_le_sum (f := fun i : Fin (n + 1) => (x i) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
        nlinarith [sq_nonneg (x 0 - 1)]
      have h1sub : 0 < 1 - x 0 := sub_pos.mpr (lt_of_le_of_ne hx0_le hx0)
      let y₀ : Fin n → ℝ := fun j => x j.succ / (1 - x 0)
      have htail_sq : ∑ j : Fin n, (x j.succ) ^ 2 = 1 - (x 0) ^ 2 := by
        unfold eucNormSq at hx
        rw [Fin.sum_univ_succ] at hx
        linarith
      have hy0_sq : eucNormSq y₀ + 1 = 2 / (1 - x 0) := by
        unfold eucNormSq y₀
        have : ∀ j : Fin n, (x j.succ / (1 - x 0)) ^ 2 = (x j.succ) ^ 2 / (1 - x 0) ^ 2 :=
          fun j => by rw [div_pow]
        simp_rw [this, ← Finset.sum_div, htail_sq]
        field_simp [h1sub.ne']
        ring
      have hstereo_y0 : stereo y₀ = x := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [stereo, Fin.cons_zero]
          have hnum : eucNormSq y₀ - 1 = 2 * x 0 / (1 - x 0) := by
            have := hy0_sq; field_simp [h1sub.ne'] at this ⊢; linarith
          rw [hnum, hy0_sq]
          field_simp [h1sub.ne']
        · intro j
          simp only [stereo, Fin.cons_succ, hy0_sq, y₀]
          field_simp [h1sub.ne']
      have hcont : Continuous (fun y : Fin n → ℝ => eucNorm (stereo y - x)) :=
        continuous_eucNorm.comp (continuous_stereo.sub continuous_const)
      have h0 : eucNorm (stereo y₀ - x) = 0 := by rw [hstereo_y0, sub_self, eucNorm_zero]
      have hopen := Metric.continuousAt_iff.mp (hcont.continuousAt (x := y₀)) ε hε
      obtain ⟨δ, hδpos, hδ⟩ := hopen
      have hex_q : ∀ j : Fin n, ∃ qj : ℚ, |(qj : ℝ) - y₀ j| < δ := by
        intro j
        obtain ⟨qj, hlo, hhi⟩ := exists_rat_btwn (show y₀ j - δ < y₀ j + δ by linarith)
        exact ⟨qj, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q' hq' using hex_q
      refine ⟨stereoQ q', ?_, ?_⟩
      · have hcast : (fun i : Fin (n + 1) => (stereoQ q' i : ℝ)) = stereo (fun j => (q' j : ℝ)) :=
          funext (stereoQ_cast q')
        rw [hcast, eucNormSq_stereo]
      · have hcast : (fun i : Fin (n + 1) => (stereoQ q' i : ℝ)) = stereo (fun j => (q' j : ℝ)) :=
          funext (stereoQ_cast q')
        rw [hcast]
        have hdist : dist (fun j => (q' j : ℝ)) y₀ < δ := by
          rw [dist_pi_lt_iff hδpos]
          intro j; simpa [Real.dist_eq] using hq' j
        have hres := hδ hdist
        rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (eucNorm_nonneg _)] at hres
        exact hres

end HyperoctahedralAndDensity

section RationalDesignDefAndExistence

/-- A finite `B_k`-invariant rational spherical design of precision `η` on `S^{k-1}`. -/
structure RationalDesign (k : ℕ) (η : ℝ) where
  N : ℕ
  u : Fin N → Fin k → ℚ
  w : Fin N → ℚ
  hunit : ∀ j, eucNormSq (fun i => (u j i : ℝ)) = 1
  hw_pos : ∀ j, 0 < w j
  hisotropic : ∀ a b : Fin k,
    ∑ j : Fin N, (w j : ℝ) * (u j a : ℝ) * (u j b : ℝ) = if a = b then 1 else 0
  hperm : ∀ σ : Equiv.Perm (Fin k),
    ∃ perm : Equiv.Perm (Fin N), ∀ j, w (perm j) = w j ∧ ∀ i, u (perm j) i = u j (σ i)
  hlip : ∀ v : Fin k → ℝ, eucNormSq v = 1 →
    ∑ j : Fin N, (w j : ℝ) * |dot (fun i => (u j i : ℝ)) v| ≤ steinerConst k + (k : ℝ) * η
  hquad : ∀ (K : CompactConvex k) (D : ℝ), 0 ≤ D → EucDiamLe K D →
    eucNorm ((∑ j : Fin N, ((w j : ℝ) * supp K (fun i => (u j i : ℝ))) •
        (fun i => (u j i : ℝ))) - steinerPoint K) ≤ 2 * (k : ℝ) * η * D

namespace RationalDesign

variable {k : ℕ} {η : ℝ}

/-- Real direction vector `u_j ∈ S^{k-1}` of a rational design. -/
def uReal (D : RationalDesign k η) (j : Fin D.N) : Fin k → ℝ :=
  fun i => (D.u j i : ℝ)

/-- Design Steiner point `q(K) = ∑ w_j h_K(u_j) u_j`. -/
noncomputable def eval (D : RationalDesign k η) (K : CompactConvex k) : Fin k → ℝ :=
  ∑ j : Fin D.N, ((D.w j : ℝ) * supp K (D.uReal j)) • D.uReal j

lemma eval_apply (D : RationalDesign k η) (K : CompactConvex k) (a : Fin k) :
    D.eval K a = ∑ j : Fin D.N, (D.w j : ℝ) * supp K (D.uReal j) * D.uReal j a := by
  unfold eval
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => by simp [mul_assoc]

lemma dot_eval (D : RationalDesign k η) (K : CompactConvex k) (v : Fin k → ℝ) :
    dot (D.eval K) v = ∑ j : Fin D.N, (D.w j : ℝ) * supp K (D.uReal j) * dot (D.uReal j) v := by
  unfold dot
  simp_rw [eval_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

/-- Translation equivariance: `q(K + a) = q(K) + a`. -/
lemma eval_translate (D : RationalDesign k η) (K : CompactConvex k) (a : Fin k → ℝ) :
    D.eval (translateCC K a) = D.eval K + a := by
  funext b
  simp only [Pi.add_apply, eval_apply, supp_translateCC, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  unfold dot
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · have h1 := D.hisotropic b b
    rw [if_pos rfl] at h1
    calc ∑ j : Fin D.N, (D.w j : ℝ) * (a b * D.uReal j b) * D.uReal j b
        = a b * ∑ j : Fin D.N, (D.w j : ℝ) * D.uReal j b * D.uReal j b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = a b := by unfold uReal; rw [h1, mul_one]
  · intro c _ hcb
    have h1 := D.hisotropic c b
    rw [if_neg hcb] at h1
    calc ∑ j : Fin D.N, (D.w j : ℝ) * (a c * D.uReal j c) * D.uReal j b
        = a c * ∑ j : Fin D.N, (D.w j : ℝ) * D.uReal j c * D.uReal j b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by unfold uReal; rw [h1, mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Exact evaluation on singletons: if `K = {p}`, then `q(K) = p`. -/
lemma eval_singleton (D : RationalDesign k η) (K : CompactConvex k) (p : Fin k → ℝ)
    (hp : ∀ x ∈ K.carrier, x = p) : D.eval K = p := by
  have hK : K = translateCC
      ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩ p := by
    cases K with
    | mk carrier hne _ _ =>
      simp only [CompactConvex.mk.injEq, translateCC]
      ext x
      simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left, zero_add]
      constructor
      · intro hx; exact (hp x hx).symm
      · rintro rfl
        obtain ⟨y, hy⟩ := hne
        rwa [← hp y hy]
  rw [hK, eval_translate]
  have h0 : D.eval ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩ = 0 := by
    funext b
    rw [eval_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hs0 : supp ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩ (D.uReal j) = 0 := by
      obtain ⟨x, hx, hmax⟩ := exists_mem_supp
        ⟨{0}, ⟨0, rfl⟩, isCompact_singleton, convex_singleton 0⟩ (D.uReal j)
      have hx0 : x = 0 := hx
      rw [← hmax, hx0, dot_zero_left]
    simp [hs0]
  rw [h0, zero_add]

/-- Lipschitz continuity of `D.eval` with constant `c_k + k η`. -/
lemma eval_lipschitz (D : RationalDesign k η) {K L : CompactConvex k} {δ : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hH : EucHausdorffLe K L δ) :
    eucNorm (D.eval K - D.eval L) ≤ (steinerConst k + (k : ℝ) * η) * δ := by
  apply eucNorm_eq_sup_dot _
    (mul_nonneg (add_nonneg (steinerConst_nonneg k) (mul_nonneg (Nat.cast_nonneg k) hη)) hδ)
  intro v hv
  rw [dot_sub_left, dot_eval, dot_eval, ← Finset.sum_sub_distrib]
  calc ∑ j : Fin D.N,
        ((D.w j : ℝ) * supp K (D.uReal j) * dot (D.uReal j) v -
         (D.w j : ℝ) * supp L (D.uReal j) * dot (D.uReal j) v)
      = ∑ j : Fin D.N, (D.w j : ℝ) * ((supp K (D.uReal j) - supp L (D.uReal j)) * dot (D.uReal j) v) :=
        Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin D.N, (D.w j : ℝ) * (δ * |dot (D.uReal j) v|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hw : (0 : ℝ) ≤ (D.w j : ℝ) := Rat.cast_nonneg.mpr (D.hw_pos j).le
        apply mul_le_mul_of_nonneg_left _ hw
        have hdiff := supp_diff_le hH (D.uReal j)
        have hnorm : eucNorm (D.uReal j) = 1 := by
          unfold eucNorm uReal; rw [D.hunit j, Real.sqrt_one]
        rw [hnorm, mul_one] at hdiff
        calc (supp K (D.uReal j) - supp L (D.uReal j)) * dot (D.uReal j) v
            ≤ |(supp K (D.uReal j) - supp L (D.uReal j)) * dot (D.uReal j) v| := le_abs_self _
          _ = |supp K (D.uReal j) - supp L (D.uReal j)| * |dot (D.uReal j) v| := abs_mul _ _
          _ ≤ δ * |dot (D.uReal j) v| := mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    _ = (∑ j : Fin D.N, (D.w j : ℝ) * |dot (D.uReal j) v|) * δ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (steinerConst k + (k : ℝ) * η) * δ :=
        mul_le_mul_of_nonneg_right (D.hlip v hv) hδ

/-- Quadrature error bound `‖D.eval K - steinerPoint K‖_2 ≤ 2 k η D`. -/
lemma eval_sub_steinerPoint_le (D : RationalDesign k η) (K : CompactConvex k)
    {diam : ℝ} (hdiam0 : 0 ≤ diam) (hdiam : EucDiamLe K diam) :
    eucNorm (D.eval K - steinerPoint K) ≤ 2 * (k : ℝ) * η * diam :=
  D.hquad K diam hdiam0 hdiam

/-- **Theorem 9.2 (Membership & depth of design Steiner point):**
If `closedEucBall c r ⊆ K`, `EucDiamLe K (2 * Λ * r)`, and `4 * k * η * Λ ≤ fDepth k Λ`,
then `closedEucBall (D.eval K) (fDepth k Λ * r) ⊆ K` (and `D.eval K ∈ K`). -/
theorem eval_mem_and_depth (D : RationalDesign k η) (hk : 1 ≤ k) (K : CompactConvex k)
    {c : Fin k → ℝ} {r Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ)
    (hball : closedEucBall c r ⊆ K.carrier) (hdiam : EucDiamLe K (2 * Λ * r))
    (hη : 4 * (k : ℝ) * η * Λ ≤ fDepth k Λ) :
    closedEucBall (D.eval K) (fDepth k Λ * r) ⊆ K.carrier ∧ D.eval K ∈ K.carrier := by
  have hst_ball := steinerPoint_depth hk K hr hΛ hball hdiam
  have hquad := D.eval_sub_steinerPoint_le K (by positivity) hdiam
  have herr : eucNorm (D.eval K - steinerPoint K) ≤ fDepth k Λ * r := by
    calc eucNorm (D.eval K - steinerPoint K) ≤ 2 * (k : ℝ) * η * (2 * Λ * r) := hquad
      _ = (4 * (k : ℝ) * η * Λ) * r := by ring
      _ ≤ fDepth k Λ * r := mul_le_mul_of_nonneg_right hη hr.le
  have hsub : closedEucBall (D.eval K) (fDepth k Λ * r) ⊆ K.carrier := by
    intro z hz
    apply hst_ball
    change eucNorm (z - steinerPoint K) ≤ 2 * fDepth k Λ * r
    have htr := eucNorm_sub_le_trans z (D.eval K) (steinerPoint K)
    have hzr : eucNorm (z - D.eval K) ≤ fDepth k Λ * r := hz
    linarith
  refine ⟨hsub, hsub ?_⟩
  change eucNorm (D.eval K - D.eval K) ≤ fDepth k Λ * r
  rw [sub_self, eucNorm_zero]
  exact mul_nonneg (fDepth_pos hk hΛ).le hr.le

/-- Permutation equivariance of `D.eval`: permuting coordinates of `K` permutes `D.eval K`. -/
lemma eval_perm (D : RationalDesign k η) (σ : Equiv.Perm (Fin k))
    (K K' : CompactConvex k) (hsupp : ∀ u, supp K' u = supp K (fun i => u (σ.symm i))) :
    ∀ i : Fin k, D.eval K' i = D.eval K (σ i) := by
  obtain ⟨perm, hperm⟩ := D.hperm σ
  intro i
  rw [eval_apply, eval_apply]
  rw [← Equiv.sum_comp perm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw := (hperm j).1
  have hu : D.uReal (perm j) = fun r => D.uReal j (σ r) := by
    funext r; unfold uReal; exact_mod_cast (hperm j).2 r
  rw [hw, hu, hsupp]
  have hinv : (fun r => D.uReal j (σ (σ.symm r))) = D.uReal j := by
    funext r; simp
  rw [hinv]

end RationalDesign

private lemma integral_finset_biUnion_of_pairwiseDisjoint
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (s : Finset ι) (C : ι → Set α)
    (hm : ∀ a ∈ s, MeasurableSet (C a))
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (C a) (C b))
    (hi : ∀ a ∈ s, IntegrableOn f (C a) μ) :
    ∫ z in ⋃ a ∈ s, C a, f z ∂μ = ∑ a ∈ s, ∫ z in C a, f z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (C a) (⋃ b ∈ s, C b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb => hd a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hms : MeasurableSet (⋃ b ∈ s, C b) :=
      MeasurableSet.biUnion s.countable_toSet fun b hb => hm b (Finset.mem_insert_of_mem hb)
    have his : IntegrableOn f (⋃ b ∈ s, C b) μ :=
      integrableOn_finset_iUnion.mpr fun b hb => hi b (Finset.mem_insert_of_mem hb)
    rw [setIntegral_union hdisj hms (hi a (Finset.mem_insert_self a s)) his,
      ih (fun b hb => hm b (Finset.mem_insert_of_mem hb))
         (fun b hb c hc hbc => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
         (fun b hb => hi b (Finset.mem_insert_of_mem hb))]

private lemma exists_pos_rat_weights_close {M : ℕ} (hM : 1 ≤ M) {m : Fin M → ℝ}
    (hm_nn : ∀ a, 0 ≤ m a) (hm_sum : ∑ a : Fin M, m a = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin M → ℚ, (∀ a, 0 < r a) ∧ (∑ a : Fin M, (r a : ℝ) = 1) ∧
      (∑ a : Fin M, |(r a : ℝ) - m a| ≤ ε) := by
  set δ₀ : ℝ := ε / (2 * (M : ℝ) + 2)
  have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
  have hex : ∀ a : Fin M, ∃ q : ℚ, m a < (q : ℝ) ∧ (q : ℝ) < m a + δ₀ :=
    fun a => exists_rat_btwn (by linarith)
  choose q hq_gt hq_lt using hex
  have hq_pos : ∀ a : Fin M, (0 : ℚ) < q a := fun a =>
    Rat.cast_pos.mp (lt_of_le_of_lt (hm_nn a) (hq_gt a))
  set S : ℚ := ∑ b : Fin M, q b
  have hS_gt1 : (1 : ℝ) < (S : ℝ) := by
    have hsum_gt : ∑ b : Fin M, m b < ∑ b : Fin M, (q b : ℝ) :=
      Finset.sum_lt_sum (fun b _ => (hq_gt b).le) ⟨⟨0, hM⟩, Finset.mem_univ _, hq_gt ⟨0, hM⟩⟩
    rw [hm_sum] at hsum_gt
    simpa [S] using hsum_gt
  have hS_pos : (0 : ℚ) < S := (Rat.cast_pos (K := ℝ)).mp (by linarith)
  have hS_sub : (S : ℝ) - 1 ≤ (M : ℝ) * δ₀ := by
    have hsum_lt : ∑ b : Fin M, (q b : ℝ) ≤ ∑ b : Fin M, (m b + δ₀) :=
      Finset.sum_le_sum fun b _ => (hq_lt b).le
    rw [Finset.sum_add_distrib, hm_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_lt
    have hcast : (S : ℝ) = ∑ b : Fin M, (q b : ℝ) := by simp [S]
    linarith
  let r : Fin M → ℚ := fun a => q a / S
  refine ⟨r, fun a => div_pos (hq_pos a) hS_pos, ?_, ?_⟩
  · have hsum_r : ∑ a : Fin M, r a = 1 := by
      dsimp [r]; rw [← Finset.sum_div]; exact div_self hS_pos.ne'
    exact_mod_cast hsum_r
  · have hterm : ∀ a : Fin M, |(r a : ℝ) - m a| ≤ ((q a : ℝ) - m a) + m a * ((S : ℝ) - 1) := by
      intro a
      have hr_eq : (r a : ℝ) - m a = (((q a : ℝ) - m a) - m a * ((S : ℝ) - 1)) / (S : ℝ) := by
        dsimp [r]; rw [Rat.cast_div]; field_simp [show (S : ℝ) ≠ 0 by linarith]; ring
      rw [hr_eq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (S : ℝ))]
      calc |((q a : ℝ) - m a) - m a * ((S : ℝ) - 1)| / (S : ℝ)
          ≤ |((q a : ℝ) - m a) - m a * ((S : ℝ) - 1)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hS_gt1.le
        _ = |((q a : ℝ) - m a) - m a * ((S : ℝ) - 1)| := div_one _
        _ ≤ |(q a : ℝ) - m a| + |m a * ((S : ℝ) - 1)| := abs_sub _ _
        _ = ((q a : ℝ) - m a) + m a * ((S : ℝ) - 1) := by
            rw [abs_of_pos (sub_pos.mpr (hq_gt a)),
              abs_of_nonneg (mul_nonneg (hm_nn a) (by linarith))]
    calc ∑ a : Fin M, |(r a : ℝ) - m a|
        ≤ ∑ a : Fin M, (((q a : ℝ) - m a) + m a * ((S : ℝ) - 1)) :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = ((S : ℝ) - 1) + 1 * ((S : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hm_sum]
          have hcast : ∑ a : Fin M, (q a : ℝ) = (S : ℝ) := by simp [S]
          rw [hcast]
      _ = 2 * ((S : ℝ) - 1) := by ring
      _ ≤ 2 * ((M : ℝ) * δ₀) := by linarith
      _ ≤ ε := by
          dsimp [δ₀]
          rw [mul_div_assoc', ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- **Lemma 4.2 (Existence of finite `B_k`-invariant rational designs):**
For every `k ≥ 1` and `η > 0`, there exists a `B_k`-invariant rational spherical design
of precision `η` on `S^{k-1}`. -/
theorem exists_Bk_invariant_rational_design {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    Nonempty (RationalDesign k η) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := η / 4
  have hε : 0 < ε := by positivity
  -- Unit sphere `S = {u | eucNormSq u = 1}` is compact
  let S : Set (Fin k → ℝ) := {u | eucNormSq u = 1}
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := isClosed_eq continuous_eucNormSq continuous_const
    have hbox : IsCompact (Set.univ.pi (fun _ : Fin k => Set.Icc (-1 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : S ⊆ Set.univ.pi (fun _ : Fin k => Set.Icc (-1 : ℝ) 1) := by
      intro u hu i _
      have hi : |u i| ≤ 1 := by
        have h1 := abs_apply_le_eucNorm u i
        have hu1 : eucNorm u = 1 := by unfold eucNorm; rw [hu, Real.sqrt_one]
        linarith
      exact abs_le.mp hi
    exact hbox.of_isClosed_subset hclosed hsub
  have hS_nonempty : S.Nonempty := ⟨stdBasis ⟨0, hk⟩, eucNormSq_stdBasis _⟩
  -- Cover `S` by open balls of radius `ε` centered at rational unit vectors
  have hcov : ∀ u : Fin k → ℝ, u ∈ S →
      ∃ q : Fin k → ℚ, eucNormSq (fun i => (q i : ℝ)) = 1 ∧ eucNorm ((fun i => (q i : ℝ)) - u) < ε :=
    fun u hu => exists_rat_unit_close hk hu hε
  let Qrat : Type := {q : Fin k → ℚ // eucNormSq (fun i => (q i : ℝ)) = 1}
  let ballQ : Qrat → Set (Fin k → ℝ) := fun q => {u | eucNorm (u - fun i => (q.1 i : ℝ)) < ε}
  have hopen : ∀ q : Qrat, IsOpen (ballQ q) := fun q =>
    isOpen_lt (continuous_eucNorm.comp (continuous_id.sub continuous_const)) continuous_const
  have hcover : S ⊆ ⋃ q : Qrat, ballQ q := by
    intro u hu
    obtain ⟨q, hq1, hq2⟩ := hcov u hu
    refine Set.mem_iUnion.mpr ⟨⟨q, hq1⟩, ?_⟩
    change eucNorm (u - fun i => (q i : ℝ)) < ε
    rwa [eucNorm_sub_rev]
  obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover ballQ hopen hcover
  have ht_ne : t.Nonempty := by
    obtain ⟨u, hu⟩ := hS_nonempty
    have hu' := ht hu
    simp only [Set.mem_iUnion] at hu'
    obtain ⟨q, hqt, _⟩ := hu'
    exact ⟨q, hqt⟩
  set M : ℕ := t.card
  have hM : 1 ≤ M := Finset.Nonempty.card_pos ht_ne
  let eT : Fin M ≃ t := (t.equivFin).symm
  let p : Fin M → Fin k → ℚ := fun a => (eT a).1.1
  let pR : Fin M → Fin k → ℝ := fun a i => (p a i : ℝ)
  have hp_unit : ∀ a, eucNormSq (pR a) = 1 := fun a => (eT a).1.2
  -- Disjointified measurable partition of `S` into cells `U a ⊆ ballQ (eT a)`
  let V : Fin M → Set (Fin k → ℝ) := fun a => ballQ (eT a)
  let U : Fin M → Set (Fin k → ℝ) := fun a =>
    V a \ ⋃ (b : Fin M) (_ : b < a), V b
  have hU_meas : ∀ a, MeasurableSet (U a) := fun a =>
    (hopen (eT a)).measurableSet.diff
      (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => (hopen (eT b)).measurableSet)
  have hU_sub : ∀ a, U a ⊆ V a := fun a => Set.diff_subset
  have hU_disj : Pairwise (fun a b => Disjoint (U a) (U b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hxb.2 (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hlt, hxa.1⟩⟩)
    · exact hxa.2 (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hgt, hxb.1⟩⟩)
  have hS_sub_U : S ⊆ ⋃ a : Fin M, U a := by
    intro u hu
    have hu' := ht hu
    simp only [Set.mem_iUnion] at hu'
    obtain ⟨q, hqt, hqu⟩ := hu'
    let hits : Finset (Fin M) := Finset.univ.filter fun a : Fin M => u ∈ V a
    have hhits_ne : hits.Nonempty :=
      ⟨eT.symm ⟨q, hqt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [V] using hqu⟩⟩
    let a₀ : Fin M := hits.min' hhits_ne
    have ha₀_mem : u ∈ V a₀ := (Finset.mem_filter.mp (Finset.min'_mem hits hhits_ne)).2
    refine Set.mem_iUnion.mpr ⟨a₀, ha₀_mem, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro b hba hbu
    have hle : a₀ ≤ b := Finset.min'_le hits b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu⟩)
    exact not_lt.mpr hle hba
  -- Measurable radial cones `C a ⊆ ℝ^k \ {0}`
  let normMap : (Fin k → ℝ) → (Fin k → ℝ) := fun g => (eucNorm g)⁻¹ • g
  have hnormMap_meas : Measurable normMap :=
    ((continuous_eucNorm.measurable.inv).smul measurable_id)
  let C : Fin M → Set (Fin k → ℝ) := fun a => {g | g ≠ 0} ∩ normMap ⁻¹' (U a)
  have hC_meas : ∀ a, MeasurableSet (C a) := fun a =>
    (isClosed_singleton (x := (0 : Fin k → ℝ))).isOpen_compl.measurableSet.inter
      (hnormMap_meas (hU_meas a))
  have hC_disj : Pairwise (fun a b => Disjoint (C a) (C b)) := by
    intro a b hab
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    exact (hU_disj hab).preimage normMap
  have hC_union : (⋃ a : Fin M, C a) = {g : Fin k → ℝ | g ≠ 0} := by
    ext g
    simp only [Set.mem_iUnion, C, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨_, hg, _⟩; exact hg
    · intro hg
      have hpos : 0 < eucNorm g := eucNorm_pos_iff.mpr hg
      have hunit : normMap g ∈ S := by
        change eucNormSq ((eucNorm g)⁻¹ • g) = 1
        rw [eucNormSq_smul, ← eucNorm_sq g, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hS_sub_U hunit)
      exact ⟨a, hg, ha⟩
  -- `{0}` has `stdGauss k`-measure zero because `k ≥ 1`
  have hzero_meas : stdGauss k {0} = 0 := by
    have hsub : ({0} : Set (Fin k → ℝ)) ⊆ (fun g : Fin k → ℝ => g ⟨0, hk⟩) ⁻¹' {0} := by
      intro g hg; simp [Set.mem_singleton_iff.mp hg]
    have hmp := measurePreserving_eval_stdGauss (k := k) ⟨0, hk⟩
    have h1 : stdGauss1 {0} = 0 := by
      rw [stdGauss1_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
      simp
    have hle : stdGauss k {0} ≤ stdGauss k ((fun g : Fin k → ℝ => g ⟨0, hk⟩) ⁻¹' {0}) :=
      measure_mono hsub
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, h1] at hle
    exact le_antisymm hle (zero_le _)
  -- Exact Gaussian cone weights `m a`
  let m : Fin M → ℝ := fun a => (1 / (k : ℝ)) * ∫ g in C a, eucNormSq g ∂stdGauss k
  have hm_nn : ∀ a, 0 ≤ m a := fun a =>
    mul_nonneg (by positivity) (setIntegral_nonneg (hC_meas a) fun g _ => eucNormSq_nonneg g)
  have hm_sum : ∑ a : Fin M, m a = 1 := by
    dsimp [m]
    rw [← Finset.mul_sum]
    have hsum_int : ∑ a : Fin M, ∫ g in C a, eucNormSq g ∂stdGauss k =
        ∫ g in ⋃ a ∈ (Finset.univ : Finset (Fin M)), C a, eucNormSq g ∂stdGauss k := by
      symm
      exact integral_finset_biUnion_of_pairwiseDisjoint Finset.univ C (fun a _ => hC_meas a)
        (fun a _ b _ hab => hC_disj hab) (fun a _ => (integrable_eucNormSq_stdGauss k).integrableOn)
    rw [hsum_int]
    have hunion_eq : (⋃ a ∈ (Finset.univ : Finset (Fin M)), C a) = {g : Fin k → ℝ | g ≠ 0} := by
      simpa using hC_union
    rw [hunion_eq]
    have hae : ({g : Fin k → ℝ | g ≠ 0} : Set (Fin k → ℝ)) =ᵐ[stdGauss k] Set.univ := by
      have hc : ({g : Fin k → ℝ | g ≠ 0} : Set (Fin k → ℝ))ᶜ = {0} := by ext g; simp
      rw [ae_eq_univ, hc]; exact hzero_meas
    rw [Measure.restrict_congr_set hae, Measure.restrict_univ, integral_eucNormSq_stdGauss]
    field_simp [hk_pos.ne']
  -- Approximate `m` by strictly positive rational weights `r` summing to 1
  obtain ⟨r, hr_pos, hr_sum, hr_close⟩ := exists_pos_rat_weights_close hM hm_nn hm_sum hε
  -- Index the `B_k`-symmetrized rational design by `Fin N`
  let eN : Fin (Fintype.card (SignedPerm k × Fin M)) ≃ (SignedPerm k × Fin M) :=
    (Fintype.equivFin (SignedPerm k × Fin M)).symm
  set cardBk : ℕ := Fintype.card (SignedPerm k)
  have hcardBk_pos : 0 < cardBk := Fintype.card_pos_iff.mpr ⟨(fun _ => true, Equiv.refl _)⟩
  let uDesign : Fin (Fintype.card (SignedPerm k × Fin M)) → Fin k → ℚ :=
    fun j => applySignedPermQ (eN j).1 (p (eN j).2)
  let wDesign : Fin (Fintype.card (SignedPerm k × Fin M)) → ℚ :=
    fun j => ((k : ℚ) / (cardBk : ℚ)) * r (eN j).2
  -- Master quadrature error bound for any continuous bounded Lipschitz function `Φ` on `S^{k-1}`
  have hmaster : ∀ (Φ : (Fin k → ℝ) → ℝ) (B L : ℝ), 0 ≤ B → 0 ≤ L →
      Continuous Φ →
      (∀ u, eucNormSq u = 1 → |Φ u| ≤ B) →
      (∀ u v, eucNormSq u = 1 → eucNormSq v = 1 → |Φ u - Φ v| ≤ L * eucNorm (u - v)) →
      |∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
          (wDesign j : ℝ) * Φ (fun i => (uDesign j i : ℝ)) -
        ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k| ≤
      (k : ℝ) * (B + L) * ε := by
    intro Φ B L hB hL hΦ_cont hΦ_bd hΦ_lip
    have hint_Φ : Integrable (fun z : Fin k → ℝ => eucNormSq z * Φ (normMap z)) (stdGauss k) := by
      have hmeas : AEStronglyMeasurable (fun z : Fin k → ℝ => eucNormSq z * Φ (normMap z)) (stdGauss k) :=
        (continuous_eucNormSq.measurable.mul (hΦ_cont.measurable.comp hnormMap_meas)).aestronglyMeasurable
      refine ((integrable_eucNormSq_stdGauss k).const_mul B).mono' hmeas ?_
      have hae0 : ∀ᵐ z ∂stdGauss k, z ≠ 0 := by
        rw [ae_iff]; simpa using hzero_meas
      filter_upwards [hae0] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eucNormSq_nonneg z)]
      have hunit : eucNormSq (normMap z) = 1 := by
        have hpos : 0 < eucNorm z := eucNorm_pos_iff.mpr hz
        change eucNormSq ((eucNorm z)⁻¹ • z) = 1
        rw [eucNormSq_smul, ← eucNorm_sq z, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
      have h1 := hΦ_bd (normMap z) hunit
      calc eucNormSq z * |Φ (normMap z)| ≤ eucNormSq z * B :=
            mul_le_mul_of_nonneg_left h1 (eucNormSq_nonneg z)
        _ = B * eucNormSq z := mul_comm _ _
    -- Rewrite the design sum as an average over `g : SignedPerm k`
    have hsum_avg : ∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
        (wDesign j : ℝ) * Φ (fun i => (uDesign j i : ℝ)) =
        ((cardBk : ℝ)⁻¹) * ∑ g : SignedPerm k,
          ∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) := by
      rw [Equiv.sum_comp eN (fun x : SignedPerm k × Fin M =>
        (((k : ℚ) / (cardBk : ℚ) * r x.2 : ℚ) : ℝ) *
          Φ (fun i => (applySignedPermQ x.1 (p x.2) i : ℝ)))]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hu_eq : (fun i => (applySignedPermQ g (p a) i : ℝ)) = applySignedPerm g (pR a) :=
        funext (applySignedPermQ_cast g (p a))
      rw [hu_eq]
      push_cast; ring
    rw [hsum_avg]
    -- Per-`g` error bound: `≤ k * (B + L) * ε`
    have hper_g : ∀ g : SignedPerm k,
        |∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
          ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k| ≤
        (k : ℝ) * (B + L) * ε := by
      intro g
      have hmp := measurePreserving_orth_stdGauss (signedPermEquiv g) (signedPermEquiv_orth g)
      have hint_g : ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k =
          ∫ z : Fin k → ℝ, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k := by
        have hmeas_Φ : Measurable (fun z : Fin k → ℝ => eucNormSq z * Φ (normMap z)) :=
          continuous_eucNormSq.measurable.mul (hΦ_cont.measurable.comp hnormMap_meas)
        rw [← mp_integral_comp hmp hmeas_Φ.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change eucNormSq (applySignedPerm g z) * Φ (normMap (applySignedPerm g z)) =
          eucNormSq z * Φ (applySignedPerm g (normMap z))
        rw [eucNormSq_applySignedPerm]
        congr 2
        unfold normMap eucNorm
        rw [eucNormSq_applySignedPerm]
        exact ((signedPermEquiv g).map_smul _ z).symm
      rw [hint_g]
      have hae : ({z : Fin k → ℝ | z ≠ 0} : Set (Fin k → ℝ)) =ᵐ[stdGauss k] Set.univ := by
        have hc : ({z : Fin k → ℝ | z ≠ 0} : Set (Fin k → ℝ))ᶜ = {0} := by ext z; simp
        rw [ae_eq_univ, hc]; exact hzero_meas
      have hint_g_int : Integrable (fun z : Fin k → ℝ =>
          eucNormSq z * Φ (applySignedPerm g (normMap z))) (stdGauss k) := by
        have hcomp := mp_integrable_comp hmp hint_Φ
        refine hcomp.congr (ae_of_all _ fun z => ?_)
        change eucNormSq (applySignedPerm g z) * Φ (normMap (applySignedPerm g z)) =
          eucNormSq z * Φ (applySignedPerm g (normMap z))
        rw [eucNormSq_applySignedPerm]
        congr 2
        unfold normMap eucNorm
        rw [eucNormSq_applySignedPerm]
        exact ((signedPermEquiv g).map_smul _ z).symm
      have hsplit_int : ∫ z : Fin k → ℝ, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k =
          ∑ a : Fin M, ∫ z in C a, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k := by
        have h1 : ∫ z : Fin k → ℝ, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k =
            ∫ z in ⋃ a ∈ (Finset.univ : Finset (Fin M)), C a,
              eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k := by
          have hunion_eq : (⋃ a ∈ (Finset.univ : Finset (Fin M)), C a) = {z | z ≠ 0} := by
            simpa using hC_union
          rw [hunion_eq, Measure.restrict_congr_set hae, Measure.restrict_univ]
        rw [h1]
        exact integral_finset_biUnion_of_pairwiseDisjoint Finset.univ C (fun a _ => hC_meas a)
          (fun a _ b _ hab => hC_disj hab) (fun a _ => hint_g_int.integrableOn)
      rw [hsplit_int]
      -- Split into weight approximation error + cell oscillation error
      have hmid_eq : ∀ a : Fin M, ((k : ℝ) * m a) * Φ (applySignedPerm g (pR a)) =
          ∫ z in C a, eucNormSq z * Φ (applySignedPerm g (pR a)) ∂stdGauss k := by
        intro a
        dsimp [m]
        rw [integral_mul_right]
        field_simp [hk_pos.ne']
      have htri : |∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
            ∑ a : Fin M, ∫ z in C a, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k| ≤
          |∑ a : Fin M, ((k : ℝ) * ((r a : ℝ) - m a)) * Φ (applySignedPerm g (pR a))| +
          |∑ a : Fin M, ∫ z in C a,
              eucNormSq z * (Φ (applySignedPerm g (pR a)) - Φ (applySignedPerm g (normMap z))) ∂stdGauss k| := by
        have heq : (∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
              ∑ a : Fin M, ∫ z in C a, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k) =
            (∑ a : Fin M, ((k : ℝ) * ((r a : ℝ) - m a)) * Φ (applySignedPerm g (pR a))) +
            (∑ a : Fin M, ∫ z in C a,
              eucNormSq z * (Φ (applySignedPerm g (pR a)) - Φ (applySignedPerm g (normMap z))) ∂stdGauss k) := by
          have hsub_a : ∀ a : Fin M,
              ∫ z in C a, eucNormSq z * (Φ (applySignedPerm g (pR a)) - Φ (applySignedPerm g (normMap z))) ∂stdGauss k =
              ((k : ℝ) * m a) * Φ (applySignedPerm g (pR a)) -
              ∫ z in C a, eucNormSq z * Φ (applySignedPerm g (normMap z)) ∂stdGauss k := by
            intro a
            rw [hmid_eq a, ← integral_sub
              ((integrable_eucNormSq_stdGauss k).mul_const _).integrableOn hint_g_int.integrableOn]
            refine setIntegral_congr_fun (hC_meas a) fun z _ => by ring
          simp_rw [hsub_a, Finset.sum_sub_distrib]
          have : ∑ a : Fin M, ((k : ℝ) * ((r a : ℝ) - m a)) * Φ (applySignedPerm g (pR a)) =
              ∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
              ∑ a : Fin M, ((k : ℝ) * m a) * Φ (applySignedPerm g (pR a)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          linarith
        rw [heq]; exact abs_add_le _ _
      have hterm1 : |∑ a : Fin M, ((k : ℝ) * ((r a : ℝ) - m a)) * Φ (applySignedPerm g (pR a))| ≤
          (k : ℝ) * B * ε := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ a : Fin M, |((k : ℝ) * ((r a : ℝ) - m a)) * Φ (applySignedPerm g (pR a))|
            ≤ ∑ a : Fin M, ((k : ℝ) * |(r a : ℝ) - m a|) * B := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_mul, abs_of_pos hk_pos]
              have hunit : eucNormSq (applySignedPerm g (pR a)) = 1 := by
                rw [eucNormSq_applySignedPerm, hp_unit a]
              exact mul_le_mul_of_nonneg_left (hΦ_bd _ hunit) (by positivity)
          _ = (k : ℝ) * B * ∑ a : Fin M, |(r a : ℝ) - m a| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          _ ≤ (k : ℝ) * B * ε := mul_le_mul_of_nonneg_left hr_close (by positivity)
      have hterm2 : |∑ a : Fin M, ∫ z in C a,
            eucNormSq z * (Φ (applySignedPerm g (pR a)) - Φ (applySignedPerm g (normMap z))) ∂stdGauss k| ≤
          (k : ℝ) * L * ε := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ a : Fin M, |∫ z in C a,
              eucNormSq z * (Φ (applySignedPerm g (pR a)) - Φ (applySignedPerm g (normMap z))) ∂stdGauss k|
            ≤ ∑ a : Fin M, ∫ z in C a, eucNormSq z * (L * ε) ∂stdGauss k := by
              refine Finset.sum_le_sum fun a _ => ?_
              refine le_trans (abs_integral_le_integral_abs) ?_
              refine setIntegral_mono_on ?_ ((integrable_eucNormSq_stdGauss k).mul_const _).integrableOn
                (hC_meas a) fun z hz => ?_
              · have h1 : IntegrableOn
                    (fun z => eucNormSq z * Φ (applySignedPerm g (pR a)) -
                      eucNormSq z * Φ (applySignedPerm g (normMap z))) (C a) (stdGauss k) :=
                  ((integrable_eucNormSq_stdGauss k).mul_const (Φ (applySignedPerm g (pR a)))).integrableOn.sub
                    hint_g_int.integrableOn
                exact (h1.congr_fun (fun z _ => by ring) (hC_meas a)).abs
              · rw [abs_mul, abs_of_nonneg (eucNormSq_nonneg z)]
                apply mul_le_mul_of_nonneg_left _ (eucNormSq_nonneg z)
                have hz_ne : z ≠ 0 := hz.1
                have hpos : 0 < eucNorm z := eucNorm_pos_iff.mpr hz_ne
                have hu1 : eucNormSq (applySignedPerm g (pR a)) = 1 := by
                  rw [eucNormSq_applySignedPerm, hp_unit a]
                have hu2 : eucNormSq (applySignedPerm g (normMap z)) = 1 := by
                  rw [eucNormSq_applySignedPerm]
                  change eucNormSq ((eucNorm z)⁻¹ • z) = 1
                  rw [eucNormSq_smul, ← eucNorm_sq z, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
                have hdiff_norm : eucNorm (applySignedPerm g (pR a) - applySignedPerm g (normMap z)) < ε := by
                  have hlin : applySignedPerm g (pR a) - applySignedPerm g (normMap z) =
                      applySignedPerm g (pR a - normMap z) :=
                    ((signedPermEquiv g).map_sub (pR a) (normMap z)).symm
                  rw [hlin, eucNorm, eucNormSq_applySignedPerm, ← eucNorm, eucNorm_sub_rev]
                  exact (hU_sub a hz.2)
                exact le_trans (hΦ_lip _ _ hu1 hu2) (mul_le_mul_of_nonneg_left hdiff_norm.le hL)
          _ = (L * ε) * ∑ a : Fin M, ∫ z in C a, eucNormSq z ∂stdGauss k := by
              simp_rw [integral_mul_right, ← Finset.sum_mul]; ring
          _ = (k : ℝ) * L * ε := by
              have hsum_eq : ∑ a : Fin M, ∫ z in C a, eucNormSq z ∂stdGauss k = (k : ℝ) := by
                have := hm_sum; dsimp [m] at this
                rw [← Finset.mul_sum] at this
                field_simp [hk_pos.ne'] at this; linarith
              rw [hsum_eq]; ring
      linarith
    -- Average the per-`g` bound over `SignedPerm k`
    have havg_eq : ((cardBk : ℝ)⁻¹) * (∑ g : SignedPerm k,
        ∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a))) -
        ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k =
        ((cardBk : ℝ)⁻¹) * ∑ g : SignedPerm k,
          (∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
            ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, show (Finset.univ : Finset (SignedPerm k)).card = cardBk from rfl,
        nsmul_eq_mul, mul_sub]
      have hcard_ne : (cardBk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcardBk_pos.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
    rw [havg_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg cardBk))]
    calc (cardBk : ℝ)⁻¹ * |∑ g : SignedPerm k,
          (∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
            ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k)|
        ≤ (cardBk : ℝ)⁻¹ * ∑ g : SignedPerm k,
            |∑ a : Fin M, ((k : ℝ) * (r a : ℝ)) * Φ (applySignedPerm g (pR a)) -
              ∫ z : Fin k → ℝ, eucNormSq z * Φ (normMap z) ∂stdGauss k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (cardBk : ℝ)⁻¹ * ∑ _g : SignedPerm k, ((k : ℝ) * (B + L) * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hper_g g) (by positivity)
      _ = (k : ℝ) * (B + L) * ε := by
          rw [Finset.sum_const, show (Finset.univ : Finset (SignedPerm k)).card = cardBk from rfl,
            nsmul_eq_mul]
          have hcard_ne : (cardBk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcardBk_pos.ne'
          rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  -- Assemble the `RationalDesign k η` structure!
  refine ⟨⟨Fintype.card (SignedPerm k × Fin M), uDesign, wDesign, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `hunit`
    intro j
    have hu : (fun i => (uDesign j i : ℝ)) = applySignedPerm (eN j).1 (pR (eN j).2) :=
      funext (applySignedPermQ_cast (eN j).1 (p (eN j).2))
    rw [hu, eucNormSq_applySignedPerm, hp_unit]
  · -- `hw_pos`
    intro j
    exact mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hcardBk_pos)) (hr_pos _)
  · -- `hisotropic`
    intro a b
    rw [Equiv.sum_comp eN (fun x : SignedPerm k × Fin M =>
      (((k : ℚ) / (cardBk : ℚ) * r x.2 : ℚ) : ℝ) *
        (applySignedPermQ x.1 (p x.2) a : ℝ) * (applySignedPermQ x.1 (p x.2) b : ℝ))]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ idx : Fin M,
        ∑ g : SignedPerm k, (((k : ℚ) / (cardBk : ℚ) * r idx : ℚ) : ℝ) *
          (applySignedPermQ g (p idx) a : ℝ) * (applySignedPermQ g (p idx) b : ℝ) =
        (r idx : ℝ) * (if a = b then 1 else 0) := by
      intro idx
      have hrew : ∀ g : SignedPerm k,
          (((k : ℚ) / (cardBk : ℚ) * r idx : ℚ) : ℝ) *
            (applySignedPermQ g (p idx) a : ℝ) * (applySignedPermQ g (p idx) b : ℝ) =
          (((k : ℝ) / (cardBk : ℝ)) * (r idx : ℝ)) *
            (applySignedPerm g (pR idx) a * applySignedPerm g (pR idx) b) := by
        intro g
        rw [applySignedPermQ_cast, applySignedPermQ_cast]
        push_cast; ring
      simp_rw [hrew, ← Finset.mul_sum, sum_signedPerm_mul hk (hp_unit idx) a b]
      have hcard_ne : (cardBk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcardBk_pos.ne'
      split_ifs
      · rw [mul_one]
        change ((k : ℝ) / (cardBk : ℝ)) * (r idx : ℝ) * ((cardBk : ℝ) / (k : ℝ)) = (r idx : ℝ)
        field_simp [hk_pos.ne', hcard_ne]
      · simp
    simp_rw [hinner, ← Finset.sum_mul, hr_sum, one_mul]
  · -- `hperm`
    intro σ
    let fPerm : (SignedPerm k × Fin M) ≃ (SignedPerm k × Fin M) :=
      { toFun := fun x => ((x.1.1 ∘ σ, σ.trans x.1.2), x.2)
        invFun := fun x => ((x.1.1 ∘ σ.symm, σ.symm.trans x.1.2), x.2)
        left_inv := fun ⟨⟨s, τ⟩, a⟩ => by
          ext i
          · simp [Function.comp_apply]
          · simp [Equiv.trans_apply]
          · rfl
        right_inv := fun ⟨⟨s, τ⟩, a⟩ => by
          ext i
          · simp [Function.comp_apply]
          · simp [Equiv.trans_apply]
          · rfl }
    refine ⟨(eN.trans fPerm).trans eN.symm, fun j => ⟨?_, fun i => ?_⟩⟩
    · simp [wDesign, fPerm]
    · simp [uDesign, fPerm, applySignedPermQ, Function.comp_apply, Equiv.trans_apply]
  · -- `hlip`
    intro v hv
    have hv_norm : eucNorm v = 1 := by unfold eucNorm; rw [hv, Real.sqrt_one]
    have hq := hmaster (fun u => |dot u v|) 1 1 zero_le_one zero_le_one
      (continuous_abs.comp (continuous_dot_left v))
      (fun u hu => by
        rw [abs_abs]
        have hu1 : eucNorm u = 1 := by unfold eucNorm; rw [hu, Real.sqrt_one]
        calc |dot u v| ≤ eucNorm u * eucNorm v := abs_dot_le_eucNorm_mul u v
          _ = 1 := by rw [hu1, hv_norm, mul_one])
      (fun u₁ u₂ _ _ => by
        calc |(|dot u₁ v| - |dot u₂ v|)| ≤ |dot u₁ v - dot u₂ v| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |dot (u₁ - u₂) v| := by rw [dot_sub_left]
          _ ≤ eucNorm (u₁ - u₂) * eucNorm v := abs_dot_le_eucNorm_mul _ _
          _ = 1 * eucNorm (u₁ - u₂) := by rw [hv_norm, mul_one, one_mul])
    have hint_eq : ∫ z : Fin k → ℝ, eucNormSq z * |dot (normMap z) v| ∂stdGauss k = steinerConst k := by
      have hae0 : ∀ᵐ z ∂stdGauss k, z ≠ 0 := by rw [ae_iff]; simpa using hzero_meas
      have hcongr : ∫ z : Fin k → ℝ, eucNormSq z * |dot (normMap z) v| ∂stdGauss k =
          ∫ z : Fin k → ℝ, |dot z v| * eucNorm z ∂stdGauss k := by
        refine integral_congr_ae ?_
        filter_upwards [hae0] with z hz
        have hpos : 0 < eucNorm z := eucNorm_pos_iff.mpr hz
        dsimp [normMap]
        rw [dot_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← eucNorm_sq z, sq]
        field_simp [hpos.ne']; ring
      rw [hcongr]
      obtain ⟨Q, hQ, hQv⟩ := exists_orth_map_stdBasis_zero hk hv
      have hdot_Q : ∀ x y, dot (Q x) (Q y) = dot x y := by
        intro x y; have h := hQ (x + y)
        rw [map_add, eucNormSq_add, eucNormSq_add, hQ x, hQ y] at h; linarith
      have hmp := measurePreserving_orth_stdGauss Q hQ
      have hf_cont : Continuous (fun z : Fin k → ℝ => |dot z v| * eucNorm z) :=
        (continuous_abs.comp (continuous_dot_left v)).mul continuous_eucNorm
      rw [← mp_integral_comp hmp hf_cont.aestronglyMeasurable]
      have hkpos : 0 < k := by omega
      simp only [steinerConst, hkpos, dite_true]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [← hQv, hdot_Q, dot_stdBasis_right, eucNorm, hQ, ← eucNorm]
    rw [hint_eq] at hq
    have h1 := (abs_le.mp hq).2
    dsimp [ε] at h1
    nlinarith [hk_pos, hη]
  · -- `hquad`
    intro K diam hdiam0 hdiam
    obtain ⟨c, hcK⟩ := K.nonempty
    let K₀ : CompactConvex k := translateCC K (-c)
    have hK0_norm : ∀ x ∈ K₀.carrier, eucNorm x ≤ diam := by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have : x + -c = x - c := by abel
      rw [this]; exact hdiam x hx c hcK
    have hK0_supp_bd : ∀ u, eucNormSq u = 1 → |supp K₀ u| ≤ diam := by
      intro u hu
      have h := supp_sub_le_of_bound K₀ hK0_norm u 0
      have hu1 : eucNorm u = 1 := by unfold eucNorm; rw [hu, Real.sqrt_one]
      simpa [supp_zero, hu1] using h
    have hdiff_trans :
        (∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
          ((wDesign j : ℝ) * supp K (fun i => (uDesign j i : ℝ))) • (fun i => (uDesign j i : ℝ))) -
        steinerPoint K =
        (∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
          ((wDesign j : ℝ) * supp K₀ (fun i => (uDesign j i : ℝ))) • (fun i => (uDesign j i : ℝ))) -
        steinerPoint K₀ := by
      have hst0 : steinerPoint K₀ = steinerPoint K + (-c) := steinerPoint_translate K (-c)
      have hq0 : (∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
            ((wDesign j : ℝ) * supp K₀ (fun i => (uDesign j i : ℝ))) • (fun i => (uDesign j i : ℝ))) =
          (∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
            ((wDesign j : ℝ) * supp K (fun i => (uDesign j i : ℝ))) • (fun i => (uDesign j i : ℝ))) + (-c) := by
        funext b
        dsimp only [K₀]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, supp_translateCC,
          mul_add, add_mul, Finset.sum_add_distrib]
        congr 1
        unfold dot
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        -- Reuse the isotropy proof via `eN`!
        have hiso : ∀ a₁ b₁ : Fin k,
            ∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
              (wDesign j : ℝ) * (uDesign j a₁ : ℝ) * (uDesign j b₁ : ℝ) = if a₁ = b₁ then 1 else 0 := by
          intro a₁ b₁
          rw [Equiv.sum_comp eN (fun x : SignedPerm k × Fin M =>
            (((k : ℚ) / (cardBk : ℚ) * r x.2 : ℚ) : ℝ) *
              (applySignedPermQ x.1 (p x.2) a₁ : ℝ) * (applySignedPermQ x.1 (p x.2) b₁ : ℝ))]
          rw [Fintype.sum_prod_type_right]
          have hinner : ∀ idx : Fin M,
              ∑ g : SignedPerm k, (((k : ℚ) / (cardBk : ℚ) * r idx : ℚ) : ℝ) *
                (applySignedPermQ g (p idx) a₁ : ℝ) * (applySignedPermQ g (p idx) b₁ : ℝ) =
              (r idx : ℝ) * (if a₁ = b₁ then 1 else 0) := by
            intro idx
            have hrew : ∀ g : SignedPerm k,
                (((k : ℚ) / (cardBk : ℚ) * r idx : ℚ) : ℝ) *
                  (applySignedPermQ g (p idx) a₁ : ℝ) * (applySignedPermQ g (p idx) b₁ : ℝ) =
                (((k : ℝ) / (cardBk : ℝ)) * (r idx : ℝ)) *
                  (applySignedPerm g (pR idx) a₁ * applySignedPerm g (pR idx) b₁) := by
              intro g; rw [applySignedPermQ_cast, applySignedPermQ_cast]; push_cast; ring
            simp_rw [hrew, ← Finset.mul_sum, sum_signedPerm_mul hk (hp_unit idx) a₁ b₁]
            have hcard_ne : (cardBk : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcardBk_pos.ne'
            split_ifs
            · rw [mul_one]
              change ((k : ℝ) / (cardBk : ℝ)) * (r idx : ℝ) * ((cardBk : ℝ) / (k : ℝ)) = (r idx : ℝ)
              field_simp [hk_pos.ne', hcard_ne]
            · simp
          simp_rw [hinner, ← Finset.sum_mul, hr_sum, one_mul]
        rw [Finset.sum_eq_single b]
        · have h1 := hiso b b; rw [if_pos rfl] at h1
          calc ∑ j, (wDesign j : ℝ) * ((-c) b * (uDesign j b : ℝ)) * (uDesign j b : ℝ)
              = (-c) b * ∑ j, (wDesign j : ℝ) * (uDesign j b : ℝ) * (uDesign j b : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = (-c) b := by rw [h1, mul_one]
        · intro a₁ _ hab
          have h1 := hiso a₁ b; rw [if_neg hab] at h1
          calc ∑ j, (wDesign j : ℝ) * ((-c) a₁ * (uDesign j a₁ : ℝ)) * (uDesign j b : ℝ)
              = (-c) a₁ * ∑ j, (wDesign j : ℝ) * (uDesign j a₁ : ℝ) * (uDesign j b : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [h1, mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hq0, hst0]; abel
    rw [hdiff_trans]
    apply eucNorm_eq_sup_dot _ (by positivity)
    intro v hv
    have hv_norm : eucNorm v = 1 := by unfold eucNorm; rw [hv, Real.sqrt_one]
    have hq := hmaster (fun u => supp K₀ u * dot u v) diam (2 * diam) hdiam0 (by linarith)
      ((continuous_supp K₀).mul (continuous_dot_left v))
      (fun u hu => by
        have hu1 : eucNorm u = 1 := by unfold eucNorm; rw [hu, Real.sqrt_one]
        rw [abs_mul]
        calc |supp K₀ u| * |dot u v| ≤ diam * (eucNorm u * eucNorm v) :=
              mul_le_mul (hK0_supp_bd u hu) (abs_dot_le_eucNorm_mul u v) (abs_nonneg _) hdiam0
          _ = diam := by rw [hu1, hv_norm]; ring)
      (fun u₁ u₂ hu₁ hu₂ => by
        have hu2_norm : eucNorm u₂ = 1 := by unfold eucNorm; rw [hu₂, Real.sqrt_one]
        have hsplit : supp K₀ u₁ * dot u₁ v - supp K₀ u₂ * dot u₂ v =
            (supp K₀ u₁ - supp K₀ u₂) * dot u₁ v + supp K₀ u₂ * dot (u₁ - u₂) v := by
          rw [dot_sub_left]; ring
        rw [hsplit]
        have hu1_norm : eucNorm u₁ = 1 := by unfold eucNorm; rw [hu₁, Real.sqrt_one]
        calc |(supp K₀ u₁ - supp K₀ u₂) * dot u₁ v + supp K₀ u₂ * dot (u₁ - u₂) v|
            ≤ |(supp K₀ u₁ - supp K₀ u₂) * dot u₁ v| + |supp K₀ u₂ * dot (u₁ - u₂) v| := abs_add_le _ _
          _ = |supp K₀ u₁ - supp K₀ u₂| * |dot u₁ v| + |supp K₀ u₂| * |dot (u₁ - u₂) v| := by
              rw [abs_mul, abs_mul]
          _ ≤ (diam * eucNorm (u₁ - u₂)) * (eucNorm u₁ * eucNorm v) +
              diam * (eucNorm (u₁ - u₂) * eucNorm v) :=
              add_le_add
                (mul_le_mul (supp_sub_le_of_bound K₀ hK0_norm u₁ u₂) (abs_dot_le_eucNorm_mul u₁ v)
                  (abs_nonneg _) (mul_nonneg hdiam0 (eucNorm_nonneg _)))
                (mul_le_mul (hK0_supp_bd u₂ hu₂) (abs_dot_le_eucNorm_mul (u₁ - u₂) v)
                  (abs_nonneg _) hdiam0)
          _ = 2 * diam * eucNorm (u₁ - u₂) := by rw [hu1_norm, hv_norm]; ring)
    have hdot_lhs : dot ((∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
          ((wDesign j : ℝ) * supp K₀ (fun i => (uDesign j i : ℝ))) • (fun i => (uDesign j i : ℝ))) -
          steinerPoint K₀) v =
        ∑ j : Fin (Fintype.card (SignedPerm k × Fin M)),
          (wDesign j : ℝ) * (supp K₀ (fun i => (uDesign j i : ℝ)) * dot (fun i => (uDesign j i : ℝ)) v) -
        ∫ z : Fin k → ℝ, eucNormSq z * (supp K₀ (normMap z) * dot (normMap z) v) ∂stdGauss k := by
      rw [dot_sub_left, dot_steinerPoint]
      congr 1
      · unfold dot
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      · have hae0 : ∀ᵐ z ∂stdGauss k, z ≠ 0 := by rw [ae_iff]; simpa using hzero_meas
        refine integral_congr_ae ?_
        filter_upwards [hae0] with z hz
        have hpos : 0 < eucNorm z := eucNorm_pos_iff.mpr hz
        dsimp [normMap]
        rw [supp_smul_nonneg K₀ (inv_nonneg.mpr hpos.le), dot_smul_left, ← eucNorm_sq z, sq]
        field_simp [hpos.ne']
    rw [hdot_lhs]
    have h1 := le_trans (le_abs_self _) hq
    dsimp [ε] at h1
    have h34 : (k : ℝ) * (diam + 2 * diam) * (η / 4) ≤ 2 * (k : ℝ) * η * diam := by
      have hnn : 0 ≤ (k : ℝ) * η * diam := by positivity
      linarith [show (k : ℝ) * (diam + 2 * diam) * (η / 4) = (3 / 4 : ℝ) * ((k : ℝ) * η * diam) by ring]
    exact le_trans h1 h34

end RationalDesignDefAndExistence

end RationalDesigns
end DefinableSelector

