import DefinableSelector.FlagChainNonvacuity
import DefinableSelector.EllipsoidFrame

/-!
# Membership for bodies sandwiched between two boxes of a frame

`flag_theorem_nonempty` puts one multi-scale box in the flag class. The membership step of the
adaptive tree needs every body that is sandwiched, in some orthonormal frame, between a box and a
`Λ`-times larger box whose block scales have large gaps.

* `flag_sandwich`: for block sizes `k, k₂, …, k_g ≥ 1`, a thin block `p ≥ 1` and a sandwich ratio
  `Λ ≥ 1` there are a chain and a gap threshold `δ₁ > 0` such that the chain selector is
  translation equivariant, picks a point of each body of its class, is Lipschitz there, and the
  class contains every body `K` with a frame `A` and centre `z` for which
  - `z + Aᵀ y ∈ K` whenever `|y|` is coordinatewise at most `r` on the base, the block scale
    `ρ_i` on the `i`-th later block and `0` on the thin block;
  - `|A (x - z)|` is coordinatewise at most `Λ r`, `Λ ρ_i` and `t` on `K`;
  - the scales have gaps: `ρ 0 ≤ δ₁ r`, `ρ (i+1) ≤ δ₁ ρ i`, `t ≤ δ₁ r` and `t ≤ δ₁ ρ i` on the
    blocks.
* `frame_relabel`: relabelling the coordinates of a frame by a permutation `τ` keeps the sandwich,
  with the half widths read through `τ`.
* `flag_ellipsoid`: with the ellipsoid frame of a full-dimensional body (scales `σ`), the body lies
  in the class as soon as some relabelling `τ` puts the scales into block order with
  `Win ≤ σ ∘ τ / (2n²)` and `2n σ ∘ τ ≤ Wout` for the gapped block scales.
-/

open Set Finset Matrix

namespace DefinableSelector
namespace FlagSandwich

open EuclideanGeometry GaussianSteiner ConeFrame RotatedFrame FlagChain FlagChain.Chain
  FlagChainNonvacuity

set_option maxHeartbeats 4000000 in
/-- **Membership for sandwiched bodies with gapped scales.** -/
theorem flag_sandwich (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x) (hp : 1 ≤ p)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ (c : Chain k (ks.foldr (· + ·) 0) p) (δ₁ : ℝ), 0 < δ₁ ∧
      (∀ (K : CompactConvex (k + (ks.foldr (· + ·) 0 + p)))
        (a : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ), c.sel (translateCC K a) = c.sel K + a) ∧
      (∀ K, c.Inv K → c.sel K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex (k + (ks.foldr (· + ·) 0 + p))) (δ : ℝ), c.Inv K → c.Inv L →
        0 ≤ δ → EucHausdorffLe K L δ → eucNorm (c.sel K - c.sel L) ≤ c.const * δ) ∧
      ∀ (K : CompactConvex (k + (ks.foldr (· + ·) 0 + p)))
        (A : Matrix (Fin (k + (ks.foldr (· + ·) 0 + p))) (Fin (k + (ks.foldr (· + ·) 0 + p))) ℝ)
        (hA : IsOrthMat A) (z : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ) (r : ℝ) (ρ : ℕ → ℝ)
        (t : ℝ), 0 < r → (∀ i, 0 < ρ i) → 0 ≤ t → ρ 0 ≤ δ₁ * r →
        (∀ i, ρ (i + 1) ≤ δ₁ * ρ i) → t ≤ δ₁ * r → (∀ i < ks.length, t ≤ δ₁ * ρ i) →
        (∀ y : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ,
          (∀ i, |y i| ≤ Fin.append (fun _ : Fin k => r)
            (Fin.append (c.cw ρ) (fun _ : Fin p => (0 : ℝ))) i) → z + Aᵀ *ᵥ y ∈ K.carrier) →
        (∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤ Fin.append (fun _ : Fin k => Λ * r)
            (Fin.append (c.cw fun i => Λ * ρ i) (fun _ : Fin p => t)) i) →
        c.Inv K := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨c, ε, δ₀, hε, hδ, hδh, hc⟩ := exists_chain ks k p hk hks hp (2 * (k : ℝ) * Λ)
    (2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ) * Λ) 0 (by positivity) (by positivity) le_rfl
  obtain ⟨h1, h2, h3⟩ := c.selector_theorem
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < 2 * (p : ℝ) := by linarith
  have hδ₁ : δ₀ / (2 * p) ≤ δ₀ := div_le_self hδ.le (by linarith)
  refine ⟨c, δ₀ / (2 * p), div_pos hδ hp0, h1, h2, h3, ?_⟩
  intro K A hA z r ρ t hr hρ ht hρ0 hρs htr htρ hin hout
  have hRr : ∀ x, t ≤ δ₀ / (2 * p) * x → 2 * (p : ℝ) * t ≤ δ₀ * x := by
    intro x hx
    calc 2 * (p : ℝ) * t ≤ 2 * p * (δ₀ / (2 * p) * x) := mul_le_mul_of_nonneg_left hx hp0.le
      _ = δ₀ * x := by field_simp
  refine c.inv_of_state K r ρ (fun i => 2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ) * (Λ * ρ i))
    (2 * (k : ℝ) * Λ * r) (2 * (p : ℝ) * t) 0 0 0 ?_ ?_
  · -- the flag state
    refine ⟨A, hA, A *ᵥ z, 0, 0, ?_, fun u => by simp, fun w => by simp, ?_⟩
    · intro u w hu hw
      rw [zero_mulVec, zero_mulVec, add_zero]
      refine ⟨z + Aᵀ *ᵥ Fin.append u (Fin.append w 0), hin _ fun i => ?_, ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun i => ?_) i
        · rw [Fin.append_left, Fin.append_left]
          exact (abs_apply_le_eucNorm u j).trans hu
        · rw [Fin.append_right, Fin.append_right]
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · rw [Fin.append_left, Fin.append_left]; exact c.coord_of_box ρ w hw j
          · rw [Fin.append_right, Fin.append_right]; simp
      · rw [orthEquiv_apply, mulVec_add, hA.mulVec_transpose_mulVec]
    · rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩
      simp only [orthEquiv_apply]
      have hd : ∀ i, |(A *ᵥ x1 - A *ᵥ x2) i| ≤ 2 * Fin.append (fun _ : Fin k => Λ * r)
          (Fin.append (c.cw fun i => Λ * ρ i) (fun _ : Fin p => t)) i := by
        intro i
        have e : A *ᵥ x1 - A *ᵥ x2 = A *ᵥ (x1 - z) - A *ᵥ (x2 - z) := by
          rw [mulVec_sub, mulVec_sub]; abel
        rw [e, Pi.sub_apply]
        have := abs_sub ((A *ᵥ (x1 - z)) i) ((A *ᵥ (x2 - z)) i)
        linarith [hout x1 hx1 i, hout x2 hx2 i]
      refine ⟨?_, ?_, ?_⟩
      · refine c.box_of_coord (fun i => Λ * ρ i) (fun i => mul_nonneg hΛ0 (hρ i).le) _
          fun j => ?_
        have := hd (Fin.natAdd k (Fin.castAdd p j))
        rw [Fin.append_right, Fin.append_left] at this
        exact this
      · have h1 : eucNorm (eP (k := k) (n := ks.foldr (· + ·) 0 + p) (A *ᵥ x1 - A *ᵥ x2)) ≤
            Real.sqrt (k : ℝ) * (2 * (Λ * r)) := by
          refine eucNorm_le_sqrt_card_mul (by positivity) fun j => ?_
          have := hd (Fin.castAdd (ks.foldr (· + ·) 0 + p) j)
          rw [Fin.append_left] at this
          exact this
        have h2 := mul_le_mul_of_nonneg_right (sqrt_le_nat k 0)
          (by positivity : (0 : ℝ) ≤ 2 * (Λ * r))
        simp only [add_zero] at h2
        linarith
      · have h1 : eucNorm (fP (k := ks.foldr (· + ·) 0) (n := p)
            (fP (k := k) (A *ᵥ x1 - A *ᵥ x2))) ≤ Real.sqrt (p : ℝ) * (2 * t) := by
          refine eucNorm_le_sqrt_card_mul (by linarith) fun j => ?_
          have := hd (Fin.natAdd k (Fin.natAdd (ks.foldr (· + ·) 0) j))
          rw [Fin.append_right, Fin.append_right] at this
          exact this
        have h2 := mul_le_mul_of_nonneg_right (sqrt_le_nat p 0) (by linarith : (0 : ℝ) ≤ 2 * t)
        simp only [add_zero] at h2
        rw [zero_mul, add_zero]
        linarith
  · -- the numerical conditions
    refine hc r ρ (fun i => 2 * ((ks.foldr (· + ·) 0 : ℕ) : ℝ) * (Λ * ρ i)) (2 * (k : ℝ) * Λ * r)
      (2 * (p : ℝ) * t) 0 0 0 hr (by positivity) le_rfl le_rfl hε.le le_rfl le_rfl le_rfl le_rfl
      (by positivity) (hRr r htr) hρ (fun i => by have := hρ i; positivity)
      (fun i => le_of_eq (by ring)) (hρ0.trans (mul_le_mul_of_nonneg_right hδ₁ hr.le))
      (fun i => (hρs i).trans (mul_le_mul_of_nonneg_right hδ₁ (hρ i).le))
      (fun i hi => hRr (ρ i) (htρ i hi))

lemma permMat_transpose_mulVec {m : ℕ} (τ : Fin m ≃ Fin m) (y : Fin m → ℝ) :
    (FlagSlices.permMat τ)ᵀ *ᵥ y = fun j => y (τ.symm j) := by
  have e : (FlagSlices.permMat τ)ᵀ = FlagSlices.permMat τ.symm := by
    ext i j
    simp only [FlagSlices.permMat, transpose_apply, of_apply]
    by_cases h : τ j = i
    · have h' : τ.symm i = j := by rw [← h]; simp
      rw [if_pos h, if_pos h']
    · have h' : τ.symm i ≠ j := fun h' => h (by rw [← h']; simp)
      rw [if_neg h, if_neg h']
  rw [e, FlagSlices.permMat_mulVec]; rfl

/-- **Relabelling a frame.** -/
lemma frame_relabel {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsOrthMat A) (τ : Fin m ≃ Fin m)
    {K : CompactConvex m} {z a b : Fin m → ℝ}
    (hin : ∀ y : Fin m → ℝ, (∀ i, |y i| ≤ a i) → z + Aᵀ *ᵥ y ∈ K.carrier)
    (hout : ∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤ b i) :
    ∃ A' : Matrix (Fin m) (Fin m) ℝ, IsOrthMat A' ∧
      (∀ y : Fin m → ℝ, (∀ i, |y i| ≤ a (τ i)) → z + A'ᵀ *ᵥ y ∈ K.carrier) ∧
      (∀ x ∈ K.carrier, ∀ i, |(A' *ᵥ (x - z)) i| ≤ b (τ i)) := by
  have hP1 := FlagSlices.permMat_transpose_mul τ
  have hP2 := FlagSlices.permMat_mul_transpose τ
  refine ⟨FlagSlices.permMat τ * A, ⟨?_, ?_⟩, fun y hy => ?_, fun x hx i => ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (FlagSlices.permMat τ)ᵀ, hP1,
      Matrix.one_mul, hA.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, hA.2, Matrix.one_mul, hP2]
  · rw [transpose_mul, ← mulVec_mulVec, permMat_transpose_mulVec]
    refine hin _ fun j => ?_
    have := hy (τ.symm j)
    simpa using this
  · rw [← mulVec_mulVec, FlagSlices.permMat_mulVec]
    exact hout x hx (τ i)

set_option maxHeartbeats 4000000 in
/-- **Membership from the ellipsoid frame.** -/
theorem flag_ellipsoid (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hks : ∀ x ∈ ks, 1 ≤ x) (hp : 1 ≤ p)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ (c : Chain k (ks.foldr (· + ·) 0) p) (δ₁ : ℝ), 0 < δ₁ ∧
      (∀ (K : CompactConvex (k + (ks.foldr (· + ·) 0 + p)))
        (a : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ), c.sel (translateCC K a) = c.sel K + a) ∧
      (∀ K, c.Inv K → c.sel K ∈ K.carrier) ∧
      (∀ (K L : CompactConvex (k + (ks.foldr (· + ·) 0 + p))) (δ : ℝ), c.Inv K → c.Inv L →
        0 ≤ δ → EucHausdorffLe K L δ → eucNorm (c.sel K - c.sel L) ≤ c.const * δ) ∧
      ∀ K : CompactConvex (k + (ks.foldr (· + ·) 0 + p)),
        (∃ w : Fin (k + (ks.foldr (· + ·) 0 + p) + 1) → Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ,
          (∀ i, w i ∈ K.carrier) ∧ (SimplexRounding.edgeMat w).det ≠ 0) →
        ∃ (A : Matrix (Fin (k + (ks.foldr (· + ·) 0 + p))) (Fin (k + (ks.foldr (· + ·) 0 + p))) ℝ)
          (_ : IsOrthMat A) (z σ : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ), (∀ i, 0 < σ i) ∧
          (∀ x ∈ K.carrier, ∀ i, |(A *ᵥ (x - z)) i| ≤
            2 * ((k + (ks.foldr (· + ·) 0 + p) : ℕ) : ℝ) * σ i) ∧
          (∀ y : Fin (k + (ks.foldr (· + ·) 0 + p)) → ℝ,
            (∀ i, |y i| ≤ σ i / (2 * ((k + (ks.foldr (· + ·) 0 + p) : ℕ) : ℝ) ^ 2)) →
              z + Aᵀ *ᵥ y ∈ K.carrier) ∧
          ∀ (τ : Fin (k + (ks.foldr (· + ·) 0 + p)) ≃ Fin (k + (ks.foldr (· + ·) 0 + p)))
            (r : ℝ) (ρ : ℕ → ℝ) (t : ℝ), 0 < r → (∀ i, 0 < ρ i) → 0 ≤ t → ρ 0 ≤ δ₁ * r →
            (∀ i, ρ (i + 1) ≤ δ₁ * ρ i) → t ≤ δ₁ * r → (∀ i < ks.length, t ≤ δ₁ * ρ i) →
            (∀ i, Fin.append (fun _ : Fin k => r)
              (Fin.append (c.cw ρ) (fun _ : Fin p => (0 : ℝ))) i ≤
                σ (τ i) / (2 * ((k + (ks.foldr (· + ·) 0 + p) : ℕ) : ℝ) ^ 2)) →
            (∀ i, 2 * ((k + (ks.foldr (· + ·) 0 + p) : ℕ) : ℝ) * σ (τ i) ≤
              Fin.append (fun _ : Fin k => Λ * r)
                (Fin.append (c.cw fun i => Λ * ρ i) (fun _ : Fin p => t)) i) →
            c.Inv K := by
  obtain ⟨c, δ₁, hδ, h1, h2, h3, hS⟩ := flag_sandwich ks k p hk hks hp Λ hΛ
  refine ⟨c, δ₁, hδ, h1, h2, h3, fun K hfull => ?_⟩
  obtain ⟨A, hA, z, σ, hσ, hout, hin⟩ := EllipsoidFrame.ellipsoid_frame K (by omega) hfull
  refine ⟨A, hA, z, σ, hσ, hout, hin, fun τ r ρ t hr hρ ht hρ0 hρs htr htρ hW1 hW2 => ?_⟩
  obtain ⟨A', hA', hin', hout'⟩ := frame_relabel hA τ
    (a := fun i => σ i / (2 * ((k + (ks.foldr (· + ·) 0 + p) : ℕ) : ℝ) ^ 2)) hin hout
  exact hS K A' hA' z r ρ t hr hρ ht hρ0 hρs htr htρ
    (fun y hy => hin' y fun i => (hy i).trans (hW1 i))
    (fun x hx i => (hout' x hx i).trans (hW2 i))

end FlagSandwich
end DefinableSelector
