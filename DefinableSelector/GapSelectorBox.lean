import DefinableSelector.GapSelectorRegime

/-!
# DefinableSelector.GapSelectorBox

**The regime of Theorem 10.4 is nonempty.** The box `J = [-1, 1]^k × [-r, r]^n` with `r = κ/n`
lies in `GeoRegime (1/4) κ Θ β₀ c_T Λ₀ Λ_S` (with `A = 1`, `ρ = 1`, `R_F = κ`, `e_min = e₀`,
disc radius `1`, inner ball radius `r`) when `κ` is small and `Θ, Λ₀, Λ_S` large, `β₀` small:
`box_geoRegime`. `theorem_10_4` adds this to Theorem 10.4 on the geometric regime.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector
namespace GapSelectorBox

open EuclideanGeometry GaussianSteiner ConeFrame RotatedFrame RationalDesigns SingleGapSelector
  GapSelectorLipschitz GapFrameBounds GapFrameLipschitz SelectorScale GapSelectorDesign
  GapSelectorTheorem GapSelectorParams GapSelectorRegime IntrinsicWidths SubspaceSteiner

variable {k n : ℕ}

section Box

/-- Half side lengths: `1` on `E`, `r` on `F`. -/
def boxR (k n : ℕ) (r : ℝ) : Fin (k + n) → ℝ := Fin.append (fun _ => 1) (fun _ => r)

lemma boxR_castAdd (r : ℝ) (i : Fin k) : boxR k n r (Fin.castAdd n i) = 1 := by
  simp [boxR, Fin.append_left]

lemma boxR_natAdd (r : ℝ) (j : Fin n) : boxR k n r (Fin.natAdd k j) = r := by
  simp [boxR, Fin.append_right]

lemma boxR_le_one {r : ℝ} (hr1 : r ≤ 1) (i : Fin (k + n)) : boxR k n r i ≤ 1 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [boxR_castAdd]
  · rw [boxR_natAdd]; exact hr1

lemma boxR_ge {r : ℝ} (hr1 : r ≤ 1) (i : Fin (k + n)) : r ≤ boxR k n r i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [boxR_castAdd]; exact hr1
  · rw [boxR_natAdd]

lemma boxR_nonneg {r : ℝ} (hr : 0 ≤ r) (i : Fin (k + n)) : 0 ≤ boxR k n r i := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [boxR_castAdd]; norm_num
  · rw [boxR_natAdd]; exact hr

/-- The box `∏ [-R_i, R_i]`. -/
noncomputable def boxCC (k n : ℕ) (r : ℝ) (hr : 0 ≤ r) : CompactConvex (k + n) where
  carrier := Set.pi univ fun i => Icc (-boxR k n r i) (boxR k n r i)
  nonempty := ⟨0, fun i _ => by
    have := boxR_nonneg (k := k) (n := n) hr i
    exact ⟨by simp; linarith, by simpa using this⟩⟩
  isCompact := isCompact_univ_pi fun i => isCompact_Icc
  convex := convex_pi fun i _ => convex_Icc _ _

lemma mem_boxCC {r : ℝ} {hr : 0 ≤ r} {p : Fin (k + n) → ℝ} :
    p ∈ (boxCC k n r hr).carrier ↔ ∀ i, |p i| ≤ boxR k n r i := by
  show p ∈ Set.pi univ _ ↔ _
  simp only [Set.mem_pi, mem_univ, true_implies, Set.mem_Icc, abs_le]

lemma append_mem_boxCC {r : ℝ} (hr : 0 ≤ r) {x : Fin k → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    Fin.append x (0 : Fin n → ℝ) ∈ (boxCC k n r hr).carrier := by
  rw [mem_boxCC]
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [boxR_castAdd, Fin.append_left]; exact hx i
  · rw [boxR_natAdd, Fin.append_right]; simpa using hr

lemma neg_mem_boxCC {r : ℝ} {hr : 0 ≤ r} {p : Fin (k + n) → ℝ}
    (hp : p ∈ (boxCC k n r hr).carrier) : -p ∈ (boxCC k n r hr).carrier := by
  rw [mem_boxCC] at hp ⊢
  intro i; simpa using hp i

lemma eucNorm_le_of_sq {m : ℕ} {x : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : eucNormSq x ≤ c ^ 2) :
    eucNorm x ≤ c := by
  unfold eucNorm
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt h

lemma dot_self_eq (v : Fin k → ℝ) : dot v v = eucNormSq v := by
  unfold dot eucNormSq; simp [sq]

lemma isOrthMat_one : IsOrthMat (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) := by
  constructor <;> simp

lemma rotCC_one (J : CompactConvex (k + n)) : rotCC 1 isOrthMat_one J = J := by
  apply CompactConvex.ext'
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    show (orthEquiv 1 isOrthMat_one) x ∈ J.carrier
    rw [orthEquiv_apply, one_mulVec]; exact hx
  · intro hp
    exact ⟨p, hp, by show (orthEquiv 1 isOrthMat_one) p = p; rw [orthEquiv_apply, one_mulVec]⟩

variable {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)

include hr1 in
lemma box_base (v : Fin k → ℝ) : 2 * 1 * eucNorm v ≤ ewid (boxCC k n r hr) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [eucNorm_zero, mul_zero]; exact ewid_nonneg (k := k) (n := n) _ _
  have hpos : 0 < eucNorm v := eucNorm_pos_iff.mpr hv
  set w := (eucNorm v)⁻¹ • v with hw
  have hwb : ∀ i, |w i| ≤ 1 := by
    intro i
    rw [hw, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos,
      inv_mul_le_iff₀ hpos, mul_one]
    exact abs_apply_le_eucNorm v i
  have hp := append_mem_boxCC (n := n) hr hwb
  have hp' := neg_mem_boxCC hp
  have hdot : dot (Fin.append w (0 : Fin n → ℝ)) (Fin.append v 0) = eucNorm v := by
    rw [GaussianTools.dot_append]
    have : dot (0 : Fin n → ℝ) 0 = 0 := by simp [dot]
    rw [this, add_zero, hw]
    unfold dot
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have h2 : ∑ i, v i * v i = eucNorm v ^ 2 := by
      rw [eucNorm_sq]; unfold eucNormSq; simp [sq]
    rw [h2]; field_simp
    rw [← eucNorm_sq]; ring
  have h1 := dot_le_supp (boxCC k n r hr) (Fin.append v (0 : Fin n → ℝ)) hp
  have h2 := dot_le_supp (boxCC k n r hr) (-(Fin.append v (0 : Fin n → ℝ))) hp'
  rw [dot_neg_left, dot_neg_right, neg_neg] at h2
  unfold ewid cw
  linarith

/-- The unit vector `e₀` of `ℝ^k`. -/
def emin (hk : 1 ≤ k) : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1

lemma eucNorm_emin (hk : 1 ≤ k) : eucNorm (emin hk) = 1 := by
  apply eucNorm_eq_one_of_eucNormSq
  unfold eucNormSq emin
  rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by simp [Pi.single_apply, hj])
    (by simp)]
  simp

lemma box_emin (hk : 1 ≤ k) : ewid (boxCC k n r hr) (emin hk) ≤ 2 * 1 := by
  have key : ∀ x ∈ (boxCC k n r hr).carrier,
      dot x (Fin.append (emin hk) (0 : Fin n → ℝ)) ≤ 1 := by
    intro x hx
    rw [dot_comm, ConeFrame.dot_append]
    have h0 : dot (0 : Fin n → ℝ) (fP x) = 0 := by simp [dot]
    rw [h0, add_zero]
    have e : dot (emin hk) (eP x) = x (Fin.castAdd n ⟨0, hk⟩) := by
      unfold dot emin eP
      rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    rw [e]
    have := (mem_boxCC.mp hx) (Fin.castAdd n ⟨0, hk⟩)
    rw [boxR_castAdd] at this
    exact (le_abs_self _).trans this
  obtain ⟨x, hx, hxe⟩ := exists_mem_supp (boxCC k n r hr) (Fin.append (emin hk) (0 : Fin n → ℝ))
  obtain ⟨y, hy, hye⟩ := exists_mem_supp (boxCC k n r hr) (-(Fin.append (emin hk) (0 : Fin n → ℝ)))
  have h1 := key x hx
  have h2 := key (-y) (neg_mem_boxCC hy)
  rw [dot_neg_left, ← dot_neg_right] at h2
  unfold ewid cw
  linarith

include hr1 in
lemma box_norm {p : Fin (k + n) → ℝ} (hp : p ∈ (boxCC k n r hr).carrier) :
    eucNorm p ≤ ((k + n : ℕ) : ℝ) := by
  have hm : (0 : ℝ) ≤ ((k + n : ℕ) : ℝ) := Nat.cast_nonneg _
  apply eucNorm_le_of_sq hm
  have h1 : eucNormSq p ≤ ∑ _i : Fin (k + n), (1 : ℝ) := by
    unfold eucNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    have := (mem_boxCC.mp hp i).trans (boxR_le_one hr1 i)
    have h0 := abs_nonneg (p i)
    nlinarith [sq_abs (p i)]
  have h2 : ∑ _i : Fin (k + n), (1 : ℝ) = ((k + n : ℕ) : ℝ) := by simp
  have h3 : ((k + n : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (k + n) with h | h
    · rw [h]; norm_num
    · have : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast h
      nlinarith
  linarith

lemma box_thin {κ : ℝ} (hn : 1 ≤ n) (hκ : 0 ≤ κ) (hr' : r = κ / n) :
    ThinF (boxCC k n r hr) 0 κ := by
  intro p hp
  rw [sub_zero]
  apply eucNorm_le_of_sq hκ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : eucNormSq (fP p) ≤ ∑ _j : Fin n, r ^ 2 := by
    unfold eucNormSq fP
    refine Finset.sum_le_sum fun j _ => ?_
    have := (mem_boxCC.mp hp (Fin.natAdd k j))
    rw [boxR_natAdd] at this
    have h0 := abs_nonneg (p (Fin.natAdd k j))
    nlinarith [sq_abs (p (Fin.natAdd k j))]
  have h2 : ∑ _j : Fin n, r ^ 2 = n * r ^ 2 := by simp
  have h3 : (n : ℝ) * r ^ 2 ≤ κ ^ 2 := by
    rw [hr', div_pow, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := mul_nonneg (mul_nonneg (sq_nonneg κ) hn0.le) (sub_nonneg.mpr hn1)
    nlinarith
  linarith

include hr1 in
lemma box_disc : ∀ e : Fin k → ℝ, eucNorm (e - 0) ≤ 1 →
    ∃ p ∈ (rotCC 1 isOrthMat_one (boxCC k n r hr)).carrier, eP p = e := by
  intro e he
  rw [sub_zero] at he
  rw [rotCC_one]
  exact ⟨Fin.append e 0, append_mem_boxCC hr fun i => (abs_apply_le_eucNorm e i).trans he,
    eP_append e 0⟩

include hr1 in
lemma box_ball : closedEucBall 0 r ⊆ (boxCC k n r hr).carrier := by
  intro x hx
  rw [mem_boxCC]
  intro i
  have : eucNorm (x - 0) ≤ r := hx
  rw [sub_zero] at this
  exact ((abs_apply_le_eucNorm x i).trans this).trans (boxR_ge hr1 i)

end Box

section Regime

set_option maxHeartbeats 1000000 in
/-- **A body in the regime**: the box `[-1, 1]^k × [-κ/n, κ/n]^n`. -/
theorem box_geoRegime (hk : 1 ≤ k) (hn : 1 ≤ n) {κ cT Θ β₀ Λ₀ ΛS : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hcT : 0 ≤ cT) (hκT : κ ≤ 1 / (2 * (1 + cT)))
    (hsm : (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2 ≤ 1 / 4)
    (hΘ : 4 * ((k + n : ℕ) : ℝ) ≤ Θ) (hΛ₀1 : 1 ≤ Λ₀)
    (hΛ₀ : 2 * ((k + n : ℕ) : ℝ) * (1 + cT) ≤ Λ₀)
    (hsl : (1 + cT) * n * (2 * Λ₀ + fDepth (k + n) Λ₀) ≤ ΛS * fDepth (k + n) Λ₀)
    (hβ : β₀ ≤ fDepth (k + n) Λ₀ / (4 * (1 + cT))) (hβ0 : 0 ≤ β₀) :
    GeoRegime (k := k) (n := n) (1 / 4) κ Θ β₀ cT Λ₀ ΛS
      (boxCC k n (κ / n) (by positivity)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 ≤ κ / n := by positivity
  have hr1 : κ / n ≤ 1 := by
    rw [div_le_one hn0]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set J := boxCC k n (κ / n) hr with hJ
  have hb : ∀ v, 2 * 1 * eucNorm v ≤ ewid (rotCC 1 isOrthMat_one J) v := by
    rw [rotCC_one]; exact box_base hr hr1
  have hthin : ThinF (rotCC 1 isOrthMat_one J) 0 κ := by
    rw [rotCC_one]; exact box_thin hr hn hκ.le rfl
  have hw : ewid (rotCC 1 isOrthMat_one J) (emin hk) ≤ 2 * 1 := by
    rw [rotCC_one]; exact box_emin hr hk
  have hlo := rho_ge_of_base isOrthMat_one hk hb
  have hhi := rho_le_of_thin isOrthMat_one hthin hκ.le (eucNorm_emin hk) hw
  set t := tsel (1 / 4) k J with htd
  have hte : t = 1 / 4 * rho J k := rfl
  have ht_lo : 1 / 4 ≤ t := by rw [hte]; linarith
  have ht_hi : t ≤ (1 + κ) / 4 := by rw [hte]; linarith
  have ht : 0 < t := by linarith
  have hq : 2 * κ / t ≤ 8 * κ := by
    rw [div_le_iff₀ ht]; nlinarith
  have hF : FrameHyp (rotCC 1 isOrthMat_one J) 0 1 κ t :=
    { hk := hk, hn := hn, hρ := one_pos, hbase := hb, hthin := hthin, hRF := hκ.le, ht := ht,
      htρ := by linarith, hsmall := small_mono (by positivity) hq hsm }
  have hc1 : 0 < 1 + cT := by linarith
  have hgap : 1 / (2 * (1 + cT)) ≤ 1 / (1 + cT) - κ := by
    have : 1 / (1 + cT) = 2 * (1 / (2 * (1 + cT))) := by field_simp
    linarith
  have hgap0 : 0 < 1 / (2 * (1 + cT)) := by positivity
  have hm0 : (0 : ℝ) ≤ ((k + n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf := fDepth_pos (show 1 ≤ k + n by omega) hΛ₀1
  refine ⟨⟨1, isOrthMat_one, 0, 1, κ, 0, emin hk, 0, 1, 0, κ / n, hF, by rw [mul_one],
    eucNorm_emin hk, hw, ?_, box_disc hr hr1, by positivity, box_ball hr hr1, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    rw [sub_zero]
    have h1 := box_norm hr hr1 hp
    have h2 : Θ * (1 / 4) ≤ Θ * t := mul_le_mul_of_nonneg_left ht_lo (by linarith)
    linarith
  · linarith
  · intro x hx y hy
    have h1 := diam_of_bound (fun p hp => box_norm hr hr1 hp) x hx y hy
    have h2 : ((k + n : ℕ) : ℝ) ≤ Λ₀ * (1 / (2 * (1 + cT))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
    have h3 : Λ₀ * (1 / (2 * (1 + cT))) ≤ Λ₀ * (1 / (1 + cT) - κ) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith
  · have hden : 0 < 2 * Λ₀ + fDepth (k + n) Λ₀ := by linarith
    have e : 2 * ΛS * (fDepth (k + n) Λ₀ / (2 * Λ₀ + fDepth (k + n) Λ₀) * (κ / n)) =
        2 * κ * (ΛS * fDepth (k + n) Λ₀) / ((2 * Λ₀ + fDepth (k + n) Λ₀) * n) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsl (by linarith : (0 : ℝ) ≤ 2 * κ)
    nlinarith
  · rw [mul_one]
    have h1 : β₀ * (1 + κ) ≤ β₀ * 2 := mul_le_mul_of_nonneg_left (by linarith) hβ0
    have h2 : β₀ * 2 ≤ fDepth (k + n) Λ₀ * (1 / (2 * (1 + cT))) := by
      have e : fDepth (k + n) Λ₀ * (1 / (2 * (1 + cT))) = 2 * (fDepth (k + n) Λ₀ / (4 * (1 + cT))) := by
        field_simp; ring
      rw [e]; linarith
    have h3 : fDepth (k + n) Λ₀ * (1 / (2 * (1 + cT))) ≤ fDepth (k + n) Λ₀ * (1 / (1 + cT) - κ) :=
      mul_le_mul_of_nonneg_left hgap hf.le
    linarith

end Regime

section Main

variable (k n)

/-- **Theorem 10.4 for the general-position selector, with a nonempty regime.** For `k, n ≥ 1`,
`c_T > 1/1600`, `Λ₀ ≥ 2(k+n)(1+c_T)`, `Λ_S` with `(1+c_T) n (2Λ₀ + f) ≤ Λ_S f` (`f = f_{k+n}(Λ₀)`),
`Θ ≥ 4(k+n)` and `0 < β₀ ≤ f/(4(1+c_T))`, there are designs and a `κ > 0` such that
(i) `s(K) ∈ K` and (ii) `|s(K) - s(L)| ≤ Kdim(k, n) d_H(K, L)` on
`GeoRegime (1/4) κ Θ β₀ c_T Λ₀ Λ_S`, and this regime contains the box
`[-1, 1]^k × [-κ/n, κ/n]^n`. -/
theorem theorem_10_4 (hk : 1 ≤ k) (hn : 1 ≤ n) {Θ β₀ cT Λ₀ ΛS : ℝ} (hβ₀ : 0 < β₀)
    (hcT : 1 / 1600 < cT) (hΛ₀1 : 1 ≤ Λ₀) (hΛS : 1 ≤ ΛS) (hΘ : 4 * ((k + n : ℕ) : ℝ) ≤ Θ)
    (hΛ₀ : 2 * ((k + n : ℕ) : ℝ) * (1 + cT) ≤ Λ₀)
    (hsl : (1 + cT) * n * (2 * Λ₀ + fDepth (k + n) Λ₀) ≤ ΛS * fDepth (k + n) Λ₀)
    (hβ : β₀ ≤ fDepth (k + n) Λ₀ / (4 * (1 + cT))) :
    ∃ (R : ℕ) (h ε η κ : ℝ) (D : GaussDesignData (k + n) R h ε) (Q : RationalDesign (k + n) η),
      0 < κ ∧
      (∃ K : CompactConvex (k + n), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K) ∧
      (∀ K : CompactConvex (k + n), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        designSel D Q (1 / 4) k K ∈ K.carrier) ∧
      ∀ (K L : CompactConvex (k + n)) (δ : ℝ), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS K →
        GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS L → 0 ≤ δ → EucHausdorffLe K L δ →
        eucNorm (designSel D Q (1 / 4) k K - designSel D Q (1 / 4) k L) ≤ Kdim k n * δ := by
  have hkn : 1 ≤ k + n := by omega
  have hm1 : (1 : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast hkn
  have hΘ1 : 1 ≤ Θ := by linarith
  have hcT0 : 0 ≤ cT := by linarith
  have hf₀ := fDepth_pos hkn hΛ₀1
  have hfS := fDepth_pos hkn hΛS
  set η₁ : ℝ := 1 / (16 * ((k + n : ℕ) : ℝ) * Θ) with hη₁
  have ev1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀ ≤ fDepth (k + n) Λ₀ :=
    ev_small (f := fun κ => 4 * ((k + n : ℕ) : ℝ) * (κ * η₁) * Λ₀) (by fun_prop) (by simpa)
  have ev2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 2 * ((k + n : ℕ) : ℝ) * (κ * η₁) * ΛS ≤ fDepth (k + n) ΛS :=
    ev_small (f := fun κ => 2 * ((k + n : ℕ) : ℝ) * (κ * η₁) * ΛS) (by fun_prop) (by simpa)
  have ev3 : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2 ≤ cT :=
    ev_small (f := fun κ => (24 * k * Real.sqrt (n + 2) * κ + 1 / 4 * (1 + κ) / 200) / 2)
      (by fun_prop) (by norm_num; linarith)
  have ev4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 :=
    ev_small (f := fun κ => κ) continuousAt_id (by norm_num)
  have ev5 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 / (2 * (1 + cT)) :=
    ev_small (f := fun κ => κ) continuousAt_id (by simp; positivity)
  have ev6 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * (2 * ((k + 2 : ℕ) : ℝ) * (8 * κ)) ^ 2) (by fun_prop)
      (by simp)
  obtain ⟨R, h, ε, κ, hh, hε, hκ, ⟨hη₀, hηS, hcT', hκ1, hκT, hsm⟩, ⟨D⟩, ⟨Q⟩, hP, hS⟩ :=
    gap_conditions_exist_ev k n hk hΘ1 hβ₀ _
      (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6))))).frequently
  have hreg : ∀ J : CompactConvex (k + n), GeoRegime (1 / 4) κ Θ β₀ cT Λ₀ ΛS J →
      GapRegime D Q (1 / 4) κ Θ β₀ J := fun J hJ =>
    gapRegime_of_geo D Q hP hcT' hΛ₀1 hΛS hη₀ hηS hJ
  exact ⟨R, h, ε, _, κ, D, Q, hκ,
    ⟨_, box_geoRegime hk hn hκ hκ1 hcT0 hκT hsm hΘ hΛ₀1 hΛ₀ hsl hβ hβ₀.le⟩,
    fun K hK => (hreg K hK).mem,
    fun K L δ hK hL hδ hH => designSel_lipschitz_dim D Q hP hS (hreg K hK) (hreg L hL) hδ hH⟩

end Main

end GapSelectorBox
end DefinableSelector
