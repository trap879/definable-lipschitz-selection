import DefinableSelector.Defs
import DefinableSelector.CoordAndSection
import DefinableSelector.MainTheorem
import Mathlib.Tactic

/-!
# DefinableSelector.Phase3Obstructions

Machine-checked formalization of two central Phase 3 obstruction theorems
(`DEFINABLE_SELECTOR_OBSTRUCTIONS_AND_SHARPNESS.md`):

1. **Theorem 1(a)** (`zChain_selector_exponential_lower_bound`):
   For every dimension `m ≥ 2`, threshold `θ ∈ (1/2, 1)`, step ratio `b ∈ (1/2, θ)`,
   and slack `r ∈ (0, 1/10)` with `b * (1/2 + r) < θ * (1/2 - r)`, there exist
   compact convex Z-chain polytopes `K, L` in `Fin m → ℝ` (`ℓ^∞` norm) with
   `0 < Metric.hausdorffDist K.carrier L.carrier ≤ 2 * δ` such that
   `dist (selector θ K) (selector θ L) ≥ ((2 * b) / (1 + 2 * r)) ^ (m - 1) * (2 * δ)`.

2. **Theorem 4 (`d = 3`, Corollary 4.1)** (`balanced_refinement_depth2_fails_R3`):
   For all `λ₁, λ₂ > 0` and `α ∈ (0, 1)`, there exist an 8-point finite metric
   space `Node3` with metric `rho3` and 2-dimensional compact convex polygon fibers
   `F3` in `Fin 3 → ℝ` containing `0` (hence admitting a global `0`-Lipschitz
   selection) whose depth-2 balanced refinement `G₂` fails to be Hausdorff-Lipschitz
   by factor at least `λ₂ / α`.
-/

open Set Finset

namespace DefinableSelector.Phase3Obstructions

section ZChainLowerBound

/-- Slope `σ = 2 * b / (1 + 2 * r)`. -/
noncomputable def zSlope (b r : ℝ) : ℝ := (2 * b) / (1 + 2 * r)

/-- Z-chain polytope carrier in `Fin m → ℝ` with top scale `w0`, step ratio `b`,
slack `r`, and top-coordinate restriction `x 0 ∈ [lo, hi]`. -/
def zChainCarrier : (m : ℕ) → ℝ → ℝ → ℝ → ℝ → ℝ → Set (Fin m → ℝ)
  | 0, _, _, _, _, _ => Set.univ
  | n + 1, w0, b, r, lo, hi =>
      {x : Fin (n + 1) → ℝ |
        lo ≤ x 0 ∧ x 0 ≤ hi ∧
        (∀ k : Fin (n + 1), 0 ≤ x k ∧ x k ≤ w0 * b ^ (k : ℕ)) ∧
        (∀ k : Fin n,
          zSlope b r * (x k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ))) ≤ x k.succ ∧
          x k.succ ≤ zSlope b r * x k.castSucc)}

/-- Hypothesis bundle ensuring a non-degenerate, backward-uncoupled Z-chain. -/
structure ZChainParams (w0 b r lo hi : ℝ) : Prop where
  hw0 : 0 < w0
  hb0 : 0 < b
  hb1 : b < 1
  hr0 : 0 < r
  hr10 : r < 1 / 10
  hlo0 : 0 ≤ lo
  hlo_le : lo ≤ (1 / 2 - r) * w0
  hhi_ge : (1 / 2 + r) * w0 ≤ hi
  hhi_le : hi ≤ w0

lemma zSlope_pos {b r : ℝ} (hb0 : 0 < b) (hr0 : 0 < r) : 0 < zSlope b r := by
  unfold zSlope; positivity

lemma zSlope_mul_top {w0 b r : ℝ} (hr0 : 0 < r) :
    zSlope b r * ((1 / 2 + r) * w0) = w0 * b := by
  unfold zSlope
  have hden : 1 + 2 * r ≠ 0 := by linarith
  field_simp [hden]
  ring

private lemma lo_le_hi_of_params {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    lo ≤ hi := by
  have hrw : 0 ≤ r * w0 := mul_nonneg (le_of_lt hp.hr0) (le_of_lt hp.hw0)
  linarith [hp.hlo_le, hp.hhi_ge]

private lemma lo_chain_pt_mem {n : ℕ} {w0 b r lo hi t : ℝ} (hp : ZChainParams w0 b r lo hi)
    (ht_lo : lo ≤ t) (ht_hi : t ≤ (1 / 2 - r) * w0) :
    (fun k : Fin (n + 1) => if (k : ℕ) = 0 then t else 0) ∈ zChainCarrier (n + 1) w0 b r lo hi := by
  have hσ : 0 ≤ zSlope b r := le_of_lt (zSlope_pos hp.hb0 hp.hr0)
  have hrw : 0 ≤ r * w0 := mul_nonneg (le_of_lt hp.hr0) (le_of_lt hp.hw0)
  have ht_le_hi : t ≤ hi := le_trans ht_hi (by linarith [hp.hhi_ge])
  have ht_nonneg : 0 ≤ t := le_trans hp.hlo0 ht_lo
  have ht_le_w0 : t ≤ w0 := le_trans ht_le_hi hp.hhi_le
  refine ⟨by simpa using ht_lo, by simpa using ht_le_hi, ?_, ?_⟩
  · intro k
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte, pow_zero, mul_one]
      exact ⟨ht_nonneg, ht_le_w0⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨le_rfl, mul_nonneg (le_of_lt hp.hw0) (pow_nonneg (le_of_lt hp.hb0) _)⟩
  · intro k
    have hk_succ : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
    simp only [hk_succ, ↓reduceIte]
    by_cases hk0 : (k : ℕ) = 0
    · have hkcs : (k.castSucc : ℕ) = 0 := hk0
      simp only [hkcs, hk0, ↓reduceIte, pow_zero, mul_one]
      have h1 : zSlope b r * (t - (1 / 2 - r) * w0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hσ (sub_nonpos.mpr ht_hi)
      have h2 : 0 ≤ zSlope b r * t := mul_nonneg hσ ht_nonneg
      exact ⟨h1, h2⟩
    · have hkcs : (k.castSucc : ℕ) ≠ 0 := hk0
      simp only [hkcs, ↓reduceIte, zero_sub]
      have hpos : 0 ≤ (1 / 2 - r) * (w0 * b ^ (k : ℕ)) :=
        mul_nonneg (by linarith [hp.hr10]) (mul_nonneg (le_of_lt hp.hw0) (pow_nonneg (le_of_lt hp.hb0) _))
      exact ⟨by nlinarith, by simp⟩

private lemma hi_chain_pt_mem {n : ℕ} {w0 b r lo hi t : ℝ} (hp : ZChainParams w0 b r lo hi)
    (ht_lo : (1 / 2 + r) * w0 ≤ t) (ht_hi : t ≤ hi) :
    (fun k : Fin (n + 1) => if (k : ℕ) = 0 then t else w0 * b ^ (k : ℕ)) ∈
      zChainCarrier (n + 1) w0 b r lo hi := by
  have hσ : 0 ≤ zSlope b r := le_of_lt (zSlope_pos hp.hb0 hp.hr0)
  have hrw : 0 ≤ r * w0 := mul_nonneg (le_of_lt hp.hr0) (le_of_lt hp.hw0)
  have hlo_le_t : lo ≤ t := le_trans hp.hlo_le (by linarith [ht_lo])
  have ht_nonneg : 0 ≤ t := le_trans hp.hlo0 hlo_le_t
  have ht_le_w0 : t ≤ w0 := le_trans ht_hi hp.hhi_le
  have hσ_ge_b : b ≤ zSlope b r := by
    unfold zSlope
    rw [le_div_iff₀ (by linarith [hp.hr0])]
    nlinarith [hp.hb0, hp.hr10]
  refine ⟨by simpa using hlo_le_t, by simpa using ht_hi, ?_, ?_⟩
  · intro k
    by_cases hk : (k : ℕ) = 0
    · simp only [hk, ↓reduceIte, pow_zero, mul_one]
      exact ⟨ht_nonneg, ht_le_w0⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨mul_nonneg (le_of_lt hp.hw0) (pow_nonneg (le_of_lt hp.hb0) _), le_rfl⟩
  · intro k
    have hk_succ : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
    simp only [hk_succ, ↓reduceIte, Fin.val_succ]
    have hpow : w0 * b ^ ((k : ℕ) + 1) = (w0 * b ^ (k : ℕ)) * b := by rw [pow_succ]; ring
    by_cases hk0 : (k : ℕ) = 0
    · have hkcs : (k.castSucc : ℕ) = 0 := hk0
      simp only [hkcs, hk0, ↓reduceIte, zero_add, pow_one, pow_zero, mul_one]
      have h1 : zSlope b r * (t - (1 / 2 - r) * w0) ≤ w0 * b := by
        have hsub : t - (1 / 2 - r) * w0 ≤ (1 / 2 + r) * w0 := by linarith
        calc
          zSlope b r * (t - (1 / 2 - r) * w0) ≤ zSlope b r * ((1 / 2 + r) * w0) :=
            mul_le_mul_of_nonneg_left hsub hσ
          _ = w0 * b := zSlope_mul_top hp.hr0
      have h2 : w0 * b ≤ zSlope b r * t := by
        calc
          w0 * b = zSlope b r * ((1 / 2 + r) * w0) := (zSlope_mul_top hp.hr0).symm
          _ ≤ zSlope b r * t := mul_le_mul_of_nonneg_left ht_lo hσ
      exact ⟨h1, h2⟩
    · have hkcs : (k.castSucc : ℕ) ≠ 0 := hk0
      simp only [hkcs, hk0, ↓reduceIte, Fin.coe_castSucc]
      have hwb : 0 ≤ w0 * b ^ (k : ℕ) :=
        mul_nonneg (le_of_lt hp.hw0) (pow_nonneg (le_of_lt hp.hb0) _)
      have h1 : zSlope b r * (w0 * b ^ (k : ℕ) - (1 / 2 - r) * (w0 * b ^ (k : ℕ))) ≤
          w0 * b ^ ((k : ℕ) + 1) := by
        have heq : w0 * b ^ (k : ℕ) - (1 / 2 - r) * (w0 * b ^ (k : ℕ)) =
            (1 / 2 + r) * (w0 * b ^ (k : ℕ)) := by ring
        rw [heq, hpow]
        have htop := zSlope_mul_top (w0 := w0 * b ^ (k : ℕ)) (b := b) hp.hr0
        linarith
      have h2 : w0 * b ^ ((k : ℕ) + 1) ≤ zSlope b r * (w0 * b ^ (k : ℕ)) := by
        rw [hpow, mul_comm (zSlope b r) (w0 * b ^ (k : ℕ))]
        exact mul_le_mul_of_nonneg_left hσ_ge_b hwb
      exact ⟨h1, h2⟩

lemma zChain_nonempty {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    (zChainCarrier (n + 1) w0 b r lo hi).Nonempty :=
  ⟨_, lo_chain_pt_mem hp hp.hlo_le le_rfl⟩

lemma zChain_isCompact {n : ℕ} {w0 b r lo hi : ℝ} (_hp : ZChainParams w0 b r lo hi) :
    IsCompact (zChainCarrier (n + 1) w0 b r lo hi) := by
  let box : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun k => Set.Icc 0 (w0 * b ^ (k : ℕ))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : zChainCarrier (n + 1) w0 b r lo hi ⊆ box := fun x hx k _ => hx.2.2.1 k
  refine IsCompact.of_isClosed_subset hbox ?_ hsub
  have h0 : IsClosed {x : Fin (n + 1) → ℝ | lo ≤ x 0 ∧ x 0 ≤ hi} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)
  have h1 : IsClosed {x : Fin (n + 1) → ℝ | ∀ k : Fin (n + 1), 0 ≤ x k ∧ x k ≤ w0 * b ^ (k : ℕ)} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun k =>
      (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const)
  have h2 : IsClosed {x : Fin (n + 1) → ℝ | ∀ k : Fin n,
      zSlope b r * (x k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ))) ≤ x k.succ ∧
      x k.succ ≤ zSlope b r * x k.castSucc} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun k =>
      (isClosed_le
        (continuous_const.mul ((continuous_apply k.castSucc).sub continuous_const))
        (continuous_apply k.succ)).inter
        (isClosed_le (continuous_apply k.succ) (continuous_const.mul (continuous_apply k.castSucc)))
  have heq : zChainCarrier (n + 1) w0 b r lo hi =
      ({x : Fin (n + 1) → ℝ | lo ≤ x 0 ∧ x 0 ≤ hi} ∩
        ({x : Fin (n + 1) → ℝ | ∀ k : Fin (n + 1), 0 ≤ x k ∧ x k ≤ w0 * b ^ (k : ℕ)} ∩
          {x : Fin (n + 1) → ℝ | ∀ k : Fin n,
            zSlope b r * (x k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ))) ≤ x k.succ ∧
            x k.succ ≤ zSlope b r * x k.castSucc})) := by
    ext x; simp [zChainCarrier, and_assoc]
  rw [heq]
  exact h0.inter (h1.inter h2)

lemma zChain_convex {n : ℕ} {w0 b r lo hi : ℝ} :
    Convex ℝ (zChainCarrier (n + 1) w0 b r lo hi) := by
  intro x hx y hy a b0 ha hb0 hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc lo = (a + b0) * lo := by rw [hab, one_mul]
      _ = a * lo + b0 * lo := by ring
      _ ≤ a * x 0 + b0 * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
          (mul_le_mul_of_nonneg_left hy.1 hb0)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x 0 + b0 * y 0 ≤ a * hi + b0 * hi :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb0)
      _ = (a + b0) * hi := by ring
      _ = hi := by rw [hab, one_mul]
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith [(hx.2.2.1 k).1, (hy.2.2.1 k).1], ?_⟩
    calc a * x k + b0 * y k ≤ a * (w0 * b ^ (k : ℕ)) + b0 * (w0 * b ^ (k : ℕ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.1 k).2 ha)
          (mul_le_mul_of_nonneg_left (hy.2.2.1 k).2 hb0)
      _ = (a + b0) * (w0 * b ^ (k : ℕ)) := by ring
      _ = w0 * b ^ (k : ℕ) := by rw [hab, one_mul]
  · intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hL := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 k).1 ha)
      (mul_le_mul_of_nonneg_left (hy.2.2.2 k).1 hb0)
    have hR := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2.2 k).2 ha)
      (mul_le_mul_of_nonneg_left (hy.2.2.2 k).2 hb0)
    constructor
    · have hid : zSlope b r * (a * x k.castSucc + b0 * y k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ))) =
          a * (zSlope b r * (x k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ)))) +
          b0 * (zSlope b r * (y k.castSucc - (1 / 2 - r) * (w0 * b ^ (k : ℕ)))) := by
        linear_combination zSlope b r * ((1 / 2 - r) * (w0 * b ^ (k : ℕ))) * hab
      linarith
    · linarith

noncomputable def zChainCC (n : ℕ) {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    CompactConvex (n + 1) where
  carrier := zChainCarrier (n + 1) w0 b r lo hi
  nonempty := zChain_nonempty hp
  isCompact := zChain_isCompact hp
  convex := zChain_convex

lemma zChain_coordMin_zero {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    coordMin (zChainCC n hp) 0 = lo := by
  apply le_antisymm
  · exact coordMin_le (zChainCC n hp) 0 (lo_chain_pt_mem hp le_rfl hp.hlo_le)
  · obtain ⟨x, hx, hxmin⟩ := exists_mem_coordMin (zChainCC n hp) 0
    rw [← hxmin]; exact hx.1

lemma zChain_coordMax_zero {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    coordMax (zChainCC n hp) 0 = hi := by
  apply le_antisymm
  · obtain ⟨x, hx, hxmax⟩ := exists_mem_coordMax (zChainCC n hp) 0
    rw [← hxmax]; exact hx.2.1
  · exact le_coordMax (zChainCC n hp) 0 (hi_chain_pt_mem hp hp.hhi_ge le_rfl)

lemma zChain_coordMid_zero {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    coordMid (zChainCC n hp) 0 = (lo + hi) / 2 := by
  unfold coordMid
  rw [zChain_coordMin_zero, zChain_coordMax_zero]

lemma zChain_coordWidth_zero {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    coordWidth (zChainCC n hp) 0 = hi - lo := by
  unfold coordWidth
  rw [zChain_coordMax_zero, zChain_coordMin_zero]

lemma zChain_coordMin_succ {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi)
    (j : Fin n) :
    coordMin (zChainCC n hp) j.succ = 0 := by
  apply le_antisymm
  · have hmem := lo_chain_pt_mem (n := n) hp hp.hlo_le le_rfl
    have hle := coordMin_le (zChainCC n hp) j.succ hmem
    simpa using hle
  · obtain ⟨x, hx, hxmin⟩ := exists_mem_coordMin (zChainCC n hp) j.succ
    rw [← hxmin]; exact (hx.2.2.1 j.succ).1

lemma zChain_coordMax_succ {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi)
    (j : Fin n) :
    coordMax (zChainCC n hp) j.succ = w0 * b ^ (j.succ : ℕ) := by
  apply le_antisymm
  · obtain ⟨x, hx, hxmax⟩ := exists_mem_coordMax (zChainCC n hp) j.succ
    rw [← hxmax]; exact (hx.2.2.1 j.succ).2
  · have hmem := hi_chain_pt_mem (n := n) hp hp.hhi_ge le_rfl
    have hle := le_coordMax (zChainCC n hp) j.succ hmem
    simpa using hle

lemma zChain_coordWidth_succ {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi)
    (j : Fin n) :
    coordWidth (zChainCC n hp) j.succ = w0 * b ^ (j.succ : ℕ) := by
  unfold coordWidth
  rw [zChain_coordMax_succ, zChain_coordMin_succ, sub_zero]

lemma selector_congr (θ : ℝ) : ∀ {m : ℕ} {K L : CompactConvex m},
    K.carrier = L.carrier → selector θ K = selector θ L
  | 0, _, _, _ => by funext i; exact Fin.elim0 i
  | 1, K, L, h => by
    have hmin : coordMin K 0 = coordMin L 0 := by simp [coordMin, h]
    have hmax : coordMax K 0 = coordMax L 0 := by simp [coordMax, h]
    funext i; fin_cases i
    simp [selector, coordMid, hmin, hmax]
  | m + 2, K, L, h => by
    have hcMin : ∀ i, coordMin K i = coordMin L i := fun i => by simp [coordMin, h]
    have hcMax : ∀ i, coordMax K i = coordMax L i := fun i => by simp [coordMax, h]
    have hcMid : coordMid K = coordMid L := funext fun i => by simp [coordMid, hcMin i, hcMax i]
    have hcW : ∀ i, coordWidth K i = coordWidth L i := fun i => by simp [coordWidth, hcMin i, hcMax i]
    have hD : infDiam K = infDiam L := by simp [infDiam, hcW]
    have hv : ∀ i, threshWeight θ K i = threshWeight θ L i := fun i => by simp [threshWeight, hcW i, hD]
    have hZ : totalWeight θ K = totalWeight θ L := by simp [totalWeight, hv]
    have hproj : ∀ i, (projSectionCC K i).carrier = (projSectionCC L i).carrier := by
      intro i
      change projSection K i = projSection L i
      simp only [projSection, centralSection, h, hcMid]
    simp only [selector, hZ]
    split_ifs
    · exact hcMid
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv i, hcMid, selector_congr θ (hproj i)]

lemma projSectionCC_zero_zChain {n : ℕ} {w0 b r lo hi : ℝ} (hp : ZChainParams w0 b r lo hi) :
    (projSectionCC (zChainCC (n + 1) hp) 0).carrier =
      zChainCarrier (n + 1) (w0 * b) b r
        (zSlope b r * ((lo + hi) / 2 - (1 / 2 - r) * w0))
        (zSlope b r * ((lo + hi) / 2)) := by
  set mid := (lo + hi) / 2
  have hmid_eq : coordMid (zChainCC (n + 1) hp) 0 = mid := zChain_coordMid_zero hp
  have hlo_hi : lo ≤ hi := lo_le_hi_of_params hp
  have hlo_mid : lo ≤ mid := by dsimp [mid]; linarith
  have hmid_hi : mid ≤ hi := by dsimp [mid]; linarith
  ext y
  change y ∈ projSection (zChainCC (n + 1) hp) 0 ↔ _
  simp only [projSection, centralSection, hmid_eq, mem_image, mem_inter_iff, mem_setOf_eq]
  change (∃ x, (x ∈ zChainCarrier (n + 1 + 1) w0 b r lo hi ∧ x 0 = mid) ∧ Fin.removeNth 0 x = y) ↔ _
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := (hx.2.2.2 0).1
      simpa [Fin.removeNth, hx0] using hc
    · have hc := (hx.2.2.2 0).2
      simpa [Fin.removeNth, hx0] using hc
    · intro k
      have hk := hx.2.2.1 k.succ
      simp only [Fin.removeNth, Fin.succAbove_zero, Fin.val_succ, pow_succ] at hk ⊢
      have hwb : (w0 * b) * b ^ (k : ℕ) = w0 * (b ^ (k : ℕ) * b) := by ring
      rw [hwb]
      exact hk
    · intro k
      have hk := hx.2.2.2 k.succ
      have hcs : k.succ.castSucc = k.castSucc.succ := rfl
      simp only [Fin.removeNth, Fin.succAbove_zero, Fin.val_succ, pow_succ]
      rw [hcs] at hk
      have hwb : (w0 * b) * b ^ (k : ℕ) = w0 * (b ^ (k : ℕ) * b) := by ring
      rw [hwb]
      exact hk
  · intro hy
    refine ⟨Fin.insertNth (α := fun _ => ℝ) 0 mid y, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact hlo_mid
    · exact hmid_hi
    · intro k
      refine Fin.succAboveCases 0 ?_ ?_ k
      · simp only [Fin.insertNth_apply_same, Fin.val_zero, pow_zero, mul_one]
        exact ⟨le_trans hp.hlo0 hlo_mid, le_trans hmid_hi hp.hhi_le⟩
      · intro j
        have hj := hy.2.2.1 j
        have hins := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 mid y j
        rw [hins]
        simp only [Fin.succAbove_zero, Fin.val_succ, pow_succ]
        have hwb : w0 * (b ^ (j : ℕ) * b) = (w0 * b) * b ^ (j : ℕ) := by ring
        rw [hwb]
        exact hj
    · intro k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
      · simp only [Fin.coe_castSucc, Fin.val_zero, pow_zero, mul_one]
        change zSlope b r * (mid - (1 / 2 - r) * w0) ≤ y 0 ∧ y 0 ≤ zSlope b r * mid
        exact ⟨hy.1, hy.2.1⟩
      · have hyj := hy.2.2.2 j
        have hL0 : Fin.insertNth (α := fun _ => ℝ) 0 mid y j.succ.castSucc = y j.castSucc := rfl
        have hR0 : Fin.insertNth (α := fun _ => ℝ) 0 mid y j.succ.succ = y j.succ := rfl
        rw [hL0, hR0]
        simp only [Fin.coe_castSucc, Fin.val_succ, pow_succ]
        have hwb : w0 * (b ^ (j : ℕ) * b) = (w0 * b) * b ^ (j : ℕ) := by ring
        rw [hwb]
        exact hyj
    · exact Fin.insertNth_apply_same (α := fun _ => ℝ) 0 mid y
    · funext j; simp [Fin.removeNth, Fin.insertNth]

private lemma step_zChain_params {w0 b r lo hi s : ℝ} (hp : ZChainParams w0 b r lo hi)
    (hmid : (lo + hi) / 2 = w0 / 2 + s) (hs : |s| < r * w0) :
    ZChainParams (w0 * b) b r
      (zSlope b r * ((lo + hi) / 2 - (1 / 2 - r) * w0))
      (zSlope b r * ((lo + hi) / 2)) := by
  have hσ : 0 ≤ zSlope b r := le_of_lt (zSlope_pos hp.hb0 hp.hr0)
  have hsb := abs_lt.mp hs
  have hden : 0 < 1 + 2 * r := by linarith [hp.hr0]
  have hquad : 4 * r ^ 2 + 8 * r - 1 ≤ 0 := by nlinarith [hp.hr0, hp.hr10]
  have h1 : 0 ≤ zSlope b r * ((lo + hi) / 2 - (1 / 2 - r) * w0) :=
    mul_nonneg hσ (by linarith [hsb.1])
  have h2 : zSlope b r * ((lo + hi) / 2 - (1 / 2 - r) * w0) ≤ (1 / 2 - r) * (w0 * b) := by
    rw [hmid]
    unfold zSlope
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hdiff : (1 / 2 - r) * (w0 * b) * (1 + 2 * r) - 2 * b * (w0 / 2 + s - (1 / 2 - r) * w0) =
        b * (w0 * (-(4 * r ^ 2 + 8 * r - 1)) / 2 + 2 * (r * w0 - s)) := by ring
    have hrhs : 0 ≤ b * (w0 * (-(4 * r ^ 2 + 8 * r - 1)) / 2 + 2 * (r * w0 - s)) := by
      apply mul_nonneg (le_of_lt hp.hb0)
      apply add_nonneg
      · exact div_nonneg (mul_nonneg (le_of_lt hp.hw0) (by linarith)) (by norm_num)
      · linarith [hsb.2]
    linarith
  have h3 : (1 / 2 + r) * (w0 * b) ≤ zSlope b r * ((lo + hi) / 2) := by
    rw [hmid]
    unfold zSlope
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have hdiff : 2 * b * (w0 / 2 + s) - (1 / 2 + r) * (w0 * b) * (1 + 2 * r) =
        b * (w0 * (-(4 * r ^ 2 + 8 * r - 1)) / 2 + 2 * (s + r * w0)) := by ring
    have hrhs : 0 ≤ b * (w0 * (-(4 * r ^ 2 + 8 * r - 1)) / 2 + 2 * (s + r * w0)) := by
      apply mul_nonneg (le_of_lt hp.hb0)
      apply add_nonneg
      · exact div_nonneg (mul_nonneg (le_of_lt hp.hw0) (by linarith)) (by norm_num)
      · linarith [hsb.1]
    linarith
  have h4 : zSlope b r * ((lo + hi) / 2) ≤ w0 * b := by
    rw [hmid]
    have hle : w0 / 2 + s ≤ (1 / 2 + r) * w0 := by linarith [hsb.2]
    calc
      zSlope b r * (w0 / 2 + s) ≤ zSlope b r * ((1 / 2 + r) * w0) :=
        mul_le_mul_of_nonneg_left hle hσ
      _ = w0 * b := zSlope_mul_top hp.hr0
  exact
    { hw0 := mul_pos hp.hw0 hp.hb0
      hb0 := hp.hb0
      hb1 := hp.hb1
      hr0 := hp.hr0
      hr10 := hp.hr10
      hlo0 := h1
      hlo_le := h2
      hhi_ge := h3
      hhi_le := h4 }

private lemma zChain_unique_active {n : ℕ} {w0 b r θ lo hi : ℝ}
    (_hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : ZChainParams w0 b r lo hi)
    (hact : w0 * b < θ * (hi - lo)) :
    (selector θ (zChainCC (n + 1) hp)) (Fin.last (n + 1)) =
      selector θ (projSectionCC (zChainCC (n + 1) hp) 0) (Fin.last n) := by
  set K := zChainCC (n + 1) hp
  have hw0 : coordWidth K 0 = hi - lo := zChain_coordWidth_zero hp
  have hws : ∀ j : Fin (n + 1), coordWidth K j.succ = w0 * b ^ (j.succ : ℕ) :=
    fun j => zChain_coordWidth_succ hp j
  have hpow_le : ∀ j : Fin (n + 1), w0 * b ^ (j.succ : ℕ) ≤ w0 * b := by
    intro j
    have h1 : b ^ (j.succ : ℕ) ≤ b ^ 1 :=
      pow_le_pow_of_le_one (le_of_lt hp.hb0) (le_of_lt hp.hb1) (Nat.succ_pos _)
    simpa [pow_one] using mul_le_mul_of_nonneg_left h1 (le_of_lt hp.hw0)
  have hlo_hi : lo ≤ hi := lo_le_hi_of_params hp
  have hθ_hi : θ * (hi - lo) ≤ hi - lo := mul_le_of_le_one_left (sub_nonneg.mpr hlo_hi) (le_of_lt hθ1)
  have hD : infDiam K = hi - lo := by
    apply le_antisymm
    · unfold infDiam
      split_ifs with hne
      · refine Finset.sup'_le hne _ fun i _ => ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [hw0]
        · rw [hws j]
          exact le_trans (hpow_le j) (le_trans (le_of_lt hact) hθ_hi)
      · exact False.elim (hne ⟨0, Finset.mem_univ 0⟩)
    · rw [← hw0]; exact coordWidth_le_infDiam K 0
  have hv_succ : ∀ j : Fin (n + 1), threshWeight θ K j.succ = 0 := by
    intro j
    unfold threshWeight
    rw [hws j, hD, max_eq_left_iff]
    linarith [hpow_le j, hact]
  have hv0_pos : 0 < threshWeight θ K 0 := by
    unfold threshWeight
    rw [hw0, hD]
    have hpos : 0 < hi - lo := by
      have : 0 < w0 * b := mul_pos hp.hw0 hp.hb0
      nlinarith
    have h1 : 0 < (1 - θ) * (hi - lo) := mul_pos (sub_pos.mpr hθ1) hpos
    calc
      0 < hi - lo - θ * (hi - lo) := by linarith
      _ ≤ max 0 (hi - lo - θ * (hi - lo)) := le_max_right _ _
  have hZ_eq : totalWeight θ K = threshWeight θ K 0 := by
    unfold totalWeight
    rw [Fin.sum_univ_succ]
    simp [hv_succ]
  have hZ_ne : totalWeight θ K ≠ 0 := by rw [hZ_eq]; exact ne_of_gt hv0_pos
  rw [selector]
  simp only [hZ_ne, ↓reduceDIte, Fin.sum_univ_succ, hv_succ, zero_div, zero_smul,
    Finset.sum_const_zero, add_zero]
  rw [hZ_eq, div_self (ne_of_gt hv0_pos), one_smul]
  dsimp [insertCoord]
  have hlast : Fin.last (n + 1) = Fin.succAbove 0 (Fin.last n) := rfl
  change Fin.insertNth (α := fun _ => ℝ) 0 (coordMid K 0)
      (selector θ (projSectionCC K 0)) (Fin.last (n + 1)) =
    selector θ (projSectionCC K 0) (Fin.last n)
  rw [hlast]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (coordMid K 0)
    (selector θ (projSectionCC K 0)) (Fin.last n)

private lemma zChain_selector_last_formula : ∀ (n : ℕ) {w0 b r θ lo hi s : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : ZChainParams w0 b r lo hi)
    (hmid : (lo + hi) / 2 = w0 / 2 + s)
    (hσ1 : 1 < zSlope b r)
    (hs : |s| * (zSlope b r) ^ n < r * (w0 * b ^ n))
    (hact : w0 * b < θ * (hi - lo))
    (hstep_act : b * ((1 / 2 + r) / (1 / 2 - r)) < θ),
    (selector θ (zChainCC n hp)) (Fin.last n) = (w0 * b ^ n) / 2 + (zSlope b r) ^ n * s
  | 0, w0, b, r, θ, lo, hi, s, _, _, hp, hmid, _, _, _, _ => by
    change coordMid (zChainCC 0 hp) 0 = (w0 * b ^ 0) / 2 + (zSlope b r) ^ 0 * s
    rw [zChain_coordMid_zero hp, hmid]
    simp
  | n + 1, w0, b, r, θ, lo, hi, s, hθ0, hθ1, hp, hmid, hσ1, hs, hact, hstep_act => by
    have hσ_pos : 0 < zSlope b r := zSlope_pos hp.hb0 hp.hr0
    have hs0 : |s| < r * w0 := by
      have hσpow : 1 ≤ (zSlope b r) ^ (n + 1) := one_le_pow₀ (le_of_lt hσ1)
      have hbpow : b ^ (n + 1) ≤ 1 := pow_le_one₀ (le_of_lt hp.hb0) (le_of_lt hp.hb1)
      have h1 : |s| ≤ |s| * (zSlope b r) ^ (n + 1) := le_mul_of_one_le_right (abs_nonneg s) hσpow
      have h2 : r * (w0 * b ^ (n + 1)) ≤ r * (w0 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbpow (le_of_lt hp.hw0)) (le_of_lt hp.hr0)
      linarith
    let lo' := zSlope b r * ((lo + hi) / 2 - (1 / 2 - r) * w0)
    let hi' := zSlope b r * ((lo + hi) / 2)
    have hp' := step_zChain_params hp hmid hs0
    have hmid' : (lo' + hi') / 2 = (w0 * b) / 2 + zSlope b r * s := by
      dsimp only [lo', hi']
      rw [hmid]
      have htop := zSlope_mul_top (w0 := w0) (b := b) hp.hr0
      linarith
    have hs' : |zSlope b r * s| * (zSlope b r) ^ n < r * ((w0 * b) * b ^ n) := by
      rw [abs_mul, abs_of_pos hσ_pos]
      have heq1 : zSlope b r * |s| * (zSlope b r) ^ n = |s| * (zSlope b r) ^ (n + 1) := by
        rw [pow_succ]; ring
      have heq2 : r * (w0 * b * b ^ n) = r * (w0 * b ^ (n + 1)) := by
        rw [pow_succ]; ring
      rw [heq1, heq2]; exact hs
    have hhi_lo' : hi' - lo' = (w0 * b) * ((1 / 2 - r) / (1 / 2 + r)) := by
      dsimp only [lo', hi']
      rw [← mul_sub]
      have heq : (lo + hi) / 2 - ((lo + hi) / 2 - (1 / 2 - r) * w0) = (1 / 2 - r) * w0 := by ring
      rw [heq]
      have hdiv : (1 / 2 - r) / (1 / 2 + r) = (1 - 2 * r) / (1 + 2 * r) := by
        rw [div_eq_div_iff (by linarith [hp.hr0]) (by linarith [hp.hr0])]
        ring
      rw [hdiv]
      unfold zSlope
      ring
    have hact' : (w0 * b) * b < θ * (hi' - lo') := by
      rw [hhi_lo']
      have h1 : 0 < 1 / 2 + r := by linarith [hp.hr0]
      have h2 : 0 < 1 / 2 - r := by linarith [hp.hr10]
      have hmul : b * (1 / 2 + r) < θ * (1 / 2 - r) := (div_lt_iff₀ h2).mp (by
        have heq : b * ((1 / 2 + r) / (1 / 2 - r)) = (b * (1 / 2 + r)) / (1 / 2 - r) := by ring
        linarith)
      have hdiv : b < θ * ((1 / 2 - r) / (1 / 2 + r)) := by
        rw [show θ * ((1 / 2 - r) / (1 / 2 + r)) = (θ * (1 / 2 - r)) / (1 / 2 + r) by ring]
        exact (lt_div_iff₀ h1).mpr hmul
      have hwb_pos : 0 < w0 * b := mul_pos hp.hw0 hp.hb0
      calc
        (w0 * b) * b < (w0 * b) * (θ * ((1 / 2 - r) / (1 / 2 + r))) :=
          mul_lt_mul_of_pos_left hdiv hwb_pos
        _ = θ * ((w0 * b) * ((1 / 2 - r) / (1 / 2 + r))) := by ring
    have huniq := zChain_unique_active (n := n) hθ0 hθ1 hp hact
    have hcongr := selector_congr θ (L := zChainCC n hp') (projSectionCC_zero_zChain (n := n) hp)
    have h_ih := zChain_selector_last_formula n hθ0 hθ1 hp' hmid' hσ1 hs' hact' hstep_act
    rw [huniq, hcongr, h_ih, pow_succ, pow_succ]
    ring

lemma zChain_hausdorffDist_le {n : ℕ} {b r δ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 < r) (hr10 : r < 1 / 10)
    (hδ0 : 0 < δ) (hδ_small : 2 * δ < 1 / 2 - r) :
    let hpK : ZChainParams 1 b r 0 (1 - 2 * δ) :=
      { hw0 := one_pos, hb0 := hb0, hb1 := hb1, hr0 := hr0, hr10 := hr10
        hlo0 := le_rfl, hlo_le := by linarith [hr10], hhi_ge := by linarith, hhi_le := by linarith }
    let hpL : ZChainParams 1 b r (2 * δ) 1 :=
      { hw0 := one_pos, hb0 := hb0, hb1 := hb1, hr0 := hr0, hr10 := hr10
        hlo0 := by linarith, hlo_le := by linarith, hhi_ge := by linarith [hr10], hhi_le := le_rfl }
    Metric.hausdorffDist (zChainCC n hpK).carrier (zChainCC n hpL).carrier ≤ 2 * δ := by
  intro hpK hpL
  refine hausdorffDist_le_of_forall_exists (zChainCC n hpK).isCompact (zChainCC n hpL).isCompact
    (zChainCC n hpK).nonempty (zChainCC n hpL).nonempty (by linarith) ?_ ?_
  · intro x hx
    by_cases hx2 : 2 * δ ≤ x 0
    · refine ⟨x, ⟨hx2, le_trans hx.2.1 (by linarith), hx.2.2.1, hx.2.2.2⟩, by simp; linarith⟩
    · rw [not_le] at hx2
      let y : Fin (n + 1) → ℝ := fun k => if (k : ℕ) = 0 then 2 * δ else x k
      have hy_mem : y ∈ (zChainCC n hpL).carrier := by
        refine ⟨by simp [y], by simp [y]; linarith, ?_, ?_⟩
        · intro k
          by_cases hk : (k : ℕ) = 0
          · simp only [y, hk, ↓reduceIte, pow_zero, mul_one]
            exact ⟨by linarith, by linarith [hr10]⟩
          · simp only [y, hk, ↓reduceIte]
            exact hx.2.2.1 k
        · intro k
          have hk_succ : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
          simp only [y, hk_succ, ↓reduceIte]
          by_cases hk0 : (k : ℕ) = 0
          · have hkcs : (k.castSucc : ℕ) = 0 := hk0
            simp only [hkcs, hk0, ↓reduceIte, pow_zero, mul_one]
            have hσ : 0 ≤ zSlope b r := le_of_lt (zSlope_pos hb0 hr0)
            have hlow : zSlope b r * (2 * δ - (1 / 2 - r) * 1) ≤ x k.succ :=
              le_trans (mul_nonpos_of_nonneg_of_nonpos hσ (by linarith)) (hx.2.2.1 k.succ).1
            have hk_rhs := (hx.2.2.2 k).2
            have hcs0 : k.castSucc = 0 := Fin.ext hk0
            rw [hcs0] at hk_rhs
            have hhigh : x k.succ ≤ zSlope b r * (2 * δ) :=
              le_trans hk_rhs (mul_le_mul_of_nonneg_left (le_of_lt hx2) hσ)
            exact ⟨by simpa using hlow, hhigh⟩
          · have hkcs : (k.castSucc : ℕ) ≠ 0 := hk0
            simp only [hkcs, ↓reduceIte]
            exact hx.2.2.2 k
      refine ⟨y, hy_mem, ?_⟩
      rw [dist_pi_le_iff (by linarith)]
      intro k
      by_cases hk : (k : ℕ) = 0
      · have hk_eq : k = 0 := Fin.ext hk
        subst hk_eq
        simp only [y, Fin.val_zero, ↓reduceIte, Real.dist_eq, abs_le]
        have hx0 := (hx.2.2.1 0).1
        simp only [Fin.val_zero, pow_zero, mul_one] at hx0
        constructor <;> linarith
      · simp only [y, hk, ↓reduceIte, dist_self]
        linarith
  · intro y hy
    by_cases hy2 : y 0 ≤ 1 - 2 * δ
    · refine ⟨y, ⟨le_trans (by linarith) hy.1, hy2, hy.2.2.1, hy.2.2.2⟩, by simp; linarith⟩
    · rw [not_le] at hy2
      let x : Fin (n + 1) → ℝ := fun k => if (k : ℕ) = 0 then 1 - 2 * δ else y k
      have hx_mem : x ∈ (zChainCC n hpK).carrier := by
        refine ⟨by simp [x]; linarith, by simp [x], ?_, ?_⟩
        · intro k
          by_cases hk : (k : ℕ) = 0
          · simp only [x, hk, ↓reduceIte, pow_zero, mul_one]
            exact ⟨by linarith [hr10], by linarith⟩
          · simp only [x, hk, ↓reduceIte]
            exact hy.2.2.1 k
        · intro k
          have hk_succ : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero _
          simp only [x, hk_succ, ↓reduceIte]
          by_cases hk0 : (k : ℕ) = 0
          · have hkcs : (k.castSucc : ℕ) = 0 := hk0
            simp only [hkcs, hk0, ↓reduceIte, pow_zero, mul_one]
            have hσ : 0 ≤ zSlope b r := le_of_lt (zSlope_pos hb0 hr0)
            have hk_lhs := (hy.2.2.2 k).1
            have hcs0 : k.castSucc = 0 := Fin.ext hk0
            rw [hcs0] at hk_lhs
            have hlow : zSlope b r * (1 - 2 * δ - (1 / 2 - r) * 1) ≤ y k.succ := by
              have hsub : 1 - 2 * δ - (1 / 2 - r) * 1 ≤ y 0 - (1 / 2 - r) * 1 := by linarith
              exact le_trans (mul_le_mul_of_nonneg_left hsub hσ) (by simpa [hk0] using hk_lhs)
            have hhigh : y k.succ ≤ zSlope b r * (1 - 2 * δ) := by
              have h12 : (1 / 2 + r) * 1 ≤ 1 - 2 * δ := by linarith
              have hk_up := (hy.2.2.1 k.succ).2
              simp only [Fin.val_succ, hk0, zero_add, pow_one, one_mul] at hk_up
              calc
                y k.succ ≤ 1 * b := by linarith
                _ = zSlope b r * ((1 / 2 + r) * 1) := (zSlope_mul_top hr0).symm
                _ ≤ zSlope b r * (1 - 2 * δ) := mul_le_mul_of_nonneg_left h12 hσ
            exact ⟨by simpa using hlow, hhigh⟩
          · have hkcs : (k.castSucc : ℕ) ≠ 0 := hk0
            simp only [hkcs, ↓reduceIte]
            exact hy.2.2.2 k
      refine ⟨x, hx_mem, ?_⟩
      rw [dist_pi_le_iff (by linarith)]
      intro k
      by_cases hk : (k : ℕ) = 0
      · have hk_eq : k = 0 := Fin.ext hk
        subst hk_eq
        simp only [x, Fin.val_zero, ↓reduceIte, Real.dist_eq, abs_le]
        have hy0 := (hy.2.2.1 0).2
        simp only [Fin.val_zero, pow_zero, mul_one] at hy0
        constructor <;> linarith
      · simp only [x, hk, ↓reduceIte, dist_self]
        linarith

/-- **Theorem 1(a)** (`DEFINABLE_SELECTOR_OBSTRUCTIONS_AND_SHARPNESS.md`):
For every `m ≥ 2`, `θ ∈ (1/2, 1)`, `b ∈ (1/2, θ)`, and `r ∈ (0, 1/10)` with
`b * (1/2 + r)/(1/2 - r) < θ` and `1 < 2b/(1+2r)`, and any small enough `δ > 0`,
the Z-chain pair `(K, L)` satisfies `d_{H,∞}(K, L) ≤ 2δ` and
`dist (selector θ K) (selector θ L) ≥ ((2*b)/(1+2*r))^(m-1) * (2*δ)`. -/
theorem zChain_selector_exponential_lower_bound
    {m : ℕ} (_hm : 2 ≤ m) {θ b r δ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hr0 : 0 < r) (hr10 : r < 1 / 10)
    (hσ1 : 1 < zSlope b r)
    (hstep_act : b * ((1 / 2 + r) / (1 / 2 - r)) < θ)
    (hδ0 : 0 < δ)
    (hδ_small : 2 * δ < 1 / 2 - r)
    (hact0 : b < θ * (1 - 2 * δ))
    (hδ_amp : δ * (zSlope b r) ^ (m - 1) < r * b ^ (m - 1)) :
    ∃ K L : CompactConvex m,
      Metric.hausdorffDist K.carrier L.carrier ≤ 2 * δ ∧
      (zSlope b r) ^ (m - 1) * (2 * δ) ≤ dist (selector θ K) (selector θ L) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let hpK : ZChainParams 1 b r 0 (1 - 2 * δ) :=
    { hw0 := one_pos, hb0 := hb0, hb1 := hb1, hr0 := hr0, hr10 := hr10
      hlo0 := le_rfl, hlo_le := by linarith [hr10], hhi_ge := by linarith, hhi_le := by linarith }
  let hpL : ZChainParams 1 b r (2 * δ) 1 :=
    { hw0 := one_pos, hb0 := hb0, hb1 := hb1, hr0 := hr0, hr10 := hr10
      hlo0 := by linarith, hlo_le := by linarith, hhi_ge := by linarith [hr10], hhi_le := le_rfl }
  refine ⟨zChainCC n hpK, zChainCC n hpL, zChain_hausdorffDist_le hb0 hb1 hr0 hr10 hδ0 hδ_small, ?_⟩
  have hfK := zChain_selector_last_formula n hθ0 hθ1 hpK (s := -δ)
    (by ring) hσ1 (by simpa [abs_neg, abs_of_pos hδ0] using hδ_amp) (by simpa using hact0) hstep_act
  have hfL := zChain_selector_last_formula n hθ0 hθ1 hpL (s := δ)
    (by ring) hσ1 (by simpa [abs_of_pos hδ0] using hδ_amp) (by simpa using hact0) hstep_act
  have hdiff : |(selector θ (zChainCC n hpK)) (Fin.last n) -
      (selector θ (zChainCC n hpL)) (Fin.last n)| = (zSlope b r) ^ n * (2 * δ) := by
    rw [hfK, hfL]
    have heq : (1 * b ^ n / 2 + zSlope b r ^ n * -δ) - (1 * b ^ n / 2 + zSlope b r ^ n * δ) =
        -(zSlope b r ^ n * (2 * δ)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt (zSlope_pos hb0 hr0)) _) (by linarith))]
  have hle : |(selector θ (zChainCC n hpK)) (Fin.last n) -
      (selector θ (zChainCC n hpL)) (Fin.last n)| ≤ dist (selector θ (zChainCC n hpK)) (selector θ (zChainCC n hpL)) := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (selector θ (zChainCC n hpK) - selector θ (zChainCC n hpL)) (Fin.last n)
  simpa [Nat.add_sub_cancel] using hdiff ▸ hle

end ZChainLowerBound

section R3BalancedRefinementDepth2

/-- The 8 vertices of the `d = 3` rooted binary-tree metric space `X_3`:
`x`, root `y`, depth-1 nodes `u s1`, and depth-2 leaves `leaf s1 s2`. -/
inductive Node3 : Type
  | x : Node3
  | y : Node3
  | u : Bool → Node3
  | leaf : Bool → Bool → Node3
  deriving DecidableEq

/-- Signed coordinate weight `±1` from `Bool`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Path length from each node to root `y` (`d = 3`, edge lengths `δ`, `1 - δ`, `ε`). -/
def treeDepthDist (δ ε : ℝ) : Node3 → ℝ
  | .x => δ
  | .y => 0
  | .u _ => 1 - δ
  | .leaf _ _ => (1 - δ) + ε

/-- Exact tree metric `ρ(v, w)` on `Node3`. -/
def rho3 (δ ε : ℝ) : Node3 → Node3 → ℝ
  | a, b =>
    if a = b then 0
    else match a, b with
    | .u s1, .leaf t1 _ => if s1 = t1 then ε else 2 * (1 - δ) + ε
    | .leaf t1 _, .u s1 => if s1 = t1 then ε else 2 * (1 - δ) + ε
    | .leaf s1 _, .leaf t1 _ => if s1 = t1 then 2 * ε else 2 * (1 - δ) + 2 * ε
    | _, _ => treeDepthDist δ ε a + treeDepthDist δ ε b

lemma rho3_self (δ ε : ℝ) (a : Node3) : rho3 δ ε a a = 0 := by
  simp [rho3]

lemma rho3_nonneg {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (a b : Node3) : 0 ≤ rho3 δ ε a b := by
  cases a <;> cases b <;> simp [rho3, treeDepthDist] <;>
    (try split_ifs) <;> linarith

lemma rho3_pos {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    {a b : Node3} (hab : a ≠ b) : 0 < rho3 δ ε a b := by
  cases a <;> cases b <;> simp [rho3, hab, treeDepthDist] <;>
    (try contradiction) <;> (try split_ifs) <;> linarith

lemma rho3_symm (δ ε : ℝ) (a b : Node3) : rho3 δ ε a b = rho3 δ ε b a := by
  cases a <;> cases b <;> simp [rho3, eq_comm] <;>
    (try split_ifs) <;> (try ring)

lemma rho3_triangle {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε)
    (a b c : Node3) : rho3 δ ε a c ≤ rho3 δ ε a b + rho3 δ ε b c := by
  cases a <;> cases b <;> cases c <;> simp [rho3, treeDepthDist] <;>
    (repeat split_ifs) <;> (try simp_all) <;> linarith

/-- 2D convex polygon fibers `F3(v) ⊆ Fin 3 → ℝ` inside `[-M, M]^3`:
* internal nodes `{x, y, u ±}` have `z 1 = 0` (2D square),
* leaves `leaf s1 s2` have `sgn s1 * z 0 + sgn s2 * c2 * z 1 + α * z 2 = 0` (2D polygons). -/
def F3 (c2 α M : ℝ) : Node3 → Set (Fin 3 → ℝ)
  | .x | .y | .u _ => {z | (∀ i, |z i| ≤ M) ∧ z 1 = 0}
  | .leaf s1 s2 => {z | (∀ i, |z i| ≤ M) ∧ sgn s1 * z 0 + sgn s2 * c2 * z 1 + α * z 2 = 0}

lemma zero_mem_F3 {c2 α M : ℝ} (hM : 0 ≤ M) (v : Node3) : (0 : Fin 3 → ℝ) ∈ F3 c2 α M v := by
  cases v <;> simp [F3, hM]

/-- `λ`-balanced refinement of `F` on `Node3`. -/
def balRef3 (δ ε : ℝ) (F : Node3 → Set (Fin 3 → ℝ)) (lam : ℝ) (v : Node3) : Set (Fin 3 → ℝ) :=
  {p | ∀ w : Node3, ∃ q ∈ F w, dist p q ≤ lam * rho3 δ ε v w}

/-- Every `p ∈ G₂(y)` has `p 2 ≤ (λ₂ (1 - δ) (1 + α) + λ₁ ε (1 + c₂ + α)) / α`. -/
lemma G2_y_z_le {δ ε c2 α M lam1 lam2 : ℝ}
    (_hδ0 : 0 < δ) (_hδ1 : δ < 1) (_hε0 : 0 < ε) (hc2 : 0 < c2) (hα : 0 < α)
    (_hlam1 : 0 ≤ lam1) (_hlam2 : 0 ≤ lam2)
    {p : Fin 3 → ℝ} (hp : p ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.y) :
    p 2 ≤ (lam2 * (1 - δ) * (1 + α) + lam1 * ε * (1 + c2 + α)) / α := by
  obtain ⟨q_pos, hq_pos, hd_pos⟩ := hp (.u true)
  obtain ⟨q_neg, hq_neg, hd_neg⟩ := hp (.u false)
  obtain ⟨r_pp, hr_pp, hdr_pp⟩ := hq_pos (.leaf true true)
  obtain ⟨r_pm, hr_pm, hdr_pm⟩ := hq_pos (.leaf true false)
  obtain ⟨r_mp, hr_mp, hdr_mp⟩ := hq_neg (.leaf false true)
  obtain ⟨r_mm, hr_mm, hdr_mm⟩ := hq_neg (.leaf false false)
  have hrho_yu : ∀ b : Bool, rho3 δ ε .y (.u b) = 1 - δ := fun b => by
    cases b <;> simp [rho3, treeDepthDist]
  have hrho_ul : ∀ b c : Bool, rho3 δ ε (.u b) (.leaf b c) = ε := fun b c => by
    cases b <;> cases c <;> simp [rho3]
  have hr_eq : ∀ s1 s2 : Bool, ∀ r ∈ F3 c2 α M (.leaf s1 s2),
      sgn s1 * r 0 + sgn s2 * c2 * r 1 + α * r 2 = 0 := fun _ _ _ hr => hr.2
  have h_diff_bound : ∀ (a b : Fin 3 → ℝ) (t : ℝ), dist a b ≤ t → ∀ i, |a i - b i| ≤ t := by
    intro a b t h i
    simpa [Real.dist_eq] using le_trans (dist_le_pi_dist a b i) h
  have hp_pos := h_diff_bound p q_pos (lam2 * (1 - δ)) (by simpa [hrho_yu true] using hd_pos)
  have hp_neg := h_diff_bound p q_neg (lam2 * (1 - δ)) (by simpa [hrho_yu false] using hd_neg)
  have hq_pp := h_diff_bound q_pos r_pp (lam1 * ε) (by simpa [hrho_ul true true] using hdr_pp)
  have hq_pm := h_diff_bound q_pos r_pm (lam1 * ε) (by simpa [hrho_ul true false] using hdr_pm)
  have hq_mp := h_diff_bound q_neg r_mp (lam1 * ε) (by simpa [hrho_ul false true] using hdr_mp)
  have hq_mm := h_diff_bound q_neg r_mm (lam1 * ε) (by simpa [hrho_ul false false] using hdr_mm)
  have e_pp := hr_eq true true r_pp hr_pp
  have e_pm := hr_eq true false r_pm hr_pm
  have e_mp := hr_eq false true r_mp hr_mp
  have e_mm := hr_eq false false r_mm hr_mm
  simp only [sgn, Bool.false_eq_true, ↓reduceIte] at e_pp e_pm e_mp e_mm
  have hc2_0 : 0 ≤ c2 := le_of_lt hc2
  have hα_0 : 0 ≤ α := le_of_lt hα
  have hpp0 : r_pp 0 ≤ q_pos 0 + lam1 * ε := by linarith [(abs_le.mp (hq_pp 0)).1]
  have hpp1 : q_pos 1 - r_pp 1 ≤ lam1 * ε := (abs_le.mp (hq_pp 1)).2
  have hpp2 : q_pos 2 - r_pp 2 ≤ lam1 * ε := (abs_le.mp (hq_pp 2)).2
  have hpm0 : r_pm 0 ≤ q_pos 0 + lam1 * ε := by linarith [(abs_le.mp (hq_pm 0)).1]
  have hpm1 : r_pm 1 - q_pos 1 ≤ lam1 * ε := by linarith [(abs_le.mp (hq_pm 1)).1]
  have hpm2 : q_pos 2 - r_pm 2 ≤ lam1 * ε := (abs_le.mp (hq_pm 2)).2
  have hpos_avg : q_pos 0 + α * q_pos 2 ≤ lam1 * ε * (1 + c2 + α) := by
    have hc2_d : c2 * ((q_pos 1 - r_pp 1) + (r_pm 1 - q_pos 1)) ≤ c2 * (2 * (lam1 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc2_0
    have hα_d : α * ((q_pos 2 - r_pp 2) + (q_pos 2 - r_pm 2)) ≤ α * (2 * (lam1 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hα_0
    have heq : 2 * (q_pos 0 + α * q_pos 2) =
        (q_pos 0 - r_pp 0) + (q_pos 0 - r_pm 0) +
        c2 * ((q_pos 1 - r_pp 1) + (r_pm 1 - q_pos 1)) +
        α * ((q_pos 2 - r_pp 2) + (q_pos 2 - r_pm 2)) := by
      linear_combination e_pp + e_pm
    have hq0_p1 : q_pos 0 - r_pp 0 ≤ lam1 * ε := (abs_le.mp (hq_pp 0)).2
    have hq0_p2 : q_pos 0 - r_pm 0 ≤ lam1 * ε := (abs_le.mp (hq_pm 0)).2
    linarith
  have hmp0 : r_mp 0 - q_neg 0 ≤ lam1 * ε := by linarith [(abs_le.mp (hq_mp 0)).1]
  have hmp1 : q_neg 1 - r_mp 1 ≤ lam1 * ε := (abs_le.mp (hq_mp 1)).2
  have hmp2 : q_neg 2 - r_mp 2 ≤ lam1 * ε := (abs_le.mp (hq_mp 2)).2
  have hmm0 : r_mm 0 - q_neg 0 ≤ lam1 * ε := by linarith [(abs_le.mp (hq_mm 0)).1]
  have hmm1 : r_mm 1 - q_neg 1 ≤ lam1 * ε := by linarith [(abs_le.mp (hq_mm 1)).1]
  have hmm2 : q_neg 2 - r_mm 2 ≤ lam1 * ε := (abs_le.mp (hq_mm 2)).2
  have hneg_avg : -q_neg 0 + α * q_neg 2 ≤ lam1 * ε * (1 + c2 + α) := by
    have hc2_d : c2 * ((q_neg 1 - r_mp 1) + (r_mm 1 - q_neg 1)) ≤ c2 * (2 * (lam1 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc2_0
    have hα_d : α * ((q_neg 2 - r_mp 2) + (q_neg 2 - r_mm 2)) ≤ α * (2 * (lam1 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hα_0
    have heq : 2 * (-q_neg 0 + α * q_neg 2) =
        (r_mp 0 - q_neg 0) + (r_mm 0 - q_neg 0) +
        c2 * ((q_neg 1 - r_mp 1) + (r_mm 1 - q_neg 1)) +
        α * ((q_neg 2 - r_mp 2) + (q_neg 2 - r_mm 2)) := by
      linear_combination e_mp + e_mm
    linarith
  have hp_p0 : p 0 - q_pos 0 ≤ lam2 * (1 - δ) := (abs_le.mp (hp_pos 0)).2
  have hp_p2 : α * (p 2 - q_pos 2) ≤ α * (lam2 * (1 - δ)) :=
    mul_le_mul_of_nonneg_left (abs_le.mp (hp_pos 2)).2 hα_0
  have hp_n0 : q_neg 0 - p 0 ≤ lam2 * (1 - δ) := by linarith [(abs_le.mp (hp_neg 0)).1]
  have hp_n2 : α * (p 2 - q_neg 2) ≤ α * (lam2 * (1 - δ)) :=
    mul_le_mul_of_nonneg_left (abs_le.mp (hp_neg 2)).2 hα_0
  rw [le_div_iff₀ hα]
  linarith

private lemma mem_G1_of_bounds {δ ε c2 α M lam1 : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hε0 : 0 < ε) (_hε1 : ε < 1) (hc2 : 0 ≤ c2) (hα : 0 < α)
    (hlam1 : 0 < lam1)
    {v : Node3} {p : Fin 3 → ℝ}
    (hp1 : p 1 = 0)
    (hpM : ∀ i, |p i| ≤ M - lam1 * (2 * (1 - δ) + 2 * ε))
    (hleaves : ∀ s1 s2 : Bool,
      |sgn s1 * p 0 + sgn s2 * c2 * p 1 + α * p 2| ≤ lam1 * rho3 δ ε v (.leaf s1 s2) * (1 + c2 + α)) :
    p ∈ balRef3 δ ε (F3 c2 α M) lam1 v := by
  have hδ1 : δ < 1 := by linarith
  have hrho_max : ∀ w, rho3 δ ε v w ≤ 2 * (1 - δ) + 2 * ε := by
    intro w
    cases v <;> cases w <;> simp [rho3, treeDepthDist] <;> (try split_ifs) <;> linarith
  intro w
  cases w with
  | x | y | u _ =>
    refine ⟨p, ⟨fun i => ?_, hp1⟩, ?_⟩
    · have h1 := hpM i
      have h0 : 0 ≤ lam1 * (2 * (1 - δ) + 2 * ε) :=
        mul_nonneg (le_of_lt hlam1) (by linarith)
      linarith
    · simp; exact mul_nonneg (le_of_lt hlam1) (rho3_nonneg hδ0 hδ1 hε0 v _)
  | leaf s1 s2 =>
    set N := 1 + c2 + α
    have hN : 0 < N := by dsimp [N]; linarith
    set dotp := sgn s1 * p 0 + sgn s2 * c2 * p 1 + α * p 2
    set step := dotp / N
    have hstep_abs : |step| ≤ lam1 * rho3 δ ε v (.leaf s1 s2) := by
      dsimp [step, dotp]
      rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
      exact hleaves s1 s2
    let q : Fin 3 → ℝ := ![p 0 - sgn s1 * step, p 1 - sgn s2 * step, p 2 - step]
    refine ⟨q, ⟨fun i => ?_, ?_⟩, ?_⟩
    · have hstep_le : |step| ≤ lam1 * (2 * (1 - δ) + 2 * ε) :=
        le_trans hstep_abs (mul_le_mul_of_nonneg_left (hrho_max _) (le_of_lt hlam1))
      fin_cases i
      · simp only [q, Matrix.cons_val_zero]
        calc |p 0 - sgn s1 * step| ≤ |p 0| + |sgn s1 * step| := abs_sub _ _
          _ = |p 0| + |step| := by rw [abs_mul, abs_sgn, one_mul]
          _ ≤ M := by linarith [hpM 0]
      · simp only [q, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        calc |p 1 - sgn s2 * step| ≤ |p 1| + |sgn s2 * step| := abs_sub _ _
          _ = |p 1| + |step| := by rw [abs_mul, abs_sgn, one_mul]
          _ ≤ M := by linarith [hpM 1]
      · simp only [q, Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        calc |p 2 - step| ≤ |p 2| + |step| := abs_sub _ _
          _ ≤ M := by linarith [hpM 2]
    · simp only [q, Matrix.cons_val_zero, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hs1 : sgn s1 * sgn s1 = 1 := by cases s1 <;> simp [sgn]
      have hs2 : sgn s2 * sgn s2 = 1 := by cases s2 <;> simp [sgn]
      have heq : sgn s1 * (p 0 - sgn s1 * step) + sgn s2 * c2 * (p 1 - sgn s2 * step) + α * (p 2 - step) =
          dotp - step * N := by
        dsimp [dotp, N]
        linear_combination -step * hs1 - c2 * step * hs2
      rw [heq]
      dsimp [step]
      field_simp [ne_of_gt hN]
    · rw [dist_pi_le_iff (mul_nonneg (le_of_lt hlam1) (rho3_nonneg hδ0 hδ1 hε0 v (.leaf s1 s2)))]
      intro i
      fin_cases i
      · simp [q, Real.dist_eq, abs_mul, abs_sgn, hstep_abs]
      · simp [q, Real.dist_eq, abs_mul, abs_sgn, hstep_abs]
      · simp [q, Real.dist_eq, hstep_abs]

private lemma zx_mem_G1_R3 {δ ε c2 α M lam1 lam2 Zx : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hc2 : 0 ≤ c2) (hα : 0 < α)
    (h1 : 0 < lam1) (h2 : 0 ≤ lam2) (hZx0 : 0 ≤ Zx)
    (hαZx : α * Zx = lam2 * (1 + α))
    (hM : Zx + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M)
    (hc2_bd : lam2 * (1 + α) ≤ lam1 * (1 - δ) * (1 + c2 + α))
    {v : Node3} (hv : v = .x ∨ v = .y) :
    (![0, 0, Zx] : Fin 3 → ℝ) ∈ balRef3 δ ε (F3 c2 α M) lam1 v := by
  refine mem_G1_of_bounds hδ0 hδ2 hε0 hε1 hc2 hα h1 (by simp)
    (fun i => by
      fin_cases i
      · simp; linarith [mul_nonneg (le_of_lt h1) (by linarith : 0 ≤ 2 * (1 - δ) + 2 * ε)]
      · simp; linarith [mul_nonneg (le_of_lt h1) (by linarith : 0 ≤ 2 * (1 - δ) + 2 * ε)]
      · simp; rw [abs_of_nonneg hZx0]; linarith)
    (fun s1 s2 => ?_)
  have hrho : 1 - δ ≤ rho3 δ ε v (.leaf s1 s2) := by
    rcases hv with rfl | rfl <;> cases s1 <;> cases s2 <;> simp [rho3, treeDepthDist] <;> linarith
  have hdot : |sgn s1 * 0 + sgn s2 * c2 * 0 + α * Zx| = lam2 * (1 + α) := by
    simp only [mul_zero, add_zero, zero_add, hαZx]
    exact abs_of_nonneg (mul_nonneg h2 (by linarith))
  simp only [Matrix.cons_val_zero, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, hdot]
  calc
    lam2 * (1 + α) ≤ lam1 * (1 - δ) * (1 + c2 + α) := hc2_bd
    _ ≤ lam1 * rho3 δ ε v (.leaf s1 s2) * (1 + c2 + α) := by gcongr

private lemma yw_mem_G1_R3 {δ ε c2 α M lam1 lam2 Zx : ℝ} (b : Bool)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hc2 : 0 ≤ c2) (hα : 0 < α)
    (h1 : 0 < lam1) (h2 : 0 ≤ lam2)
    (hαZx : α * Zx = lam2 * (1 + α))
    (hM1 : lam2 + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M)
    (hM2 : |Zx - lam2| + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M)
    (hc2_opp : 2 * lam2 ≤ lam1 * (2 * (1 - δ)) * (1 + c2 + α))
    {v : Node3} (hv : v = .u b ∨ ∃ t2, v = .leaf b t2) :
    (![-sgn b * lam2, 0, Zx - lam2] : Fin 3 → ℝ) ∈ balRef3 δ ε (F3 c2 α M) lam1 v := by
  have hδ1 : δ < 1 := by linarith
  refine mem_G1_of_bounds hδ0 hδ2 hε0 hε1 hc2 hα h1 (by simp)
    (fun i => by
      fin_cases i
      · simp [abs_neg, abs_mul, abs_sgn, abs_of_nonneg h2]; linarith
      · simp; linarith
      · simp; linarith)
    (fun s1 s2 => ?_)
  by_cases hs : s1 = b
  · have hdot0 : sgn s1 * (-sgn b * lam2) + sgn s2 * c2 * 0 + α * (Zx - lam2) = 0 := by
      subst hs
      have hs1 : sgn s1 * sgn s1 = 1 := by cases s1 <;> simp [sgn]
      linear_combination -lam2 * hs1 + hαZx
    simp only [Matrix.cons_val_zero, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, hdot0, abs_zero]
    have hnn : 0 ≤ rho3 δ ε v (.leaf s1 s2) := rho3_nonneg hδ0 hδ1 hε0 _ _
    positivity
  · have hrho_opp : 2 * (1 - δ) ≤ rho3 δ ε v (.leaf s1 s2) := by
      rcases hv with rfl | ⟨t2, rfl⟩
      · cases b <;> cases s1 <;> cases s2 <;> simp [rho3, hs] at * <;> linarith
      · cases b <;> cases t2 <;> cases s1 <;> cases s2 <;> simp [rho3, hs] at * <;> linarith
    have hdot_opp : |sgn s1 * (-sgn b * lam2) + sgn s2 * c2 * 0 + α * (Zx - lam2)| = 2 * lam2 := by
      have hs_opp : sgn s1 = -sgn b := by cases b <;> cases s1 <;> simp_all [sgn]
      have hsb : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
      have heq : sgn s1 * (-sgn b * lam2) + sgn s2 * c2 * 0 + α * (Zx - lam2) = 2 * lam2 := by
        rw [hs_opp]
        linear_combination lam2 * hsb + hαZx
      rw [heq, abs_of_nonneg (by linarith)]
    simp only [Matrix.cons_val_zero, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, hdot_opp]
    calc
      2 * lam2 ≤ lam1 * (2 * (1 - δ)) * (1 + c2 + α) := hc2_opp
      _ ≤ lam1 * rho3 δ ε v (.leaf s1 s2) * (1 + c2 + α) := by gcongr

private lemma balanced_refinement_depth2_fails_R3_aux
    {lam1 lam2 α δ c2 ε Zx M : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (hα0 : 0 < α)
    (hδ0 : 0 < δ) (hδ2 : δ < 1 / 2) (hδ1 : δ < 1)
    (hc2_pos : 0 < c2) (hc2_bd : lam2 * (1 + α) ≤ lam1 * (1 - δ) * (1 + c2 + α))
    (hc2_opp : 2 * lam2 ≤ lam1 * (2 * (1 - δ)) * (1 + c2 + α))
    (hε0 : 0 < ε) (hε1 : ε < 1) (heps_mul : lam1 * ε * (1 + c2 + α) ≤ δ * α * lam2 / 12)
    (hZx0 : 0 ≤ Zx) (hαZx : α * Zx = lam2 * (1 + α))
    (hM : 0 < M) (hMz : Zx + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M)
    (hMy1 : lam2 + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M)
    (hMy2 : |Zx - lam2| + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M) :
    (∀ v w : Node3, v ≠ w → 0 < rho3 δ ε v w) ∧
    (∀ v w : Node3, rho3 δ ε v w = rho3 δ ε w v) ∧
    (∀ u v w : Node3, rho3 δ ε u w ≤ rho3 δ ε u v + rho3 δ ε v w) ∧
    (∀ v : Node3, (0 : Fin 3 → ℝ) ∈ F3 c2 α M v) ∧
    ∃ p ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.x,
      ∀ q ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.y,
        (lam2 / α) * rho3 δ ε Node3.x Node3.y ≤ dist p q := by
  refine ⟨fun _ _ h => rho3_pos hδ0 hδ1 hε0 h, rho3_symm δ ε, rho3_triangle hδ0 hδ1 hε0,
    fun v => zero_mem_F3 (le_of_lt hM) v, ?_⟩
  let zx : Fin 3 → ℝ := ![0, 0, Zx]
  have hzx_G2 : zx ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.x := by
    intro w
    rcases w with _ | _ | b | ⟨t1, t2⟩
    · exact ⟨zx, zx_mem_G1_R3 hδ0 hδ2 hε0 hε1 (le_of_lt hc2_pos) hα0 h1 (le_of_lt h2)
        hZx0 hαZx hMz hc2_bd (Or.inl rfl), by simp [rho3]⟩
    · exact ⟨zx, zx_mem_G1_R3 hδ0 hδ2 hε0 hε1 (le_of_lt hc2_pos) hα0 h1 (le_of_lt h2)
        hZx0 hαZx hMz hc2_bd (Or.inr rfl), by simp [rho3, treeDepthDist]; positivity⟩
    · let yw : Fin 3 → ℝ := ![-sgn b * lam2, 0, Zx - lam2]
      refine ⟨yw, yw_mem_G1_R3 b hδ0 hδ2 hε0 hε1 (le_of_lt hc2_pos) hα0 h1 (le_of_lt h2)
        hαZx hMy1 hMy2 hc2_opp (Or.inl rfl), ?_⟩
      have hrho_x : rho3 δ ε .x (.u b) = 1 := by cases b <;> simp [rho3, treeDepthDist]
      rw [hrho_x, mul_one, dist_pi_le_iff (le_of_lt h2)]
      intro i
      fin_cases i
      · simp [zx, yw, Real.dist_eq, abs_neg, abs_mul, abs_sgn, abs_of_pos h2]
      · simp [zx, yw, Real.dist_eq, le_of_lt h2]
      · simp [zx, yw, Real.dist_eq, abs_of_pos h2]
    · let yw : Fin 3 → ℝ := ![-sgn t1 * lam2, 0, Zx - lam2]
      refine ⟨yw, yw_mem_G1_R3 t1 hδ0 hδ2 hε0 hε1 (le_of_lt hc2_pos) hα0 h1 (le_of_lt h2)
        hαZx hMy1 hMy2 hc2_opp (Or.inr ⟨t2, rfl⟩), ?_⟩
      have hrho_x : rho3 δ ε .x (.leaf t1 t2) = 1 + ε := by
        cases t1 <;> cases t2 <;> (simp [rho3, treeDepthDist]; ring)
      rw [hrho_x, dist_pi_le_iff (by positivity)]
      have hbd : lam2 ≤ lam2 * (1 + ε) := by nlinarith
      intro i
      fin_cases i
      · simp [zx, yw, Real.dist_eq, abs_neg, abs_mul, abs_sgn, abs_of_pos h2]; exact hbd
      · simp [zx, yw, Real.dist_eq]; positivity
      · simp [zx, yw, Real.dist_eq, abs_of_pos h2]; exact hbd
  refine ⟨zx, hzx_G2, fun q hq => ?_⟩
  have hqy := G2_y_z_le hδ0 hδ1 hε0 hc2_pos hα0 (le_of_lt h1) (le_of_lt h2) hq
  have hrho_xy : rho3 δ ε Node3.x Node3.y = δ := by simp [rho3, treeDepthDist]
  rw [hrho_xy]
  have h2_dist : (lam2 / α) * δ ≤ |zx 2 - q 2| := by
    have hzx2 : zx 2 = Zx := by simp [zx]
    have hgap : (lam2 / α) * δ ≤ Zx - (lam2 * (1 - δ) * (1 + α) + lam1 * ε * (1 + c2 + α)) / α := by
      rw [le_sub_iff_add_le]
      refine (mul_le_mul_right hα0).mp ?_
      have h1' : (lam2 / α * δ + (lam2 * (1 - δ) * (1 + α) + lam1 * ε * (1 + c2 + α)) / α) * α =
          lam2 * δ + lam2 * (1 - δ) * (1 + α) + lam1 * ε * (1 + c2 + α) := by
        field_simp [ne_of_gt hα0]
        ring
      have h2' : Zx * α = lam2 * (1 + α) := by rw [mul_comm, hαZx]
      rw [h1', h2']
      nlinarith [heps_mul]
    have hle_diff : (lam2 / α) * δ ≤ zx 2 - q 2 := by rw [hzx2]; linarith
    exact le_trans hle_diff (le_abs_self _)
  exact le_trans h2_dist (by rw [dist_eq_norm]; exact norm_le_pi_norm (zx - q) 2)

/-- **Theorem 4 (`d = 3`, Corollary 4.1)** (`DEFINABLE_SELECTOR_OBSTRUCTIONS_AND_SHARPNESS.md`):
Shvartsman's depth-2 balanced refinement `G₂` cannot produce a Hausdorff-Lipschitz core
in `ℝ^3`, even on 8 points with 2D compact convex polygon fibers containing `0`. -/
theorem balanced_refinement_depth2_fails_R3
    {lam1 lam2 α : ℝ} (h1 : 0 < lam1) (h2 : 0 < lam2) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (δ ε c2 M : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < c2 ∧ 0 < M ∧
      (∀ v w : Node3, v ≠ w → 0 < rho3 δ ε v w) ∧
      (∀ v w : Node3, rho3 δ ε v w = rho3 δ ε w v) ∧
      (∀ u v w : Node3, rho3 δ ε u w ≤ rho3 δ ε u v + rho3 δ ε v w) ∧
      (∀ v : Node3, (0 : Fin 3 → ℝ) ∈ F3 c2 α M v) ∧
      ∃ p ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.x,
        ∀ q ∈ balRef3 δ ε (balRef3 δ ε (F3 c2 α M) lam1) lam2 Node3.y,
          (lam2 / α) * rho3 δ ε Node3.x Node3.y ≤ dist p q := by
  let δ : ℝ := 1 / 10
  have hδ0 : 0 < δ := by norm_num
  have hδ2 : δ < 1 / 2 := by norm_num
  have hδ1 : δ < 1 := by norm_num
  let c2 : ℝ := 10 * lam2 / lam1 + 1
  have hc2_pos : 0 < c2 := by positivity
  let ε : ℝ := (δ * α * lam2) / (12 * max lam1 lam2 * (1 + c2 + α))
  have hmax_pos : 0 < max lam1 lam2 := lt_max_of_lt_left h1
  have hden_pos : 0 < 12 * max lam1 lam2 * (1 + c2 + α) := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one hden_pos]
    have hle : lam2 ≤ max lam1 lam2 := le_max_right _ _
    have hda : δ * α < 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ δ * α)]
  let Zx : ℝ := lam2 * (1 + α) / α
  let M : ℝ := Zx + lam2 + 2 * (lam1 + lam2) * (2 * (1 - δ) + 2 * ε) + 1
  have hZx0 : 0 ≤ Zx := by positivity
  have hB_pos : 0 ≤ (lam1 + lam2) * (2 * (1 - δ) + 2 * ε) := by positivity
  have hM : 0 < M := by dsimp [M]; linarith
  have hαZx : α * Zx = lam2 * (1 + α) := by dsimp [Zx]; field_simp [ne_of_gt hα0]
  have hc2_lam1 : lam1 * c2 = 10 * lam2 + lam1 := by
    dsimp [c2]; field_simp [ne_of_gt h1]
  have hc2_bd : lam2 * (1 + α) ≤ lam1 * (1 - δ) * (1 + c2 + α) := by
    have h9 : lam1 * (1 - δ) * (1 + c2 + α) =
        (9 / 5) * lam1 + 9 * lam2 + (9 / 10) * (lam1 * α) := by
      have hsub : 1 - δ = 9 / 10 := by norm_num [δ]
      rw [hsub]
      linear_combination (9 / 10) * hc2_lam1
    have h2l : lam2 * (1 + α) ≤ 2 * lam2 := by nlinarith
    have h1a : 0 < lam1 * α := mul_pos h1 hα0
    rw [h9]
    linarith [h1, h2, h2l, h1a]
  have hc2_opp : 2 * lam2 ≤ lam1 * (2 * (1 - δ)) * (1 + c2 + α) := by
    have h0 : 0 ≤ lam1 * (1 + c2 + α) := mul_nonneg (le_of_lt h1) (by linarith)
    nlinarith [hc2_bd]
  have hMz : Zx + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M := by
    have h_diff : M - (Zx + lam1 * (2 * (1 - δ) + 2 * ε)) =
        lam2 + (lam1 + 2 * lam2) * (2 * (1 - δ) + 2 * ε) + 1 := by
      dsimp [M]; ring
    have hnn1 : 0 ≤ 2 * (1 - δ) + 2 * ε := by linarith
    have hnn2 : 0 ≤ (lam1 + 2 * lam2) * (2 * (1 - δ) + 2 * ε) := by positivity
    linarith
  have hMy1 : lam2 + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M := by
    have h12 : 0 ≤ 2 * (1 - δ) + 2 * ε := by linarith
    dsimp [M]; nlinarith [hZx0]
  have hMy2 : |Zx - lam2| + lam1 * (2 * (1 - δ) + 2 * ε) ≤ M := by
    have habs : |Zx - lam2| ≤ Zx + lam2 := by
      simpa [abs_of_nonneg hZx0, abs_of_nonneg (le_of_lt h2)] using abs_sub Zx lam2
    have h12 : 0 ≤ 2 * (1 - δ) + 2 * ε := by linarith
    dsimp [M]; nlinarith [habs]
  have hlam1_le : lam1 ≤ max lam1 lam2 := le_max_left _ _
  have heps_mul : lam1 * ε * (1 + c2 + α) ≤ δ * α * lam2 / 12 := by
    dsimp [ε]
    calc
      lam1 * ((δ * α * lam2) / (12 * max lam1 lam2 * (1 + c2 + α))) * (1 + c2 + α)
          = (lam1 / max lam1 lam2) * (δ * α * lam2 / 12) := by
            field_simp [ne_of_gt hmax_pos, show 1 + c2 + α ≠ 0 by linarith]
            ring
      _ ≤ 1 * (δ * α * lam2 / 12) := by
            gcongr
            exact (div_le_one hmax_pos).mpr hlam1_le
      _ = δ * α * lam2 / 12 := one_mul _
  exact ⟨δ, ε, c2, M, hδ0, hδ1, hε0, hc2_pos, hM,
    balanced_refinement_depth2_fails_R3_aux h1 h2 hα0 hδ0 hδ2 hδ1 hc2_pos
      hc2_bd hc2_opp hε0 hε1 heps_mul hZx0 hαZx hM hMz hMy1 hMy2⟩

end R3BalancedRefinementDepth2

end DefinableSelector.Phase3Obstructions
