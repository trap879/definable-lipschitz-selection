import DefinableSelector.GaussianSteiner

/-!
# DefinableSelector.GaussDesign

Finite rational quadrature for the standard Gaussian on `ℝ^m`.

A `GaussDesign m R h ε` is a finite family of rational points `z_j` in the cube `[-R, R]^m` with
nonnegative rational weights `w_j`, such that for every integrable `g` that is `L`-Lipschitz on the
cube,
* `∑ w_j g(z_j) ≤ ∫ g dγ + L h` when `g ≥ 0`, and
* `|∑ w_j g(z_j) - ∫ g dγ| ≤ L h + ε M + ∫_{tail} |g| dγ` when `|g| ≤ M` on the cube,
where the tail is `{x | ∃ i, R ≤ |x_i|}`. Such designs exist for all `R ≥ 1`, `h, ε > 0`
(`exists_gaussDesign`): cell centres of a uniform grid, with cell masses rounded down to rationals.

These designs replace the Gaussian integral in the cone-moment frame, so that the frame is built
from finitely many support-function evaluations with rational data.
-/

open Set Finset MeasureTheory

namespace DefinableSelector
namespace GaussDesign

open EuclideanGeometry GaussianSteiner

variable {m : ℕ}

/-- The closed cube `[-R, R]^m`. -/
def cube (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-R) R

/-- Gaussian tail region `{x | ∃ i, R ≤ |x_i|}`. -/
def tailSet (m : ℕ) (R : ℝ) : Set (Fin m → ℝ) := {x | ∃ i, R ≤ |x i|}

/-- `g` is `L`-Lipschitz (Euclidean) on the closed cube. -/
def LipOnCube (R L : ℝ) (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ cube m R, ∀ y ∈ cube m R, |g x - g y| ≤ L * eucNorm (x - y)

/-- A rational Gaussian quadrature design. -/
structure _root_.DefinableSelector.GaussDesignData (m : ℕ) (R h ε : ℝ) where
  N : ℕ
  z : Fin N → Fin m → ℚ
  w : Fin N → ℚ
  hw : ∀ j, 0 ≤ w j
  hz : ∀ j, (fun i => (z j i : ℝ)) ∈ cube m R
  hmass : ∑ j, (w j : ℝ) ≤ 1
  hup : ∀ g : (Fin m → ℝ) → ℝ, Integrable g (stdGauss m) → (∀ x, 0 ≤ g x) →
    ∀ L, 0 ≤ L → LipOnCube R L g →
      ∑ j, (w j : ℝ) * g (fun i => (z j i : ℝ)) ≤ ∫ x, g x ∂stdGauss m + L * h
  htwo : ∀ g : (Fin m → ℝ) → ℝ, Integrable g (stdGauss m) →
    ∀ L M, 0 ≤ L → 0 ≤ M → LipOnCube R L g → (∀ x ∈ cube m R, |g x| ≤ M) →
      |∑ j, (w j : ℝ) * g (fun i => (z j i : ℝ)) - ∫ x, g x ∂stdGauss m| ≤
        L * h + ε * M + ∫ x in tailSet m R, |g x| ∂stdGauss m

section Construction

variable (m)

/-- Half-open cube `[-R, R)^m`. -/
def icoCube (R : ℝ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Ico (-R) R

variable {m}

/-- Grid cell `c` with side `s`. -/
def cell (R s : ℝ) {M : ℕ} (c : Fin m → Fin M) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Ico (-R + (c i : ℝ) * s) (-R + ((c i : ℝ) + 1) * s)

lemma measurableSet_cell (R s : ℝ) {M : ℕ} (c : Fin m → Fin M) : MeasurableSet (cell R s c) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cell_disjoint {R s : ℝ} (hs : 0 < s) {M : ℕ} {c c' : Fin m → Fin M} (hcc : c ≠ c') :
    Disjoint (cell R s c) (cell R s c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hcc
  funext i
  have h1 := hx i (Set.mem_univ _)
  have h2 := hx' i (Set.mem_univ _)
  simp only [Set.mem_Ico] at h1 h2
  have a1 : ((c i : ℕ) : ℝ) * s < (((c' i : ℕ) : ℝ) + 1) * s := by linarith
  have a2 : ((c' i : ℕ) : ℝ) * s < (((c i : ℕ) : ℝ) + 1) * s := by linarith
  have b1 : ((c i : ℕ) : ℝ) < ((c' i : ℕ) : ℝ) + 1 := lt_of_mul_lt_mul_right a1 hs.le
  have b2 : ((c' i : ℕ) : ℝ) < ((c i : ℕ) : ℝ) + 1 := lt_of_mul_lt_mul_right a2 hs.le
  have e1 : (c i : ℕ) < (c' i : ℕ) + 1 := by exact_mod_cast b1
  have e2 : (c' i : ℕ) < (c i : ℕ) + 1 := by exact_mod_cast b2
  exact Fin.ext (by omega)

lemma icoCube_eq_iUnion {R : ℝ} (hR : 0 < R) {M : ℕ} (hM : 0 < M) :
    icoCube m R = ⋃ c ∈ (Finset.univ : Finset (Fin m → Fin M)), cell R (2 * R / M) c := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set s := 2 * R / M with hs
  have hs0 : 0 < s := by positivity
  have hsM : s * M = 2 * R := by rw [hs]; field_simp
  ext x
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  constructor
  · intro hx
    have hxi : ∀ i, -R ≤ x i ∧ x i < R := fun i => by
      have := hx i (Set.mem_univ _); simpa [Set.mem_Ico] using this
    have hidx : ∀ i, ⌊(x i + R) / s⌋₊ < M := fun i => by
      have h1 : (x i + R) / s < M := by
        rw [div_lt_iff₀ hs0]; linarith [(hxi i).2]
      exact (Nat.floor_lt (div_nonneg (by linarith [(hxi i).1]) hs0.le)).mpr h1
    refine ⟨fun i => ⟨⌊(x i + R) / s⌋₊, hidx i⟩, fun i _ => ?_⟩
    simp only [Set.mem_Ico]
    have h0 : 0 ≤ (x i + R) / s := div_nonneg (by linarith [(hxi i).1]) hs0.le
    have f1 := Nat.floor_le h0
    have f2 := Nat.lt_floor_add_one ((x i + R) / s)
    have g1 : (⌊(x i + R) / s⌋₊ : ℝ) * s ≤ x i + R := by
      have := mul_le_mul_of_nonneg_right f1 hs0.le
      rwa [div_mul_cancel₀ _ hs0.ne'] at this
    have g2 : x i + R < ((⌊(x i + R) / s⌋₊ : ℝ) + 1) * s := by
      have := mul_lt_mul_of_pos_right f2 hs0
      rwa [div_mul_cancel₀ _ hs0.ne'] at this
    constructor <;> linarith
  · rintro ⟨c, hc⟩ i _
    have h := hc i (Set.mem_univ _)
    simp only [Set.mem_Ico] at h ⊢
    have hci : ((c i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (c i).isLt
    have hc0 : (0 : ℝ) ≤ ((c i : ℕ) : ℝ) := Nat.cast_nonneg _
    constructor
    · nlinarith
    · have : (((c i : ℕ) : ℝ) + 1) * s ≤ M * s := mul_le_mul_of_nonneg_right hci hs0.le
      linarith

lemma measurableSet_icoCube (R : ℝ) : MeasurableSet (icoCube m R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cell_subset_cube {R : ℝ} {M : ℕ} (hM : 0 < M) (c : Fin m → Fin M) :
    cell R (2 * R / M) c ⊆ cube m R := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  intro x hx i _
  have h := hx i (Set.mem_univ _)
  simp only [Set.mem_Ico] at h
  have hci : ((c i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (c i).isLt
  have hc0 : (0 : ℝ) ≤ ((c i : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hR : 0 ≤ R
  · have hs0 : 0 ≤ 2 * R / M := by positivity
    have hsM : 2 * R / M * M = 2 * R := by field_simp
    constructor
    · nlinarith
    · have : (((c i : ℕ) : ℝ) + 1) * (2 * R / M) ≤ M * (2 * R / M) :=
        mul_le_mul_of_nonneg_right hci hs0
      nlinarith
  · exfalso
    push_neg at hR
    have hsn : 2 * R / M < 0 := div_neg_of_neg_of_pos (by linarith) hMr
    nlinarith

/-- Cell centre. -/
def centre (R M : ℕ) (c : Fin m → Fin M) : Fin m → ℚ :=
  fun i => -(R : ℚ) + (((c i : ℕ) : ℚ) + 1 / 2) * (2 * R / M)

lemma centre_cast (R M : ℕ) (c : Fin m → Fin M) :
    (fun i => ((centre R M c i : ℚ) : ℝ)) =
      fun i => -(R : ℝ) + (((c i : ℕ) : ℝ) + 1 / 2) * (2 * R / M) := by
  funext i; simp [centre]

lemma centre_mem_cube (R M : ℕ) (hM : 0 < M) (c : Fin m → Fin M) :
    (fun i => ((centre R M c i : ℚ) : ℝ)) ∈ cube m R := by
  rw [centre_cast]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hs0 : 0 ≤ 2 * (R : ℝ) / M := by positivity
  have hsM : 2 * (R : ℝ) / M * M = 2 * R := by field_simp
  intro i _
  have hci : ((c i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (c i).isLt
  have hc0 : (0 : ℝ) ≤ ((c i : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [Set.mem_Icc]
  constructor
  · nlinarith
  · have : (((c i : ℕ) : ℝ) + 1 / 2) * (2 * R / M) ≤ M * (2 * R / M) :=
      mul_le_mul_of_nonneg_right (by linarith) hs0
    nlinarith

lemma dist_centre_le (R M : ℕ) (hM : 0 < M) (c : Fin m → Fin M) {x : Fin m → ℝ}
    (hx : x ∈ cell (R : ℝ) (2 * R / M) c) :
    eucNorm (x - fun i => ((centre R M c i : ℚ) : ℝ)) ≤ Real.sqrt m * (R / M) := by
  rw [centre_cast]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  apply eucNorm_le_sqrt_card_mul (by positivity)
  intro i
  have h := hx i (Set.mem_univ _)
  simp only [Set.mem_Ico] at h
  have e : (R : ℝ) / M = 2 * R / M / 2 := by ring
  simp only [Pi.sub_apply]
  rw [abs_le]; constructor <;> nlinarith

end Construction

section Existence

/-- **Existence of rational Gaussian designs.** -/
theorem exists_gaussDesign (m R : ℕ) (hR : 1 ≤ R) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    Nonempty (GaussDesignData m R h ε) := by
  classical
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  -- grid
  set M : ℕ := ⌈(R : ℝ) * Real.sqrt m / h⌉₊ + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hgrid : Real.sqrt m * ((R : ℝ) / M) ≤ h := by
    have h1 : (R : ℝ) * Real.sqrt m / h ≤ M := by
      rw [hMdef]; push_cast; linarith [Nat.le_ceil ((R : ℝ) * Real.sqrt m / h)]
    rw [div_le_iff₀ hh] at h1
    rw [mul_div_assoc', div_le_iff₀ hMr]; linarith
  set s : ℝ := 2 * R / M with hs
  have hs0 : 0 < s := by positivity
  let ι := Fin m → Fin M
  set γc : ι → ℝ := fun c => (stdGauss m (cell (R : ℝ) s c)).toReal with hγc
  have hγ0 : ∀ c, 0 ≤ γc c := fun c => ENNReal.toReal_nonneg
  set card : ℕ := Fintype.card ι
  set Q : ℕ := ⌈(card : ℝ) / ε⌉₊ + 1 with hQdef
  have hQ : (0 : ℝ) < Q := by rw [hQdef]; positivity
  have hQε : (card : ℝ) / Q ≤ ε := by
    have h1 : (card : ℝ) / ε ≤ Q := by
      rw [hQdef]; push_cast; linarith [Nat.le_ceil ((card : ℝ) / ε)]
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ hQ]; linarith
  set wq : ι → ℚ := fun c => (⌊γc c * Q⌋ : ℚ) / Q with hwq
  have hwq_cast : ∀ c, ((wq c : ℚ) : ℝ) = (⌊γc c * Q⌋ : ℝ) / Q := fun c => by
    simp [hwq]
  have hwq0 : ∀ c, (0 : ℝ) ≤ wq c := fun c => by
    rw [hwq_cast]
    exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (hγ0 c) hQ.le)) hQ.le
  have hwqle : ∀ c, ((wq c : ℚ) : ℝ) ≤ γc c := fun c => by
    rw [hwq_cast, div_le_iff₀ hQ]; exact Int.floor_le _
  have hwqge : ∀ c, γc c - 1 / Q ≤ ((wq c : ℚ) : ℝ) := fun c => by
    rw [hwq_cast]
    have := Int.lt_floor_add_one (γc c * Q)
    rw [sub_le_iff_le_add, div_add_div_same, le_div_iff₀ hQ]; linarith
  -- partition facts
  have hcube := icoCube_eq_iUnion (m := m) hR0 hM
  have hpair : Set.Pairwise ((Finset.univ : Finset ι) : Set ι) (Function.onFun Disjoint fun c => cell (R : ℝ) s c) :=
    fun c _ c' _ hcc => cell_disjoint hs0 hcc
  have hmeas : ∀ c ∈ (Finset.univ : Finset ι), MeasurableSet (cell (R : ℝ) s c) :=
    fun c _ => measurableSet_cell _ _ c
  have hsum1 : ∑ c : ι, γc c ≤ 1 := by
    have e := integral_finset_biUnion (μ := stdGauss m) (f := fun _ => (1 : ℝ))
      (Finset.univ : Finset ι) hmeas hpair (fun c _ => integrableOn_const.mpr (Or.inr
        (measure_lt_top _ _)))
    rw [← hcube] at e
    simp only [setIntegral_const, smul_eq_mul, mul_one] at e
    rw [hγc]; simp only; rw [← e]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  -- core estimate on the half-open cube
  have hcore : ∀ g : (Fin m → ℝ) → ℝ, Integrable g (stdGauss m) → ∀ L, 0 ≤ L →
      LipOnCube R L g →
      |∑ c : ι, γc c * g (fun i => ((centre R M c i : ℚ) : ℝ)) -
        ∫ x in icoCube m R, g x ∂stdGauss m| ≤ L * h := by
    intro g hg L hL hlip
    rw [hcube, integral_finset_biUnion (Finset.univ : Finset ι) hmeas hpair
      (fun c _ => hg.integrableOn), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell : ∀ c : ι, |γc c * g (fun i => ((centre R M c i : ℚ) : ℝ)) -
        ∫ x in cell (R : ℝ) s c, g x ∂stdGauss m| ≤ γc c * (L * h) := by
      intro c
      set zc : Fin m → ℝ := fun i => ((centre R M c i : ℚ) : ℝ)
      have hconst : ∫ _ in cell (R : ℝ) s c, g zc ∂stdGauss m = γc c * g zc := by
        rw [setIntegral_const, smul_eq_mul]
      have hint : IntegrableOn (fun _ => g zc) (cell (R : ℝ) s c) (stdGauss m) :=
        integrableOn_const.mpr (Or.inr (measure_lt_top _ _))
      rw [← hconst, ← integral_sub hint hg.integrableOn]
      have hb : ∀ᵐ x ∂(stdGauss m).restrict (cell (R : ℝ) s c), ‖g zc - g x‖ ≤ L * h := by
        refine ae_restrict_of_forall_mem (measurableSet_cell _ _ c) fun x hx => ?_
        rw [Real.norm_eq_abs, abs_sub_comm]
        have hxc := cell_subset_cube hM c hx
        have hzc := centre_mem_cube R M hM c
        calc |g x - g zc| ≤ L * eucNorm (x - zc) := hlip x hxc zc hzc
          _ ≤ L * h := mul_le_mul_of_nonneg_left ((dist_centre_le R M hM c hx).trans hgrid) hL
      have := norm_integral_le_of_norm_le_const hb
      rw [Measure.restrict_apply_univ, Real.norm_eq_abs] at this
      calc _ ≤ L * h * (stdGauss m (cell (R : ℝ) s c)).toReal := this
        _ = γc c * (L * h) := by rw [hγc]; ring
    calc ∑ c : ι, |γc c * g _ - ∫ x in cell (R : ℝ) s c, g x ∂stdGauss m|
        ≤ ∑ c : ι, γc c * (L * h) := Finset.sum_le_sum fun c _ => hcell c
      _ = (∑ c : ι, γc c) * (L * h) := by rw [Finset.sum_mul]
      _ ≤ 1 * (L * h) := mul_le_mul_of_nonneg_right hsum1 (mul_nonneg hL hh.le)
      _ = L * h := one_mul _
  -- the design on `Fin card`
  let e := Fintype.equivFin ι
  refine ⟨{
    N := card
    z := fun j => centre R M (e.symm j)
    w := fun j => wq (e.symm j)
    hw := fun j => by exact_mod_cast hwq0 (e.symm j)
    hz := fun j => centre_mem_cube R M hM (e.symm j)
    hmass := ?_
    hup := ?_
    htwo := ?_ }⟩
  · have : ∑ j : Fin card, ((wq (e.symm j) : ℚ) : ℝ) = ∑ c : ι, ((wq c : ℚ) : ℝ) :=
      e.symm.sum_comp (fun c => ((wq c : ℚ) : ℝ))
    rw [this]
    exact (Finset.sum_le_sum fun c _ => hwqle c).trans hsum1
  · intro g hg hg0 L hL hlip
    have hre : ∑ j : Fin card, ((wq (e.symm j) : ℚ) : ℝ) *
        g (fun i => ((centre R M (e.symm j) i : ℚ) : ℝ)) =
        ∑ c : ι, ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)) :=
      e.symm.sum_comp (fun c => ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)))
    rw [hre]
    have h1 : ∑ c : ι, ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)) ≤
        ∑ c : ι, γc c * g (fun i => ((centre R M c i : ℚ) : ℝ)) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hwqle c) (hg0 _)
    have h2 := (abs_le.mp (hcore g hg L hL hlip)).2
    have h3 : ∫ x in icoCube m R, g x ∂stdGauss m ≤ ∫ x, g x ∂stdGauss m := by
      rw [← integral_add_compl (measurableSet_icoCube (m := m) (R : ℝ)) hg]
      have : 0 ≤ ∫ x in (icoCube m R)ᶜ, g x ∂stdGauss m := setIntegral_nonneg
        (measurableSet_icoCube (R : ℝ)).compl fun x _ => hg0 x
      linarith
    linarith
  · intro g hg L Mb hL hMb hlip hbd
    have hre : ∑ j : Fin card, ((wq (e.symm j) : ℚ) : ℝ) *
        g (fun i => ((centre R M (e.symm j) i : ℚ) : ℝ)) =
        ∑ c : ι, ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)) :=
      e.symm.sum_comp (fun c => ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)))
    rw [hre]
    have hround : |∑ c : ι, ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)) -
        ∑ c : ι, γc c * g (fun i => ((centre R M c i : ℚ) : ℝ))| ≤ ε * Mb := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ c : ι, |((wq c : ℚ) : ℝ) * g _ - γc c * g _|
          ≤ ∑ _c : ι, 1 / (Q : ℝ) * Mb := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [← sub_mul, abs_mul]
            have hz := centre_mem_cube R M hM c
            refine mul_le_mul ?_ (hbd _ hz) (abs_nonneg _) (by positivity)
            rw [abs_le]; constructor <;> linarith [hwqle c, hwqge c]
        _ = (card : ℝ) / Q * Mb := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ε * Mb := mul_le_mul_of_nonneg_right hQε hMb
    have htail : |∫ x in (icoCube m R)ᶜ, g x ∂stdGauss m| ≤
        ∫ x in tailSet m R, |g x| ∂stdGauss m := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine setIntegral_mono_set hg.abs.integrableOn
        (Filter.Eventually.of_forall fun x => abs_nonneg _) (Filter.Eventually.of_forall ?_)
      intro x hx
      have hx' : ¬ ∀ i, x i ∈ Set.Ico (-(R : ℝ)) R := fun hall => hx (fun i _ => hall i)
      push_neg at hx'
      obtain ⟨i, hi⟩ := hx'
      show x ∈ tailSet m R
      refine ⟨i, ?_⟩
      rcases lt_or_le (x i) (-(R : ℝ)) with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · have h2 : (R : ℝ) ≤ x i := by
          by_contra h3; push_neg at h3; exact hi ⟨h1, h3⟩
        rw [abs_of_nonneg (by linarith)]; exact h2
    have hsplit := integral_add_compl (measurableSet_icoCube (m := m) (R : ℝ)) hg
    have hc := hcore g hg L hL hlip
    rw [← hsplit]
    calc _ = |(∑ c : ι, ((wq c : ℚ) : ℝ) * g (fun i => ((centre R M c i : ℚ) : ℝ)) -
          ∑ c : ι, γc c * g (fun i => ((centre R M c i : ℚ) : ℝ))) +
          (∑ c : ι, γc c * g (fun i => ((centre R M c i : ℚ) : ℝ)) -
            ∫ x in icoCube m R, g x ∂stdGauss m) -
          ∫ x in (icoCube m R)ᶜ, g x ∂stdGauss m| := by congr 1; ring
      _ ≤ _ := by
        refine (abs_sub _ _).trans ?_
        refine add_le_add ((abs_add _ _).trans (add_le_add hround hc)) htail |>.trans ?_
        linarith

end Existence

end GaussDesign
end DefinableSelector
