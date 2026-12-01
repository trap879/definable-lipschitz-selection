import DefinableSelector.FlagSW

/-!
# The sandwich conditions can be met, with top-down gap thresholds

`exists_chain_sw`: for block sizes `k, k₂, …, k_g ≥ 1` and a thin block `p ≥ 1` there is a gap
function `Γ` such that, for any fatness bounds `L_0, L_1, … ≥ 1`, some chain satisfies the
numerical conditions `NumSW` for every body whose block scales (inner `ι_ℓ`, outer `o_ℓ`, thin
`t`) satisfy
* fatness `o_ℓ ≤ L_ℓ ι_ℓ` for every level `ℓ`,
* gaps `o_{ℓ+1} ≤ Γ(L)_ℓ ι_ℓ` between consecutive levels and `t ≤ Γ(L)_g ι_g` at the last one.

**`Γ(L)_ℓ` depends only on `L_0, …, L_ℓ`** (`hpre`). This is what the adaptive tree needs: the
threshold at a cut can be fixed from the blocks before it. The old chain conditions
(`Chain.Num`, ambient frames) made the gap at a level depend on later fatness through the tilt.

The construction goes top-down: level `0`'s design depends only on `L_0`; the rest of the chain
is built for the transformed bounds `L'_j = 4C L_{j+1}/μ`, where `μ` and `C = 5/2 + 2s` come from
level `0`.
-/

open Set Finset Matrix Filter Topology

namespace DefinableSelector

namespace FlagChain.Chain

/-- The sizes of the later bases of a chain, top level first. -/
def blocks : {k q p : ℕ} → Chain k q p → List ℕ
  | _, _, _, last _ => []
  | _, _, _, @cons _ k' _ _ _ t => k' :: t.blocks

end FlagChain.Chain

namespace FlagSWExist

open EuclideanGeometry GaussianSteiner FlagChain FlagChain.Chain FlagNonvacuity
  FlagChainNonvacuity GapSelectorParams GapSelectorTheorem

/-- The level facts used by the existence proof. -/
structure LevelOK {k n : ℕ} (V : LevelData k n) (L : ℝ) : Prop where
  κpos : 0 < V.κ
  κh : V.κ ≤ 1 / 2
  κg : V.κ ≤ 1 / (2 * ((k : ℝ) + 1))
  c : V.c = 1 / 4
  cT : V.cT = 1
  Θ : V.Θ = 4 * (L + 1)
  Λ : V.Λ = 2 * ((k : ℝ) + 1) * (L + 1)
  s0 : 0 ≤ V.s
  s1 : V.s ≤ 1
  sn : (n : ℝ) * V.s ^ 2 ≤ 1 / 4
  β : 0 < V.β

/-- **One level for a given base fatness.** -/
theorem level_exists (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) :
    ∃ V : LevelData k n, LevelOK V L := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set Θ : ℝ := 4 * (L + 1) with hΘ
  set Λ : ℝ := 2 * ((k : ℝ) + 1) * (L + 1) with hΛ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; nlinarith
  set β : ℝ := fDepth (k + n) Λ / (4 * ((k : ℝ) + 1)) with hβ
  have hβ0 : 0 < β := by
    have := fDepth_pos (show 1 ≤ k + n by omega) hΛ1
    positivity
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), (n : ℝ) * sF k n κ ^ 2 ≤ 1 / 4 :=
    ev_small (f := fun κ => (n : ℝ) * sF k n κ ^ 2)
      (continuousAt_const.mul ((sF_continuousAt (k := k) (n := n)).pow 2))
      (by simp [sF_zero])
  obtain ⟨R₀, h₀, ε₀, κ, hκ, hκh, hκg, hsn, hs1, ⟨D⟩, ⟨Q⟩, Lv⟩ :=
    flagLevel_exists k n hk hΘ1 hβ0 hΛ1 le_rfl _ hev.frequently
  exact ⟨⟨R₀, h₀, ε₀, _, 1 / 4, κ, κ, Θ, β, sF k n κ, 1, Λ, D, Q, Lv, hk, hn⟩,
    ⟨hκ, hκh, hκg, rfl, rfl, rfl, rfl, s_nonneg Lv.gap, hs1, hsn, hβ0⟩⟩

/-- The base fatness constant used at a level with base fatness `L₀`. -/
noncomputable def Lof (k : ℕ) (L₀ : ℝ) : ℝ := 2 * k * max L₀ 1

lemma Lof_nonneg (k : ℕ) (L₀ : ℝ) : 0 ≤ Lof k L₀ := by
  unfold Lof; have := le_max_right L₀ 1; positivity

/-- **The level inequalities** at a level with base spread `≤ L₀ r` and plane sum `≤ n γ r`. -/
lemma level_ineq {k n : ℕ} {V : LevelData k n} {L₀ r Re ps : ℝ} (hV : LevelOK V (Lof k L₀))
    (hr : 0 < r) (hRe : Re ≤ L₀ * r) (hRe0 : 0 ≤ Re) (hps0 : 0 ≤ ps)
    (hps : ps ≤ n * (V.κ / (4 * ((n : ℝ) + 1))) * r) :
    2 * ps ≤ V.κ * r ∧ 2 * (k * Re + ps) ≤ V.Θ * V.c * r ∧
      2 * (k * Re + ps) ≤ V.Λ * (2 / (((k : ℝ) + 1) * (1 + V.cT)) - V.κ) * r ∧
      2 * (k * Re + ps) ≤ (Lof k L₀ + 1) * r := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfrac : (n : ℝ) * (V.κ / (4 * ((n : ℝ) + 1))) ≤ V.κ / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hV.κpos]
  have hps' : ps ≤ V.κ / 4 * r := hps.trans (mul_le_mul_of_nonneg_right hfrac hr.le)
  have h1 : 2 * ps ≤ V.κ * r := by nlinarith [hV.κpos]
  have hmax : L₀ ≤ max L₀ 1 := le_max_left _ _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB : 2 * (k * Re + ps) ≤ (Lof k L₀ + 1) * r := by
    unfold Lof
    have h2 : (k : ℝ) * Re ≤ k * (max L₀ 1 * r) :=
      mul_le_mul_of_nonneg_left (hRe.trans (mul_le_mul_of_nonneg_right hmax hr.le)) hk0
    have h3 : V.κ / 4 * r ≤ 1 / 8 * r := mul_le_mul_of_nonneg_right (by linarith [hV.κh]) hr.le
    nlinarith
  obtain ⟨hBΘ, hBΛ⟩ := outer_ok k (Lof_nonneg k L₀) hr hV.κg hB
  refine ⟨h1, ?_, ?_, hB⟩
  · rw [hV.Θ, hV.c]; exact hBΘ
  · rw [hV.Λ, hV.cT]; exact hBΛ

/-- The conclusion of `exists_chain_sw`. -/
def GoalSW (ks : List ℕ) (k p : ℕ) : Prop :=
  ∃ Γ : (ℕ → ℝ) → ℕ → ℝ,
    (∀ Ls Ls' : ℕ → ℝ, ∀ i, (∀ j ≤ i, Ls j = Ls' j) → Γ Ls i = Γ Ls' i) ∧
    ∀ Ls : ℕ → ℝ, (∀ i, 1 ≤ Ls i) → (∀ i, 0 < Γ Ls i) ∧ (∀ i, Γ Ls i ≤ 1) ∧
      ∃ c : Chain k (ks.foldr (· + ·) 0) p, c.blocks = ks ∧ ∀ (ι o : ℕ → ℝ) (t : ℝ), (∀ i, 0 < ι i) →
        (∀ i, ι i ≤ o i) → (∀ i, ι (i + 1) ≤ ι i) → (∀ i, o (i + 1) ≤ o i) → 0 ≤ t →
        (∀ i, t ≤ o i) → (∀ i ≤ ks.length, o i ≤ Ls i * ι i) →
        (∀ i < ks.length, o (i + 1) ≤ Γ Ls i * ι i) → t ≤ Γ Ls ks.length * ι ks.length →
        c.NumSW (ι 0) (fun i => ι (i + 1)) (fun i => o (i + 1)) (o 0) t

theorem goal_nil (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) : GoalSW [] k p := by
  have hn : 1 ≤ 0 + p := by omega
  have HV : ∀ L₀ : ℝ, ∃ V : LevelData k (0 + p), LevelOK V (Lof k L₀) :=
    fun L₀ => level_exists k (0 + p) hk hn _ (Lof_nonneg k L₀)
  choose Vf hVf using HV
  refine ⟨fun Ls _ => (Vf (Ls 0)).κ / (4 * (((0 + p : ℕ) : ℝ) + 1)), ?_, ?_⟩
  · intro Ls Ls' i h
    simp only [h 0 (Nat.zero_le i)]
  intro Ls _
  set V := Vf (Ls 0) with hVdef
  have hV := hVf (Ls 0)
  have hn1 : (0 : ℝ) < ((0 + p : ℕ) : ℝ) + 1 := by positivity
  refine ⟨fun _ => div_pos hV.κpos (by positivity), fun _ => ?_, Chain.last V, rfl, ?_⟩
  · rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((0 + p : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (0 + p) : (0 : ℝ) ≤ _)]
    linarith [hV.κh]
  intro ι o t hι hιo _ _ ht _ hfat _ hlast
  have hr := hι 0
  have hRe := hfat 0 (Nat.zero_le _)
  have hps : (Chain.last V).psum (fun i => o (i + 1)) t = p * t := by
    unfold psum; simp
  have hlast' : t ≤ V.κ / (4 * (((0 + p : ℕ) : ℝ) + 1)) * ι 0 := hlast
  have hps' : (Chain.last V).psum (fun i => o (i + 1)) t ≤
      ((0 + p : ℕ) : ℝ) * (V.κ / (4 * (((0 + p : ℕ) : ℝ) + 1))) * ι 0 := by
    rw [hps]
    have e : ((0 + p : ℕ) : ℝ) = p := by simp
    calc (p : ℝ) * t ≤ p * (V.κ / (4 * (((0 + p : ℕ) : ℝ) + 1)) * ι 0) :=
          mul_le_mul_of_nonneg_left hlast' (Nat.cast_nonneg p)
      _ = ((0 + p : ℕ) : ℝ) * (V.κ / (4 * (((0 + p : ℕ) : ℝ) + 1))) * ι 0 := by rw [e]; ring
  obtain ⟨h1, h2, h3, -⟩ := level_ineq (ps := (Chain.last V).psum (fun i => o (i + 1)) t) hV hr
    hRe ((hι 0).le.trans (hιo 0)) (by rw [hps]; positivity) hps'
  exact ⟨hr, (hι 0).le.trans (hιo 0), ht, h1, h2, h3⟩

lemma sum_cw_le {k q p : ℕ} (c : Chain k q p) (ρ : ℕ → ℝ) (hρ : ∀ i, ρ (i + 1) ≤ ρ i) :
    ∑ j, c.cw ρ j ≤ q * ρ 0 := by
  calc ∑ j, c.cw ρ j ≤ ∑ _j : Fin q, ρ 0 := Finset.sum_le_sum fun j _ => c.cw_le_zero ρ hρ j
    _ = q * ρ 0 := by simp

set_option maxHeartbeats 4000000 in
theorem goal_cons (k' : ℕ) (ks : List ℕ) (k p : ℕ) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (ih : GoalSW ks k' (p + k)) : GoalSW (k' :: ks) k p := by
  obtain ⟨Γ', hpre', hΓ'⟩ := ih
  set n := (k' + ks.foldr (· + ·) 0) + p with hn_def
  have hn : 1 ≤ n := by omega
  have HV : ∀ L₀ : ℝ, ∃ V : LevelData k n, LevelOK V (Lof k L₀) :=
    fun L₀ => level_exists k n hk hn _ (Lof_nonneg k L₀)
  choose Vf hVf using HV
  -- the level-0 constants as functions of `L₀`
  set Cf : ℝ → ℝ := fun L₀ => 5 / 2 + 2 * (Vf L₀).s with hCf
  set μf : ℝ → ℝ := fun L₀ => (Vf L₀).β / (2 * (Lof k L₀ + 1) + (Vf L₀).β) with hμf
  set γ0 : ℝ → ℝ := fun L₀ => (Vf L₀).κ / (4 * ((n : ℝ) + 1)) with hγ0
  set Lsh : (ℕ → ℝ) → ℕ → ℝ := fun Ls j => 4 * Cf (Ls 0) / μf (Ls 0) * Ls (j + 1) with hLsh
  refine ⟨fun Ls i => if i = 0 then γ0 (Ls 0) else
    Γ' (Lsh Ls) (i - 1) * (μf (Ls 0) / (4 * Cf (Ls 0))), ?_, ?_⟩
  · intro Ls Ls' i h
    have h0 := h 0 (Nat.zero_le i)
    by_cases hi : i = 0
    · simp only [hi, if_true, h0]
    · simp only [hi, if_false, h0]
      congr 1
      refine hpre' _ _ (i - 1) fun j hj => ?_
      simp only [hLsh, h0, h (j + 1) (by omega)]
  intro Ls hLs
  set V := Vf (Ls 0) with hVdef
  have hV := hVf (Ls 0)
  set C := Cf (Ls 0) with hC
  set μl := μf (Ls 0) with hμl
  have hC1 : 5 / 2 ≤ C := by rw [hC, hCf]; linarith [hV.s0]
  have hL0 : 0 ≤ Lof k (Ls 0) := Lof_nonneg k (Ls 0)
  have hμl0 : 0 < μl := by
    show 0 < V.β / (2 * (Lof k (Ls 0) + 1) + V.β)
    exact div_pos hV.β (by linarith [hV.β])
  have hμl1 : μl ≤ 1 := by
    show V.β / (2 * (Lof k (Ls 0) + 1) + V.β) ≤ 1
    rw [div_le_one (by linarith [hV.β])]; linarith
  have hCpos : 0 < C := by have := hC1; clear_value C; linarith
  have hC4 : 0 < 4 * C := by have := hC1; clear_value C; linarith
  have hCle : μl ≤ 4 * C := by have := hC1; have := hμl1; clear_value C μl; linarith
  have hfac : 1 ≤ 4 * C / μl := by
    rw [le_div_iff₀ hμl0, one_mul]; exact hCle
  have hLs' : ∀ j, 1 ≤ Lsh Ls j := by
    intro j
    show 1 ≤ 4 * C / μl * Ls (j + 1)
    have := hLs (j + 1); nlinarith
  obtain ⟨hΓ'0, hΓ'1, t, htb, ht⟩ := hΓ' (Lsh Ls) hLs'
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hγpos : 0 < γ0 (Ls 0) := div_pos hV.κpos (by positivity)
  have hγle : γ0 (Ls 0) ≤ 1 := by
    show V.κ / (4 * ((n : ℝ) + 1)) ≤ 1
    rw [div_le_one (by positivity)]; linarith [hV.κh, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨fun i => ?_, fun i => ?_, Chain.cons V t, by rw [Chain.blocks, htb], ?_⟩
  · by_cases hi : i = 0
    · simp only [hi, if_true]; exact hγpos
    · simp only [hi, if_false]
      exact mul_pos (hΓ'0 _) (div_pos hμl0 hC4)
  · by_cases hi : i = 0
    · simp only [hi, if_true]; exact hγle
    · simp only [hi, if_false]
      have h1 := hΓ'1 (i - 1)
      have h2 : μl / (4 * C) ≤ 1 := by rw [div_le_one hC4]; exact hCle
      have h3 := hΓ'0 (i - 1)
      nlinarith
  intro ι o tt hι hιo hιa hoa htt htto hfat hgap hlast
  have hr := hι 0
  have hRe0 : 0 ≤ o 0 := (hι 0).le.trans (hιo 0)
  have hRe := hfat 0 (Nat.zero_le _)
  have hg0 : o 1 ≤ γ0 (Ls 0) * ι 0 := by
    have := hgap 0 (by simp)
    simpa using this
  set R : ℕ → ℝ := fun i => o (i + 1) with hR
  set ρ : ℕ → ℝ := fun i => ι (i + 1) with hρ
  have hRa : ∀ i, R (i + 1) ≤ R i := fun i => hoa (i + 1)
  have hρa : ∀ i, ρ (i + 1) ≤ ρ i := fun i => hιa (i + 1)
  have hsumR := sum_cw_le (Chain.cons V t) R hRa
  have hsumρ := sum_cw_le (Chain.cons V t) ρ hρa
  have hq : ((k' + ks.foldr (· + ·) 0 : ℕ) : ℝ) + p = n := by rw [hn_def]; push_cast; ring
  have hps : (Chain.cons V t).psum R tt ≤ n * (V.κ / (4 * ((n : ℝ) + 1))) * ι 0 := by
    unfold psum
    have h1 : tt ≤ R 0 := htto 1
    have h2 : (p : ℝ) * tt ≤ p * R 0 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)
    have h3 : R 0 ≤ γ0 (Ls 0) * ι 0 := hg0
    have h4 : ((k' + ks.foldr (· + ·) 0 : ℕ) : ℝ) * R 0 + p * R 0 = n * R 0 := by
      rw [← hq]; ring
    have h5 : (n : ℝ) * R 0 ≤ n * (γ0 (Ls 0) * ι 0) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    have e : (n : ℝ) * (γ0 (Ls 0) * ι 0) = n * (V.κ / (4 * ((n : ℝ) + 1))) * ι 0 := by
      rw [hγ0]; ring
    linarith
  have hR0 : ∀ i, 0 ≤ R i := fun i => htt.trans (htto (i + 1))
  have hps0 : 0 ≤ (Chain.cons V t).psum R tt := by
    unfold psum
    have := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin (k' + ks.foldr (· + ·) 0)))) =>
      (Chain.cons V t).cw_ge R 0 hR0 j
    positivity
  obtain ⟨h1, h2, h3, hB⟩ := level_ineq (ps := (Chain.cons V t).psum R tt) hV hr hRe hRe0 hps0 hps
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i => (hι (i + 1)).le
  -- the base condition `s ∑ ρ ≤ r`
  have hbase : V.s * ∑ j, (Chain.cons V t).cw ρ j ≤ ι 0 := by
    have hρ0' : ρ 0 ≤ γ0 (Ls 0) * ι 0 := (hιo 1).trans hg0
    have hq0 : ((k' + ks.foldr (· + ·) 0 : ℕ) : ℝ) ≤ n := by rw [← hq]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have hnγ : (n : ℝ) * γ0 (Ls 0) ≤ 1 := by
      show (n : ℝ) * (V.κ / (4 * ((n : ℝ) + 1))) ≤ 1
      rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith [hV.κh, hV.κpos]
    have e1 : ∑ j, (Chain.cons V t).cw ρ j ≤ ι 0 := by
      calc ∑ j, (Chain.cons V t).cw ρ j ≤ ((k' + ks.foldr (· + ·) 0 : ℕ) : ℝ) * ρ 0 := hsumρ
        _ ≤ n * (γ0 (Ls 0) * ι 0) :=
            mul_le_mul hq0 hρ0' (hρ0 0) (Nat.cast_nonneg n)
        _ = (n * γ0 (Ls 0)) * ι 0 := by ring
        _ ≤ 1 * ι 0 := mul_le_mul_of_nonneg_right hnγ hr.le
        _ = ι 0 := one_mul _
    have e0 : 0 ≤ ∑ j, (Chain.cons V t).cw ρ j :=
      Finset.sum_nonneg fun j _ => (Chain.cons V t).cw_ge ρ 0 hρ0 j
    calc V.s * ∑ j, (Chain.cons V t).cw ρ j ≤ 1 * ∑ j, (Chain.cons V t).cw ρ j :=
          mul_le_mul_of_nonneg_right hV.s1 e0
      _ ≤ ι 0 := by linarith
  -- the scaling of the inner disc
  set B := 2 * (k * o 0 + (Chain.cons V t).psum R tt) with hBdef
  set μ₀ := V.β * ι 0 / (2 * B + V.β * ι 0) with hμ₀
  have hμ₀l : μl ≤ μ₀ := by
    rw [hμ₀, hμl, hμf]
    rw [div_le_div_iff₀ (by linarith [hV.β]) (by nlinarith [hV.β])]
    nlinarith [hV.β]
  have hμ₀1 : μ₀ ≤ 1 := by
    rw [hμ₀, div_le_one (by nlinarith [hV.β])]; nlinarith
  have hμ₀0 : 0 < μ₀ := lt_of_lt_of_le hμl0 hμ₀l
  refine ⟨hr, hρ0, hρa, hRa, fun i => htto (i + 1), hRe0, htt, ?_, hbase, h1, h2, h3, ?_⟩
  · exact hV.sn
  -- the rest of the chain
  have hfat' : ∀ j ≤ ks.length, C * o (j + 1) ≤ Lsh Ls j * (μ₀ / 4 * ι (j + 1)) := by
    intro j hj
    have h := hfat (j + 1) (by simp; omega)
    show C * o (j + 1) ≤ 4 * C / μl * Ls (j + 1) * (μ₀ / 4 * ι (j + 1))
    have hLsj := hLs (j + 1)
    have hιj := (hι (j + 1)).le
    have e : 4 * C / μl * Ls (j + 1) * (μ₀ / 4 * ι (j + 1)) =
        C * (μ₀ / μl) * (Ls (j + 1) * ι (j + 1)) := by field_simp; ring
    rw [e]
    have hr1 : 1 ≤ μ₀ / μl := by rw [le_div_iff₀ hμl0]; linarith
    have hC0 : 0 ≤ C := hCpos.le
    calc C * o (j + 1) ≤ C * (Ls (j + 1) * ι (j + 1)) := mul_le_mul_of_nonneg_left h hC0
      _ = C * 1 * (Ls (j + 1) * ι (j + 1)) := by ring
      _ ≤ C * (μ₀ / μl) * (Ls (j + 1) * ι (j + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hC0) (by positivity)
  have hgap' : ∀ j < ks.length, C * o (j + 1 + 1) ≤ Γ' (Lsh Ls) j * (μ₀ / 4 * ι (j + 1)) := by
    intro j hj
    have h := hgap (j + 1) (by simp; omega)
    simp only [show j + 1 ≠ 0 from Nat.succ_ne_zero j, if_false, Nat.add_sub_cancel] at h
    have hΓj := (hΓ'0 j).le
    have hιj := (hι (j + 1)).le
    have e : Γ' (Lsh Ls) j * (μl / (4 * C)) * ι (j + 1) * C =
        Γ' (Lsh Ls) j * (μl / 4 * ι (j + 1)) := by field_simp; ring
    have h' : C * o (j + 1 + 1) ≤ Γ' (Lsh Ls) j * (μl / 4 * ι (j + 1)) := by
      rw [← e]; nlinarith
    exact h'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by gcongr) hιj) hΓj)
  have hlast' : C * tt ≤ Γ' (Lsh Ls) ks.length * (μ₀ / 4 * ι (ks.length + 1)) := by
    have h := hlast
    simp only [List.length_cons, show ks.length + 1 ≠ 0 from Nat.succ_ne_zero _, if_false,
      Nat.add_sub_cancel] at h
    have hΓj := (hΓ'0 ks.length).le
    have hιj := (hι (ks.length + 1)).le
    have e : Γ' (Lsh Ls) ks.length * (μl / (4 * C)) * ι (ks.length + 1) * C =
        Γ' (Lsh Ls) ks.length * (μl / 4 * ι (ks.length + 1)) := by field_simp; ring
    have h' : C * tt ≤ Γ' (Lsh Ls) ks.length * (μl / 4 * ι (ks.length + 1)) := by
      rw [← e]; nlinarith
    exact h'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by gcongr) hιj) hΓj)
  exact ht (fun j => μ₀ / 4 * ι (j + 1)) (fun j => C * o (j + 1)) (C * tt)
    (fun j => by have := hι (j + 1); positivity)
    (fun j => by
      have h := hιo (j + 1); have h0 := (hι (j + 1)).le
      nlinarith)
    (fun j => mul_le_mul_of_nonneg_left (hιa (j + 1)) (by positivity))
    (fun j => mul_le_mul_of_nonneg_left (hoa (j + 1)) hCpos.le)
    (mul_nonneg hCpos.le htt) (fun j => mul_le_mul_of_nonneg_left (htto (j + 1)) hCpos.le)
    hfat' hgap' hlast'

/-- **Existence of chains with top-down gap thresholds.** -/
theorem exists_chain_sw (ks : List ℕ) : ∀ (k p : ℕ), 1 ≤ k → (∀ x ∈ ks, 1 ≤ x) → 1 ≤ p →
    GoalSW ks k p := by
  induction ks with
  | nil => intro k p hk _ hp; exact goal_nil k p hk hp
  | cons k' ks ih =>
      intro k p hk hks hp
      have hk' : 1 ≤ k' := hks k' (List.mem_cons_self _ _)
      exact goal_cons k' ks k p hk hk'
        (ih k' (p + k) hk' (fun x hx => hks x (List.mem_cons_of_mem _ hx)) (by omega))

end FlagSWExist
end DefinableSelector
