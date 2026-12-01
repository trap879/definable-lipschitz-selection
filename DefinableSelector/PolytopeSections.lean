import DefinableSelector.Nonvacuity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Hyperreal

/-!
# Polytopes over any ordered field: a non-Archimedean instance of Layer 2

Over a non-Archimedean field, compact sets in the order topology are singletons, so
`compactSectionCompactness` says nothing there (`Nonvacuity`). This module gives an instance of
the admissible-set interface `DefinableSectionCompactness` over **every** linearly ordered
field, with no topology and no o-minimality: `Adm S` means that `S` is a polytope, the convex
hull of a finite set (`IsPolytope`).

* `convexHull_inter_hyperplane`: `conv V ∩ {x_i = c} = conv E`, where `E` consists of the points
  of `V` on the hyperplane and the crossing points of the segments `[v, w]` with `v_i < c < w_i`
  (`sectionPts`, `cross`). The inclusion `⊆` uses explicit weights: with
  `D = Σ_{v_i < c} λ_v (c - v_i) = Σ_{w_i > c} λ_w (w_i - c)`, the pair `(v, w)` gets weight
  `λ_v λ_w (w_i - v_i) / D` (`dsum`).
* `exists_coordMin_polytope`, `exists_coordMax_polytope`: coordinate extrema are attained at
  vertices.
* `polytopeSectionCompactness`: the instance; `polytopeDCC`: every nonempty finite set gives a
  `DCC`.
* `theorem_2_1_polytopes`: over every linearly ordered field `R`, Archimedean or not, the `r02`
  selector `s_m^{(θ)}` selects a point of every polytope and is Lipschitz for the `R`-valued
  Hausdorff distance with the `r02` constant `C_recR θ m`.
* `hyperreal_segment`: over the hyperreals, the infinitesimal segment `[0, ε]` is admissible and
  the selector picks its midpoint `ε / 2`.
-/

open Set Finset

namespace DefinableSelector.OMinimal
namespace Polytope

variable {R : Type*} [LinearOrderedField R] {m : ℕ}

/-! ### Sections of polytopes -/

/-- Where the segment `[v, w]` meets `{x | x i = c}`. -/
def cross (i : Fin m) (c : R) (v w : Fin m → R) : Fin m → R :=
  (w i - v i)⁻¹ • ((w i - c) • v + (c - v i) • w)

lemma cross_apply_self {i : Fin m} {c : R} {v w : Fin m → R} (h : v i < w i) :
    cross i c v w i = c := by
  have hne : w i - v i ≠ 0 := sub_ne_zero.mpr h.ne'
  simp only [cross, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

lemma cross_mem {V : Set (Fin m → R)} {i : Fin m} {c : R} {v w : Fin m → R} (hv : v ∈ V)
    (hw : w ∈ V) (hvc : v i < c) (hcw : c < w i) : cross i c v w ∈ convexHull R V := by
  have hd : 0 < w i - v i := by linarith
  have e : cross i c v w = ((w i - v i)⁻¹ * (w i - c)) • v + ((w i - v i)⁻¹ * (c - v i)) • w := by
    simp only [cross, smul_add, smul_smul]
  rw [e]
  exact convex_convexHull R V (subset_convexHull R V hv) (subset_convexHull R V hw)
    (mul_nonneg (inv_nonneg.mpr hd.le) (by linarith))
    (mul_nonneg (inv_nonneg.mpr hd.le) (by linarith))
    (by rw [← mul_add, show w i - c + (c - v i) = w i - v i by ring, inv_mul_cancel₀ hd.ne'])

/-- The vertices of a section: points of `V` on the hyperplane and crossing points. -/
noncomputable def sectionPts (V : Finset (Fin m → R)) (i : Fin m) (c : R) :
    Finset (Fin m → R) :=
  V.filter (fun v => v i = c) ∪
    ((V.filter fun v => v i < c) ×ˢ (V.filter fun w => c < w i)).image
      fun q => cross i c q.1 q.2

lemma sum_split3 {M : Type*} [AddCommMonoid M] (V : Finset (Fin m → R)) (i : Fin m) (c : R)
    (f : (Fin m → R) → M) : ∑ v ∈ V, f v =
      ∑ v ∈ V.filter (fun v => v i < c), f v + ∑ v ∈ V.filter (fun v => v i = c), f v +
        ∑ v ∈ V.filter (fun v => c < v i), f v := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases lt_trichotomy (v i) c with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

/-- **The pair weights.** -/
lemma dsum {ι : Type*} (N P : Finset ι) (l a b f g : ι → R) {D : R} (hD : D ≠ 0)
    (hN : ∑ v ∈ N, l v * a v = D) (hP : ∑ w ∈ P, l w * b w = D) :
    ∑ v ∈ N, ∑ w ∈ P, l v * l w / D * (b w * f v + a v * g w) =
      ∑ v ∈ N, l v * f v + ∑ w ∈ P, l w * g w := by
  calc _ = ((∑ v ∈ N, l v * f v) * (∑ w ∈ P, l w * b w) +
        (∑ v ∈ N, l v * a v) * (∑ w ∈ P, l w * g w)) / D := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = _ := by rw [hN, hP]; field_simp; ring

/-- **A section of a polytope is a polytope.** -/
theorem convexHull_inter_hyperplane (V : Finset (Fin m → R)) (i : Fin m) (c : R) :
    convexHull R (V : Set (Fin m → R)) ∩ {x | x i = c} =
      convexHull R (sectionPts V i c : Set (Fin m → R)) := by
  have hHc : Convex R {x : Fin m → R | x i = c} := by
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rw [hx, hy, ← add_mul, hab, one_mul]
  have hsub : ∀ v ∈ sectionPts V i c, v ∈ convexHull R (sectionPts V i c : Set (Fin m → R)) :=
    fun v hv => subset_convexHull R _ hv
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    simp only [Set.mem_setOf_eq] at hxc
    obtain ⟨l, hl0, hl1, hlx⟩ := Finset.mem_convexHull'.mp hx
    set Nn := V.filter (fun v => v i < c) with hNn
    set Zz := V.filter (fun v => v i = c) with hZz
    set Pp := V.filter (fun v => c < v i) with hPp
    have hZmem : ∀ v ∈ Zz, v ∈ sectionPts V i c := fun v hv => Finset.mem_union_left _ hv
    have hPmem : ∀ q ∈ Nn ×ˢ Pp, cross i c q.1 q.2 ∈ sectionPts V i c :=
      fun q hq => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
    have hxi : ∑ v ∈ V, l v * v i = c := by
      have := congrFun hlx i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [this, hxc]
    have hbal : ∑ v ∈ V, l v * (c - v i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hl1, hxi, one_mul, sub_self]
    rw [sum_split3 V i c] at hbal
    have hZ0 : ∑ v ∈ Zz, l v * (c - v i) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [(Finset.mem_filter.mp hv).2, sub_self, mul_zero]
    set D := ∑ v ∈ Nn, l v * (c - v i) with hDdef
    have hPD : ∑ w ∈ Pp, l w * (w i - c) = D := by
      have : ∑ w ∈ Pp, l w * (w i - c) = -∑ w ∈ Pp, l w * (c - w i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [this]
      linarith
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun v hv =>
      mul_nonneg (hl0 v (Finset.mem_filter.mp hv).1) (by linarith [(Finset.mem_filter.mp hv).2])
    have hl1' := hl1
    rw [sum_split3 V i c] at hl1'
    have hx' : x = ∑ v ∈ Nn, l v • v + ∑ v ∈ Zz, l v • v + ∑ v ∈ Pp, l v • v := by
      rw [← hlx, sum_split3 V i c]
    rcases hD0.lt_or_eq with hD | hD
    · -- weights on `Zz ⊕ (Nn × Pp)`
      have key := (convex_convexHull R (sectionPts V i c : Set (Fin m → R))).sum_mem
        (t := Zz.disjSum (Nn ×ˢ Pp))
        (w := Sum.elim l fun q => l q.1 * l q.2 / D * ((q.2 i - c) + (c - q.1 i)))
        (z := Sum.elim (fun v => v) fun q => cross i c q.1 q.2) ?_ ?_ ?_
      · convert key using 1
        ext k
        rw [Finset.sum_apply, Finset.sum_disj_sum, Finset.sum_product]
        simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
        have hdbl : ∑ v ∈ Nn, ∑ w ∈ Pp, l v * l w / D * (w i - c + (c - v i)) *
            cross i c v w k = ∑ v ∈ Nn, l v * v k + ∑ w ∈ Pp, l w * w k := by
          rw [← dsum Nn Pp l (fun v => c - v i) (fun w => w i - c) (fun v => v k) (fun w => w k)
            hD.ne' rfl hPD]
          refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => ?_
          have hvw : v i < w i :=
            (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2
          have hne : w i - v i ≠ 0 := sub_ne_zero.mpr hvw.ne'
          simp only [cross, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          field_simp
          ring
        rw [hdbl]
        have := congrFun hx' k
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        ring
      · intro j hj
        cases j with
        | inl v => exact hl0 v (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hj)).1
        | inr q =>
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hj)
            have h1 := Finset.mem_filter.mp hq1
            have h2 := Finset.mem_filter.mp hq2
            exact mul_nonneg (div_nonneg (mul_nonneg (hl0 _ h1.1) (hl0 _ h2.1)) hD.le)
              (by linarith [h1.2, h2.2])
      · rw [Finset.sum_disj_sum, Finset.sum_product]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have h := dsum Nn Pp l (fun v => c - v i) (fun w => w i - c) (fun _ => 1) (fun _ => 1)
          hD.ne' rfl hPD
        simp only [mul_one] at h
        rw [h]
        linarith
      · intro j hj
        cases j with
        | inl v => exact hsub v (hZmem v (Finset.inl_mem_disjSum.mp hj))
        | inr q => exact hsub _ (hPmem q (Finset.inr_mem_disjSum.mp hj))
    · -- `D = 0`: all weight lies on the hyperplane
      have hN0 : ∀ v ∈ Nn, l v = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
          mul_nonneg (hl0 v (Finset.mem_filter.mp hv).1)
            (by linarith [(Finset.mem_filter.mp hv).2])).mp hD.symm
        intro v hv
        exact (mul_eq_zero.mp (h v hv)).resolve_right
          (by linarith [(Finset.mem_filter.mp hv).2])
      have hP0 : ∀ w ∈ Pp, l w = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
          mul_nonneg (hl0 w (Finset.mem_filter.mp hw).1)
            (by linarith [(Finset.mem_filter.mp hw).2])).mp (hPD.trans hD.symm)
        intro w hw
        exact (mul_eq_zero.mp (h w hw)).resolve_right
          (by linarith [(Finset.mem_filter.mp hw).2])
      have hsN : ∑ v ∈ Nn, l v = 0 := Finset.sum_eq_zero hN0
      have hsP : ∑ v ∈ Pp, l v = 0 := Finset.sum_eq_zero hP0
      have hvN : ∑ v ∈ Nn, l v • v = 0 := Finset.sum_eq_zero fun v hv => by rw [hN0 v hv, zero_smul]
      have hvP : ∑ v ∈ Pp, l v • v = 0 := Finset.sum_eq_zero fun v hv => by rw [hP0 v hv, zero_smul]
      rw [hx', hvN, hvP, zero_add, add_zero]
      exact (convex_convexHull R _).sum_mem (fun v hv => hl0 v (Finset.mem_filter.mp hv).1)
        (by linarith) (fun v hv => hsub v (hZmem v hv))
  · refine convexHull_min (fun p hp => ?_) ((convex_convexHull R _).inter hHc)
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hpV, hpc⟩ := Finset.mem_filter.mp hp
      exact ⟨subset_convexHull R _ hpV, hpc⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      have h1 := Finset.mem_filter.mp hq1
      have h2 := Finset.mem_filter.mp hq2
      exact ⟨cross_mem h1.1 h2.1 h1.2 h2.2, cross_apply_self (h1.2.trans h2.2)⟩

/-! ### The admissible class -/

/-- `S` is the convex hull of a finite set. -/
def IsPolytope (S : Set (Fin m → R)) : Prop := ∃ V : Finset (Fin m → R), S = convexHull R ↑V

lemma nonempty_of_hull {V : Finset (Fin m → R)} (hne : (convexHull R (V : Set (Fin m → R))).Nonempty) :
    V.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp at hne

theorem exists_coordMin_polytope {S : Set (Fin m → R)} (hS : IsPolytope S) (hne : S.Nonempty)
    (i : Fin m) : ∃ x ∈ S, ∀ y ∈ S, x i ≤ y i := by
  obtain ⟨V, rfl⟩ := hS
  obtain ⟨v, hv, hmin⟩ := V.exists_min_image (fun v => v i) (nonempty_of_hull hne)
  refine ⟨v, subset_convexHull R _ hv, fun y hy => ?_⟩
  have hconv : Convex R {y : Fin m → R | v i ≤ y i} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    have e : v i = s * v i + t * v i := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
  exact convexHull_min (fun w hw => hmin w hw) hconv hy

theorem exists_coordMax_polytope {S : Set (Fin m → R)} (hS : IsPolytope S) (hne : S.Nonempty)
    (i : Fin m) : ∃ x ∈ S, ∀ y ∈ S, y i ≤ x i := by
  obtain ⟨V, rfl⟩ := hS
  obtain ⟨v, hv, hmax⟩ := V.exists_max_image (fun v => v i) (nonempty_of_hull hne)
  refine ⟨v, subset_convexHull R _ hv, fun y hy => ?_⟩
  have hconv : Convex R {y : Fin m → R | y i ≤ v i} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
    have e : v i = s * v i + t * v i := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
  exact convexHull_min (fun w hw => hmax w hw) hconv hy

/-- **Projected sections of polytopes are polytopes.** -/
theorem isPolytope_projSection {n : ℕ} {S : Set (Fin (n + 1) → R)} (hS : IsPolytope S)
    (i : Fin (n + 1)) (c : R) : IsPolytope (Fin.removeNth i '' (S ∩ {x | x i = c})) := by
  obtain ⟨V, rfl⟩ := hS
  let f : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
    { toFun := Fin.removeNth i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨(sectionPts V i c).image (Fin.removeNth i), ?_⟩
  rw [convexHull_inter_hyperplane, Finset.coe_image]
  exact f.image_convexHull _

variable (R) in
/-- **Polytopes satisfy the admissible-set interface over every linearly ordered field.** -/
noncomputable def polytopeSectionCompactness : DefinableSectionCompactness R where
  Adm := fun S => IsPolytope S
  exists_coordMin := fun hS hne i => exists_coordMin_polytope hS hne i
  exists_coordMax := fun hS hne i => exists_coordMax_polytope hS hne i
  adm_projSection := fun hS i c => isPolytope_projSection hS i c

/-- The polytope of a nonempty finite set, as a `DCC`. -/
noncomputable def polytopeDCC (V : Finset (Fin m → R)) (hV : V.Nonempty) :
    @DCC R _ (polytopeSectionCompactness R) m :=
  letI := polytopeSectionCompactness R
  have hP : IsPolytope (convexHull R (V : Set (Fin m → R))) := ⟨V, rfl⟩
  have hne : (convexHull R (V : Set (Fin m → R))).Nonempty :=
    (Finset.coe_nonempty.mpr hV).mono (subset_convexHull R _)
  { carrier := convexHull R ↑V
    adm := hP
    nonempty := hne
    convex := convex_convexHull R _
    coordMin := fun j => (Classical.choose (exists_coordMin_polytope hP hne j)) j
    coordMax := fun j => (Classical.choose (exists_coordMax_polytope hP hne j)) j
    coordMin_attained := fun j =>
      ⟨_, (Classical.choose_spec (exists_coordMin_polytope hP hne j)).1, rfl⟩
    coordMax_attained := fun j =>
      ⟨_, (Classical.choose_spec (exists_coordMax_polytope hP hne j)).1, rfl⟩
    coordMin_le := fun j _ hy => (Classical.choose_spec (exists_coordMin_polytope hP hne j)).2 _ hy
    le_coordMax := fun j _ hy =>
      (Classical.choose_spec (exists_coordMax_polytope hP hne j)).2 _ hy }

/-! ### Theorem 2.1 (1), (2) for polytopes over any ordered field -/

/-- **The `r02` selector on polytopes over every linearly ordered field**, Archimedean or not:
membership and the `R`-valued Hausdorff–Lipschitz bound `C_recR θ m`. -/
theorem theorem_2_1_polytopes {θ : ℚ} (hθ0 : (0 : R) < (θ : R)) (hθ1 : (θ : R) < 1)
    (hm : 1 ≤ m) :
    letI := polytopeSectionCompactness R
    (∀ K : DCC R m, selectorR θ K ∈ K.carrier) ∧
      ∀ (K L : DCC R m) {δ : R}, 0 ≤ δ → HausdorffLeR K.carrier L.carrier δ →
        infDistR (selectorR θ K) (selectorR θ L) ≤ C_recR θ m * δ := by
  letI := polytopeSectionCompactness R
  exact ⟨fun K => selectorR_mem hθ1 hm K, fun K L _ hδ hH => selectorR_lipschitz hθ0 hθ1 hm K L hδ hH⟩

/-! ### A non-Archimedean example -/

section Example

attribute [local instance] polytopeSectionCompactness

open Hyperreal in
/-- **The infinitesimal segment `[0, ε]` over the hyperreals.** It is a polytope with two
distinct points, so it is not a singleton, and the selector picks its midpoint `ε / 2`. -/
theorem hyperreal_segment (θ : ℚ) (hV : ({0, fun _ => ε} : Finset (Fin 1 → ℝ*)).Nonempty) :
    (0 : Fin 1 → ℝ*) ∈ (polytopeDCC _ hV).carrier ∧
      (fun _ => ε) ∈ (polytopeDCC _ hV).carrier ∧ (0 : Fin 1 → ℝ*) ≠ (fun _ => ε) ∧
      selectorR θ (polytopeDCC _ hV) = fun _ => ε / 2 := by
  have h0 : (0 : Fin 1 → ℝ*) ∈ (polytopeDCC _ hV).carrier := subset_convexHull ℝ* _ (by simp)
  have hε : (fun _ => ε : Fin 1 → ℝ*) ∈ (polytopeDCC _ hV).carrier :=
    subset_convexHull ℝ* _ (by simp)
  -- every point has its coordinate in `[0, ε]`
  have hbox : ∀ y ∈ (polytopeDCC _ hV).carrier, 0 ≤ y 0 ∧ y 0 ≤ ε := by
    intro y hy
    have hconv : Convex ℝ* {y : Fin 1 → ℝ* | 0 ≤ y 0 ∧ y 0 ≤ ε} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      have e : ε = s * ε + t * ε := by rw [← add_mul, hst, one_mul]
      constructor
      · linarith [mul_nonneg hs ha.1, mul_nonneg ht hb.1]
      · linarith [mul_le_mul_of_nonneg_left ha.2 hs, mul_le_mul_of_nonneg_left hb.2 ht]
    refine convexHull_min (fun w hw => ?_) hconv hy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨le_rfl, epsilon_pos.le⟩
    · exact ⟨epsilon_pos.le, le_rfl⟩
  have hmin : (polytopeDCC _ hV).coordMin 0 = 0 := by
    obtain ⟨x, hx, hxe⟩ := (polytopeDCC _ hV).coordMin_attained 0
    exact le_antisymm ((polytopeDCC _ hV).coordMin_le 0 h0) (hxe ▸ (hbox x hx).1)
  have hmax : (polytopeDCC _ hV).coordMax 0 = ε := by
    obtain ⟨x, hx, hxe⟩ := (polytopeDCC _ hV).coordMax_attained 0
    exact le_antisymm (hxe ▸ (hbox x hx).2) ((polytopeDCC _ hV).le_coordMax 0 hε)
  refine ⟨h0, hε, fun h => epsilon_pos.ne (congrFun h 0), ?_⟩
  funext j
  fin_cases j
  simp only [selectorR, coordMidR, hmin, hmax]
  ring

end Example

end Polytope
end DefinableSelector.OMinimal
