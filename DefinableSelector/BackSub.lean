import DefinableSelector.EuclideanGeometry
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Back substitution for nearly diagonal upper-triangular maps

A linear map `L` on `Fin n → ℝ` with
* `(L g) i = 0` when `g` is supported on `{l < i}` (upper triangular),
* `|(L g) i| ≤ ε ∑ |g l|` when `g` is supported on `{l > i}` (small off-diagonal part),
* `|(L e_i) i| ≥ d` (diagonal bounded below)

is invertible, and it maps the box `|g i| ≤ a i` onto a set containing the box `|y i| ≤ c a i`
whenever the widths `a` are nonnegative and nonincreasing and `c + ε n ≤ d`
(`backsub`). This is the inner-box step of re-framing a slice: the coordinates of the slice frame
are such a map of the plane coordinates, with `ε = s²` and `d = 1/2`.
-/

namespace DefinableSelector
namespace BackSub

variable {n : ℕ}

/-- The `l`-th coordinate vector. -/
def ev (l : Fin n) : Fin n → ℝ := fun j => if l = j then 1 else 0

lemma split3 (g : Fin n → ℝ) (i : Fin n) :
    g = (fun l => if l < i then g l else 0) + g i • ev i + (fun l => if i < l then g l else 0) := by
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev]
  rcases lt_trichotomy l i with h | h | h
  · simp [h, not_lt.mpr h.le, h.ne']
  · subst h; simp
  · simp [h, not_lt.mpr h.le, h.ne]

/-- **The a-priori bound** of back substitution. -/
theorem backsub_bound (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {d ε c : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (htri : ∀ g i, (∀ l, i ≤ l → g l = 0) → L g i = 0)
    (hoff : ∀ g i, (∀ l, l ≤ i → g l = 0) → |L g i| ≤ ε * ∑ l, |g l|)
    (hdiag : ∀ i, d ≤ |L (ev i) i|)
    {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hanti : ∀ i l, i ≤ l → a l ≤ a i)
    (hc : c + ε * n ≤ d) (g : Fin n → ℝ) (hy : ∀ i, |L g i| ≤ c * a i) :
    ∀ i, |g i| ≤ a i := by
  have key : ∀ t : ℕ, ∀ i : Fin n, n - 1 - (i : ℕ) < t → |g i| ≤ a i := by
    intro t
    induction t with
    | zero => intro i h; omega
    | succ t ih =>
      intro i hi
      have hgt : ∀ l, i < l → |g l| ≤ a l := fun l hl => ih l (by
        have : (i : ℕ) < l := hl
        have : (l : ℕ) < n := l.2
        omega)
      set glt : Fin n → ℝ := fun l => if l < i then g l else 0 with hglt
      set ggt : Fin n → ℝ := fun l => if i < l then g l else 0 with hggt
      have hs := split3 g i
      have hL : L g i = L glt i + g i * L (ev i) i + L ggt i := by
        conv_lhs => rw [hs]
        rw [map_add, map_add, map_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      have h1 : L glt i = 0 := htri glt i fun l hl => by
        simp only [hglt]; rw [if_neg (not_lt.mpr hl)]
      have h2 : |L ggt i| ≤ ε * (n * a i) := by
        refine (hoff ggt i fun l hl => by simp only [hggt]; rw [if_neg (not_lt.mpr hl)]).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hε
        calc ∑ l, |ggt l| ≤ ∑ _l : Fin n, a i := Finset.sum_le_sum fun l _ => by
              simp only [hggt]
              split_ifs with h
              · exact (hgt l h).trans (hanti i l h.le)
              · rw [abs_zero]; exact ha0 i
          _ = n * a i := by simp
      have h3 : |g i| * d ≤ |g i| * |L (ev i) i| := mul_le_mul_of_nonneg_left (hdiag i) (abs_nonneg _)
      have h4 : |g i * L (ev i) i| ≤ |L g i| + |L ggt i| := by
        have : g i * L (ev i) i = L g i - L ggt i := by rw [hL, h1]; ring
        rw [this]; exact abs_sub _ _
      rw [abs_mul] at h4
      have h5 := hy i
      have h6 : |g i| * d ≤ d * a i := by nlinarith [ha0 i]
      have h7 : |g i| ≤ a i := by
        by_contra hne
        push_neg at hne
        nlinarith
      exact h7
  intro i
  exact key (n - (i : ℕ)) i (by have := i.2; omega)

/-- **Back substitution.** -/
theorem backsub (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {d ε c : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (htri : ∀ g i, (∀ l, i ≤ l → g l = 0) → L g i = 0)
    (hoff : ∀ g i, (∀ l, l ≤ i → g l = 0) → |L g i| ≤ ε * ∑ l, |g l|)
    (hdiag : ∀ i, d ≤ |L (ev i) i|)
    {a : Fin n → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hanti : ∀ i l, i ≤ l → a l ≤ a i)
    (hc0 : 0 ≤ c) (hc : c + ε * n ≤ d) (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ c * a i) :
    ∃ g, L g = y ∧ ∀ i, |g i| ≤ a i := by
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hb := backsub_bound L hd hε htri hoff hdiag (a := fun _ => 0) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (c := 0) (by linarith) g (fun i => by rw [hg]; simp)
    funext i
    exact abs_nonpos_iff.mp (hb i)
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective.mp hinj) y
  exact ⟨g, hg, backsub_bound L hd hε htri hoff hdiag ha0 hanti hc g (fun i => by rw [hg]; exact hy i)⟩

/-- `|x| ≤ ∑ |x i|`. -/
lemma eucNorm_le_sum_abs (x : Fin n → ℝ) : EuclideanGeometry.eucNorm x ≤ ∑ i, |x i| := by
  have h0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
    (fun i _ => abs_nonneg _)
  simp only [sq_abs] at h
  unfold EuclideanGeometry.eucNorm EuclideanGeometry.eucNormSq
  calc Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt ((∑ i, |x i|) ^ 2) := Real.sqrt_le_sqrt h
    _ = ∑ i, |x i| := Real.sqrt_sq h0

end BackSub
end DefinableSelector
