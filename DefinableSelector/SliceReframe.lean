import DefinableSelector.FlagChain

/-!
# Re-framing a slice inside its own plane

`FlagChain` measures every level in the ambient frame, carried forward by relabelling. The
slice plane at level `ℓ` is the graph of a tilt `T` (`|T| ≤ s`), so in ambient coordinates the
earlier base becomes a tilted function of the rest. The next level then sees that tilt as thin
spread of size `s · (outer radius of the next level)`. As a result the gap needed at cut `ℓ`
depends on the fatness of block `ℓ + 1` as well as block `ℓ`. That is incompatible with
top-down cut thresholds `A(u)` that depend only on the blocks before the cut, as in Theorem 14.7.

The paper avoids this by measuring the next level inside the slice plane (Lemma 12.1, rotation
`Q`). This file proves the linear-algebra core of that re-framing, in the plane
`P = {(T g, g)}`, `g = (w, t)`, against the flag subspace `W = {t = 0}`:

* `graph_split`: every `d = (T g, g) ∈ P` splits as `π d + ν d` with `π d = (T (w, 0), (w, 0)) ∈ P ∩ W`
  and `ν d = (T (0, t), (0, t)) ∈ P`.
* `graph_split_norm`: `|ν d| ≤ (1 + s) |t|` and `|π d| ≤ (1 + s) |w|`.

So within `P` the distance from `P ∩ W` is at most `(1 + s)` times the ambient thin spread, and
the spread along `P ∩ W` is at most `(1 + s)` times the ambient next-base spread. Neither
involves the fatness of later blocks: a slice of a sandwiched body is again sandwiched, with
constants degraded only by `1 + s` and by the scaling `μ` of the inner disc.
-/

open Matrix

namespace DefinableSelector
namespace SliceReframe

open EuclideanGeometry ConeFrame

variable {k a b : ℕ}

/-- The point `(T g, g)` of the graph plane. -/
def gvec (T : Matrix (Fin k) (Fin (a + b)) ℝ) (g : Fin (a + b) → ℝ) : Fin (k + (a + b)) → ℝ :=
  Fin.append (T *ᵥ g) g

lemma gvec_add (T : Matrix (Fin k) (Fin (a + b)) ℝ) (g g' : Fin (a + b) → ℝ) :
    gvec T (g + g') = gvec T g + gvec T g' := by
  unfold gvec
  rw [mulVec_add]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

lemma eucNorm_gvec_le (T : Matrix (Fin k) (Fin (a + b)) ℝ) {s : ℝ}
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (g : Fin (a + b) → ℝ) :
    eucNorm (gvec T g) ≤ (1 + s) * eucNorm g := by
  unfold gvec
  have := eucNorm_append_le (T *ᵥ g) g
  have h := hT g
  linarith

/-- **The split of a plane vector along the flag subspace.** -/
theorem graph_split (T : Matrix (Fin k) (Fin (a + b)) ℝ) (w : Fin a → ℝ) (t : Fin b → ℝ) :
    gvec T (Fin.append w t) =
      gvec T (Fin.append w (0 : Fin b → ℝ)) + gvec T (Fin.append (0 : Fin a → ℝ) t) := by
  have e : (Fin.append w t : Fin (a + b) → ℝ) =
      Fin.append w (0 : Fin b → ℝ) + Fin.append (0 : Fin a → ℝ) t := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Pi.add_apply, Fin.append_left, Fin.append_left, Fin.append_left]; simp
    · rw [Pi.add_apply, Fin.append_right, Fin.append_right, Fin.append_right]; simp
  rw [e, gvec_add]

/-- **The split is controlled by the ambient spreads**, with no dependence on later fatness. -/
theorem graph_split_norm (T : Matrix (Fin k) (Fin (a + b)) ℝ) {s : ℝ}
    (hT : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f) (w : Fin a → ℝ) (t : Fin b → ℝ) :
    eucNorm (gvec T (Fin.append w (0 : Fin b → ℝ))) ≤ (1 + s) * eucNorm w ∧
      eucNorm (gvec T (Fin.append (0 : Fin a → ℝ) t)) ≤ (1 + s) * eucNorm t := by
  have hw : eucNorm (Fin.append w (0 : Fin b → ℝ)) = eucNorm w := by
    unfold eucNorm eucNormSq
    rw [Fin.sum_univ_add]
    simp
  have ht : eucNorm (Fin.append (0 : Fin a → ℝ) t) = eucNorm t := by
    unfold eucNorm eucNormSq
    rw [Fin.sum_univ_add]
    simp
  constructor
  · have := eucNorm_gvec_le T hT (Fin.append w 0); rwa [hw] at this
  · have := eucNorm_gvec_le T hT (Fin.append 0 t); rwa [ht] at this

/-- The flag part `π d` lies in the flag subspace `W = {t = 0}`. -/
lemma gvec_flag_mem (T : Matrix (Fin k) (Fin (a + b)) ℝ) (w : Fin a → ℝ) (j : Fin b) :
    gvec T (Fin.append w (0 : Fin b → ℝ)) (Fin.natAdd k (Fin.natAdd a j)) = 0 := by
  simp [gvec]

end SliceReframe
end DefinableSelector
