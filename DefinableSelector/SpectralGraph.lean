import DefinableSelector.EuclideanGeometry
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# DefinableSelector.SpectralGraph

Algebraic engine for the cone-frame perturbation lemma, on `ℝ^(k+n)` with
`E` = first `k` coordinates and `F` = last `n` coordinates.

* blocks `blkEE/EF/FE/FF`, `mulVec_append`, `blkFE_eq_transpose`;
* `graphSub T = {(T f, f)}`, `cographSub T = {(e, -Tᵀ e)} = dotOrth (graphSub T)`;
* `specSub M θ = ⨆_{μ > θ} ker (M - μ I)`, its projector `specProj`, and the explicit
  graph projector `graphProj` (Theorem 1: `specSub_eq_of_invariant`,
  `specProj_eq_graphProj`);
* Theorem 2 `exists_riccati_graph` (contraction iteration for the Riccati equation);
* Theorem 3 `graph_invariant`, `graph_rayleigh_lower`, `cograph_rayleigh_upper`,
  `specSub_eq_graph`;
* Theorem 4 `sylvester_diff_bound`; Theorem 5 `graphProj_diff_bound`.

Symmetry of a matrix is stated as `Mᵀ = M`.  The spectral theorem input is proved
directly (Rayleigh maximization on a compact sphere, `exists_eigvec_of_invariant`).
-/

open Filter Topology

noncomputable section

namespace DefinableSelector
namespace SpectralGraph

open EuclideanGeometry Matrix

/-! ## Basic vector and matrix facts -/

section Basic

variable {m l : ℕ}

lemma dot_eq_dotProduct (x y : Fin m → ℝ) : dot x y = x ⬝ᵥ y := rfl

lemma dot_mulVec_left (A : Matrix (Fin m) (Fin l) ℝ) (x : Fin l → ℝ) (y : Fin m → ℝ) :
    dot (A *ᵥ x) y = dot x (Aᵀ *ᵥ y) := by
  rw [dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_comm, dotProduct_mulVec,
    mulVec_transpose, dotProduct_comm]

lemma dot_mulVec_symm {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A) (x y : Fin m → ℝ) :
    dot (A *ᵥ x) y = dot x (A *ᵥ y) := by
  rw [dot_mulVec_left, hA]

lemma eq_zero_of_dot_self {x : Fin m → ℝ} (h : dot x x = 0) : x = 0 :=
  eucNormSq_eq_zero.mp (by rw [eucNormSq_eq_dot]; exact h)

lemma eq_of_forall_dot {a b : Fin m → ℝ} (h : ∀ x, dot x a = dot x b) : a = b := by
  rw [← sub_eq_zero]
  apply eq_zero_of_dot_self
  rw [dot_sub_right, h (a - b), sub_self]

lemma matrix_eq_of_mulVec {A B : Matrix (Fin m) (Fin l) ℝ} (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma toMatrix'_mulVec (f : (Fin l → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (x : Fin l → ℝ) :
    LinearMap.toMatrix' f *ᵥ x = f x := by
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

lemma le_of_sq_le_mul {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) : x ≤ c := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; exact hc
  · nlinarith

/-- Euclidean operator bounds pass to the transpose. -/
lemma eucNorm_transpose_le {X : Matrix (Fin m) (Fin l) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f, eucNorm (X *ᵥ f) ≤ c * eucNorm f) (e : Fin m → ℝ) :
    eucNorm (Xᵀ *ᵥ e) ≤ c * eucNorm e := by
  have key : dot (Xᵀ *ᵥ e) (Xᵀ *ᵥ e) = dot e (X *ᵥ (Xᵀ *ᵥ e)) := by
    rw [dot_mulVec_left, transpose_transpose]
  have h1 : eucNorm (Xᵀ *ᵥ e) ^ 2 ≤ (c * eucNorm e) * eucNorm (Xᵀ *ᵥ e) := by
    rw [eucNorm_sq, eucNormSq_eq_dot, key]
    calc dot e (X *ᵥ (Xᵀ *ᵥ e)) ≤ eucNorm e * eucNorm (X *ᵥ (Xᵀ *ᵥ e)) :=
          dot_le_eucNorm_mul _ _
      _ ≤ eucNorm e * (c * eucNorm (Xᵀ *ᵥ e)) :=
          mul_le_mul_of_nonneg_left (h _) (eucNorm_nonneg _)
      _ = (c * eucNorm e) * eucNorm (Xᵀ *ᵥ e) := by ring
  exact le_of_sq_le_mul (eucNorm_nonneg _) (mul_nonneg hc (eucNorm_nonneg _)) h1

/-- An anisotropic operator bound plus a dual gauge bounds the transpose. -/
lemma eucNorm_transpose_le_gauge (w : (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → ℝ)
    (hg : ∀ a v, |dot a v| ≤ g a * w v) (hg0 : ∀ a, 0 ≤ g a)
    {X : Matrix (Fin m) (Fin l) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f, w (X *ᵥ f) ≤ c * eucNorm f) (e : Fin m → ℝ) :
    eucNorm (Xᵀ *ᵥ e) ≤ c * g e := by
  have key : dot (Xᵀ *ᵥ e) (Xᵀ *ᵥ e) = dot e (X *ᵥ (Xᵀ *ᵥ e)) := by
    rw [dot_mulVec_left, transpose_transpose]
  have h1 : eucNorm (Xᵀ *ᵥ e) ^ 2 ≤ (c * g e) * eucNorm (Xᵀ *ᵥ e) := by
    rw [eucNorm_sq, eucNormSq_eq_dot, key]
    calc dot e (X *ᵥ (Xᵀ *ᵥ e)) ≤ |dot e (X *ᵥ (Xᵀ *ᵥ e))| := le_abs_self _
      _ ≤ g e * w (X *ᵥ (Xᵀ *ᵥ e)) := hg _ _
      _ ≤ g e * (c * eucNorm (Xᵀ *ᵥ e)) := mul_le_mul_of_nonneg_left (h _) (hg0 e)
      _ = (c * g e) * eucNorm (Xᵀ *ᵥ e) := by ring
  exact le_of_sq_le_mul (eucNorm_nonneg _) (mul_nonneg hc (hg0 e)) h1

end Basic

/-! ## Coercive square matrices -/

section Coercive

variable {n : ℕ}

lemma coercive_norm {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ}
    (h : ∀ f, α * eucNormSq f ≤ dot (A *ᵥ f) f) (f : Fin n → ℝ) :
    α * eucNorm f ≤ eucNorm (A *ᵥ f) := by
  rcases (eucNorm_nonneg f).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact eucNorm_nonneg _
  · apply le_of_mul_le_mul_right _ h0
    calc α * eucNorm f * eucNorm f = α * eucNormSq f := by rw [← eucNorm_sq]; ring
      _ ≤ dot (A *ᵥ f) f := h f
      _ ≤ eucNorm (A *ᵥ f) * eucNorm f := dot_le_eucNorm_mul _ _

lemma coercive_isUnit_det {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ f, α * eucNormSq f ≤ dot (A *ᵥ f) f) : IsUnit A.det := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h1 : A *ᵥ (x - y) = 0 := by
      change A *ᵥ x = A *ᵥ y at hxy
      rw [mulVec_sub, hxy, sub_self]
    have h2 := coercive_norm h (x - y)
    rw [h1, eucNorm_zero] at h2
    have h3 : eucNorm (x - y) = 0 :=
      le_antisymm (by nlinarith [eucNorm_nonneg (x - y)]) (eucNorm_nonneg _)
    exact sub_eq_zero.mp (eucNorm_eq_zero.mp h3)
  exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

lemma coercive_mulVec_inv {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ f, α * eucNormSq f ≤ dot (A *ᵥ f) f) (g : Fin n → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ g) = g := by
  rw [mulVec_mulVec, mul_nonsing_inv A (coercive_isUnit_det hα h), one_mulVec]

lemma coercive_inv_mulVec {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ f, α * eucNormSq f ≤ dot (A *ᵥ f) f) (g : Fin n → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ g) = g := by
  rw [mulVec_mulVec, nonsing_inv_mul A (coercive_isUnit_det hα h), one_mulVec]

lemma coercive_inv_norm {A : Matrix (Fin n) (Fin n) ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ f, α * eucNormSq f ≤ dot (A *ᵥ f) f) (g : Fin n → ℝ) :
    α * eucNorm (A⁻¹ *ᵥ g) ≤ eucNorm g := by
  have := coercive_norm h (A⁻¹ *ᵥ g)
  rwa [coercive_mulVec_inv hα h] at this

end Coercive

/-! ## Block decomposition of `Fin (k + n)` -/

section Blocks

variable {k n : ℕ}

/-- `E E` block (first `k` coordinates). -/
def blkEE (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => M (Fin.castAdd n i) (Fin.castAdd n j)

/-- `E F` block. -/
def blkEF (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  fun i j => M (Fin.castAdd n i) (Fin.natAdd k j)

/-- `F E` block. -/
def blkFE (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  fun i j => M (Fin.natAdd k i) (Fin.castAdd n j)

/-- `F F` block (last `n` coordinates). -/
def blkFF (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M (Fin.natAdd k i) (Fin.natAdd k j)

lemma blkEE_sub (M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    blkEE (M' - M) = blkEE M' - blkEE M := rfl
lemma blkEF_sub (M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    blkEF (M' - M) = blkEF M' - blkEF M := rfl
lemma blkFE_sub (M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    blkFE (M' - M) = blkFE M' - blkFE M := rfl
lemma blkFF_sub (M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    blkFF (M' - M) = blkFF M' - blkFF M := rfl

lemma blkFE_eq_transpose {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M) :
    blkFE M = (blkEF M)ᵀ := by
  ext i j
  have := congrFun (congrFun hM (Fin.natAdd k i)) (Fin.castAdd n j)
  simpa [blkFE, blkEF] using this.symm

lemma append_add (a c : Fin k → ℝ) (b d : Fin n → ℝ) :
    Fin.append (a + c) (b + d) = Fin.append a b + Fin.append c d := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma append_sub (a c : Fin k → ℝ) (b d : Fin n → ℝ) :
    Fin.append (a - c) (b - d) = Fin.append a b - Fin.append c d := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma append_smul (t : ℝ) (a : Fin k → ℝ) (b : Fin n → ℝ) :
    Fin.append (t • a) (t • b) = t • Fin.append a b := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma append_zero : Fin.append (0 : Fin k → ℝ) (0 : Fin n → ℝ) = 0 := by
  funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp

lemma dot_append (a c : Fin k → ℝ) (b d : Fin n → ℝ) :
    dot (Fin.append a b) (Fin.append c d) = dot a c + dot b d := by
  simp [dot, Fin.sum_univ_add]

lemma eucNormSq_append (a : Fin k → ℝ) (b : Fin n → ℝ) :
    eucNormSq (Fin.append a b) = eucNormSq a + eucNormSq b := by
  simp [eucNormSq, Fin.sum_univ_add]

lemma eucNorm_append_le (a : Fin k → ℝ) (b : Fin n → ℝ) :
    eucNorm (Fin.append a b) ≤ eucNorm a + eucNorm b := by
  rw [eucNorm, eucNormSq_append,
    ← Real.sqrt_sq (add_nonneg (eucNorm_nonneg a) (eucNorm_nonneg b))]
  apply Real.sqrt_le_sqrt
  rw [add_sq, eucNorm_sq, eucNorm_sq]
  nlinarith [eucNorm_nonneg a, eucNorm_nonneg b]

/-- First `k` coordinates. -/
def ePart (z : Fin (k + n) → ℝ) : Fin k → ℝ := fun i => z (Fin.castAdd n i)

/-- Last `n` coordinates. -/
def fPart (z : Fin (k + n) → ℝ) : Fin n → ℝ := fun j => z (Fin.natAdd k j)

@[simp] lemma ePart_append (a : Fin k → ℝ) (b : Fin n → ℝ) : ePart (Fin.append a b) = a :=
  funext fun i => by simp [ePart]

@[simp] lemma fPart_append (a : Fin k → ℝ) (b : Fin n → ℝ) : fPart (Fin.append a b) = b :=
  funext fun j => by simp [fPart]

lemma append_parts (z : Fin (k + n) → ℝ) : Fin.append (ePart z) (fPart z) = z :=
  Fin.append_castAdd_natAdd

/-- Block action of `M` on `Fin.append x y`. -/
lemma mulVec_append (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (x : Fin k → ℝ)
    (y : Fin n → ℝ) :
    M *ᵥ Fin.append x y =
      Fin.append (blkEE M *ᵥ x + blkEF M *ᵥ y) (blkFE M *ᵥ x + blkFF M *ᵥ y) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_add, blkEE, blkEF, blkFE, blkFF]

end Blocks

/-! ## Graph and cograph subspaces -/

section Graph

variable {k n : ℕ}

/-- Graph vector `(T f, f)`. -/
def graphVec (T : Matrix (Fin k) (Fin n) ℝ) (f : Fin n → ℝ) : Fin (k + n) → ℝ :=
  Fin.append (T *ᵥ f) f

/-- The graph embedding `f ↦ (T f, f)` as a linear map. -/
def graphLin (T : Matrix (Fin k) (Fin n) ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) where
  toFun := graphVec T
  map_add' f g := by simp only [graphVec, mulVec_add, append_add]
  map_smul' c f := by simp only [graphVec, mulVec_smul, append_smul, RingHom.id_apply]

/-- `graph(T) = {(T f, f)}`. -/
def graphSub (T : Matrix (Fin k) (Fin n) ℝ) : Submodule ℝ (Fin (k + n) → ℝ) :=
  LinearMap.range (graphLin T)

/-- Cograph vector `(e, -Tᵀ e)`. -/
def cographVec (T : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ) : Fin (k + n) → ℝ :=
  Fin.append e (-(Tᵀ *ᵥ e))

/-- The cograph embedding as a linear map. -/
def cographLin (T : Matrix (Fin k) (Fin n) ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) where
  toFun := cographVec T
  map_add' f g := by simp only [cographVec, mulVec_add, neg_add, append_add]
  map_smul' c f := by
    simp only [cographVec, mulVec_smul, ← smul_neg, append_smul, RingHom.id_apply]

/-- `cograph(T) = {(e, -Tᵀ e)}`. -/
def cographSub (T : Matrix (Fin k) (Fin n) ℝ) : Submodule ℝ (Fin (k + n) → ℝ) :=
  LinearMap.range (cographLin T)

lemma mem_graphSub {T : Matrix (Fin k) (Fin n) ℝ} {z : Fin (k + n) → ℝ} :
    z ∈ graphSub T ↔ ∃ f, graphVec T f = z := LinearMap.mem_range

lemma mem_cographSub {T : Matrix (Fin k) (Fin n) ℝ} {z : Fin (k + n) → ℝ} :
    z ∈ cographSub T ↔ ∃ e, cographVec T e = z := LinearMap.mem_range

lemma graphVec_zero (T : Matrix (Fin k) (Fin n) ℝ) : graphVec T 0 = 0 := by
  simp [graphVec, append_zero]

end Graph

/-! ## Dot-orthogonal complements and projectors -/

section Orth

variable {m : ℕ}

/-- Dot-orthogonal complement. -/
def dotOrth (W : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {z | ∀ w ∈ W, dot z w = 0}
  add_mem' := by
    intro a b ha hb w hw
    rw [dot_add_left, ha w hw, hb w hw, add_zero]
  zero_mem' := by
    intro w _
    exact dot_zero_left w
  smul_mem' := by
    intro c a ha w hw
    rw [dot_smul_left, ha w hw, mul_zero]

lemma mem_dotOrth {W : Submodule ℝ (Fin m → ℝ)} {z : Fin m → ℝ} :
    z ∈ dotOrth W ↔ ∀ w ∈ W, dot z w = 0 := Iff.rfl

lemma eq_zero_of_mem_of_mem_dotOrth {W : Submodule ℝ (Fin m → ℝ)} {z : Fin m → ℝ}
    (h1 : z ∈ W) (h2 : z ∈ dotOrth W) : z = 0 :=
  eq_zero_of_dot_self (h2 z h1)

/-- The dot-orthogonal complement of an invariant subspace of a symmetric matrix is invariant. -/
lemma dotOrth_invariant {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M)
    {W : Submodule ℝ (Fin m → ℝ)} (hW : ∀ z ∈ W, M *ᵥ z ∈ W) :
    ∀ z ∈ dotOrth W, M *ᵥ z ∈ dotOrth W := by
  intro z hz w hw
  rw [dot_mulVec_symm hM]
  exact hz _ (hW w hw)

/-- Transport between `Fin m → ℝ` and `EuclideanSpace ℝ (Fin m)`. -/
abbrev eqv (m : ℕ) : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin m → ℝ)

/-- A submodule of `Fin m → ℝ`, viewed in `EuclideanSpace ℝ (Fin m)`. -/
def eucSub (W : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  W.comap (eqv m).toLinearMap

lemma inner_eq_dot (x y : EuclideanSpace ℝ (Fin m)) :
    inner x y = dot (eqv m x) (eqv m y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dot, dotProduct]

lemma mem_eucSub {W : Submodule ℝ (Fin m → ℝ)} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ eucSub W ↔ eqv m x ∈ W := Iff.rfl

lemma symm_mem_eucSub {W : Submodule ℝ (Fin m → ℝ)} {z : Fin m → ℝ} :
    (eqv m).symm z ∈ eucSub W ↔ z ∈ W := by
  rw [mem_eucSub, LinearEquiv.apply_symm_apply]

lemma symm_mem_orthogonal {W : Submodule ℝ (Fin m → ℝ)} {z : Fin m → ℝ} :
    (eqv m).symm z ∈ (eucSub W)ᗮ ↔ z ∈ dotOrth W := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h u hu
    have := h ((eqv m).symm u) (symm_mem_eucSub.mpr hu)
    rwa [inner_eq_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  · intro h u hu
    rw [inner_eq_dot, LinearEquiv.apply_symm_apply]
    exact h _ (mem_eucSub.mp hu)

/-- Orthogonal decomposition `v = w + w'` with `w ∈ W`, `w' ⊥ W`. -/
lemma exists_decomp (W : Submodule ℝ (Fin m → ℝ)) (v : Fin m → ℝ) :
    ∃ w ∈ W, ∃ w' ∈ dotOrth W, v = w + w' := by
  obtain ⟨y, hy, z, hz, hv⟩ := (eucSub W).exists_add_mem_mem_orthogonal ((eqv m).symm v)
  refine ⟨eqv m y, mem_eucSub.mp hy, eqv m z, ?_, ?_⟩
  · rw [← symm_mem_orthogonal, LinearEquiv.symm_apply_apply]; exact hz
  · have := congrArg (eqv m) hv
    rwa [LinearEquiv.apply_symm_apply, map_add] at this

/-- `P` is the dot-orthogonal projector onto `W`. -/
def IsDotProj (W : Submodule ℝ (Fin m → ℝ)) (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ z ∈ W, P *ᵥ z = z) ∧ ∀ z ∈ dotOrth W, P *ᵥ z = 0

lemma IsDotProj.mulVec_decomp {W : Submodule ℝ (Fin m → ℝ)} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) {z w w' : Fin m → ℝ} (hw : w ∈ W) (hw' : w' ∈ dotOrth W)
    (hz : z = w + w') : P *ᵥ z = w := by
  rw [hz, mulVec_add, hP.1 w hw, hP.2 w' hw', add_zero]

lemma IsDotProj.mulVec_mem {W : Submodule ℝ (Fin m → ℝ)} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) (z : Fin m → ℝ) : P *ᵥ z ∈ W := by
  obtain ⟨w, hw, w', hw', hz⟩ := exists_decomp W z
  rw [hP.mulVec_decomp hw hw' hz]; exact hw

/-- Uniqueness of dot-orthogonal projectors. -/
lemma IsDotProj.unique {W : Submodule ℝ (Fin m → ℝ)} {P Q : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) (hQ : IsDotProj W Q) : P = Q := by
  apply matrix_eq_of_mulVec
  intro z
  obtain ⟨w, hw, w', hw', hz⟩ := exists_decomp W z
  rw [hP.mulVec_decomp hw hw' hz, hQ.mulVec_decomp hw hw' hz]

lemma IsDotProj.mul_self {W : Submodule ℝ (Fin m → ℝ)} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) : P * P = P := by
  apply matrix_eq_of_mulVec
  intro z
  rw [← mulVec_mulVec, hP.1 _ (hP.mulVec_mem z)]

lemma IsDotProj.dot_symm {W : Submodule ℝ (Fin m → ℝ)} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) (x y : Fin m → ℝ) : dot (P *ᵥ x) y = dot x (P *ᵥ y) := by
  obtain ⟨a, ha, a', ha', hx⟩ := exists_decomp W x
  obtain ⟨b, hb, b', hb', hy⟩ := exists_decomp W y
  rw [hP.mulVec_decomp ha ha' hx, hP.mulVec_decomp hb hb' hy, hy, hx, dot_add_right,
    dot_add_left, dot_comm a b', hb' a ha, ha' b hb]

lemma IsDotProj.transpose_eq {W : Submodule ℝ (Fin m → ℝ)} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsDotProj W P) : Pᵀ = P := by
  apply matrix_eq_of_mulVec
  intro y
  apply eq_of_forall_dot
  intro x
  rw [← dot_mulVec_left, hP.dot_symm]

/-- The dot-orthogonal projector onto `W`, via Mathlib's orthogonal projection. -/
def dotProj (W : Submodule ℝ (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' ((eqv m).toLinearMap ∘ₗ (eucSub W).subtype ∘ₗ
    (orthogonalProjection (eucSub W)).toLinearMap ∘ₗ (eqv m).symm.toLinearMap)

lemma dotProj_mulVec (W : Submodule ℝ (Fin m → ℝ)) (z : Fin m → ℝ) :
    dotProj W *ᵥ z =
      eqv m ((orthogonalProjection (eucSub W) ((eqv m).symm z) : EuclideanSpace ℝ (Fin m))) := by
  rw [dotProj, toMatrix'_mulVec]; rfl

lemma dotProj_isDotProj (W : Submodule ℝ (Fin m → ℝ)) : IsDotProj W (dotProj W) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [dotProj_mulVec,
      orthogonalProjection_mem_subspace_eq_self (⟨(eqv m).symm z, symm_mem_eucSub.mpr hz⟩ :
        eucSub W)]
    simp
  · rw [dotProj_mulVec,
      orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
        (symm_mem_orthogonal.mpr hz)]
    simp

end Orth

/-! ## Spectral subspaces -/

section Spectral

variable {m : ℕ}

/-- The spectral subspace of `M` for eigenvalues `> θ`:
`⨆_{μ > θ} ker (M - μ I)` (the eigenspaces of `toLin' M`). -/
def specSub (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) : Submodule ℝ (Fin m → ℝ) :=
  ⨆ (μ : ℝ) (_ : θ < μ), LinearMap.ker (Matrix.toLin' (M - μ • (1 : Matrix (Fin m) (Fin m) ℝ)))

/-- The dot-orthogonal projector onto `specSub M θ`. -/
def specProj (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  dotProj (specSub M θ)

lemma mem_ker_sub_smul_iff {M : Matrix (Fin m) (Fin m) ℝ} {μ : ℝ} {v : Fin m → ℝ} :
    v ∈ LinearMap.ker (Matrix.toLin' (M - μ • (1 : Matrix (Fin m) (Fin m) ℝ))) ↔
      M *ᵥ v = μ • v := by
  rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, smul_mulVec_assoc, one_mulVec, sub_eq_zero]

lemma eigvec_mem_specSub {M : Matrix (Fin m) (Fin m) ℝ} {θ μ : ℝ} (hμ : θ < μ)
    {v : Fin m → ℝ} (hv : M *ᵥ v = μ • v) : v ∈ specSub M θ :=
  Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ (mem_ker_sub_smul_iff.mpr hv))

lemma specSub_le {M : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ} {W : Submodule ℝ (Fin m → ℝ)}
    (h : ∀ μ, θ < μ → ∀ v, M *ᵥ v = μ • v → v ∈ W) : specSub M θ ≤ W :=
  iSup₂_le fun μ hμ v hv => h μ hμ v (mem_ker_sub_smul_iff.mp hv)

lemma specSub_invariant (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    ∀ z ∈ specSub M θ, M *ᵥ z ∈ specSub M θ := by
  have : specSub M θ ≤ (specSub M θ).comap (Matrix.toLin' M) :=
    specSub_le fun μ hμ v hv => by
      rw [Submodule.mem_comap, toLin'_apply, hv]
      exact Submodule.smul_mem _ _ (eigvec_mem_specSub hμ hv)
  intro z hz
  have := this hz
  rwa [Submodule.mem_comap, toLin'_apply] at this

lemma specProj_isDotProj (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    IsDotProj (specSub M θ) (specProj M θ) := dotProj_isDotProj _

lemma specProj_transpose (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    (specProj M θ)ᵀ = specProj M θ := (specProj_isDotProj M θ).transpose_eq

lemma specProj_mul_self (M : Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    specProj M θ * specProj M θ = specProj M θ := (specProj_isDotProj M θ).mul_self

lemma specProj_mulVec_of_mem {M : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ} {z : Fin m → ℝ}
    (hz : z ∈ specSub M θ) : specProj M θ *ᵥ z = z := (specProj_isDotProj M θ).1 z hz

lemma specProj_mulVec_of_orth {M : Matrix (Fin m) (Fin m) ℝ} {θ : ℝ} {z : Fin m → ℝ}
    (hz : ∀ w ∈ specSub M θ, dot z w = 0) : specProj M θ *ᵥ z = 0 :=
  (specProj_isDotProj M θ).2 z hz

lemma continuous_rayleigh (M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun z : Fin m → ℝ => dot (M *ᵥ z) z := by
  unfold dot
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).mul
    (continuous_apply i)

/-- A nonzero invariant subspace of a symmetric matrix contains an eigenvector
(maximize the Rayleigh quotient on its unit sphere). -/
lemma exists_eigvec_of_invariant {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M)
    (U : Submodule ℝ (Fin m → ℝ)) (hU : ∀ z ∈ U, M *ᵥ z ∈ U) {z₀ : Fin m → ℝ}
    (hz₀ : z₀ ∈ U) (hz₀ne : z₀ ≠ 0) : ∃ v ∈ U, v ≠ 0 ∧ ∃ μ : ℝ, M *ᵥ v = μ • v := by
  set S : Set (Fin m → ℝ) := {z | z ∈ U ∧ eucNormSq z = 1} with hSdef
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact U.closed_of_finiteDimensional.inter
        (isClosed_eq continuous_eucNormSq continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have h1 := abs_apply_le_eucNorm z i
      rwa [eucNorm, hz.2, Real.sqrt_one] at h1
  -- normalized vector
  have hnorm : ∀ z : Fin m → ℝ, z ≠ 0 → eucNormSq ((eucNorm z)⁻¹ • z) = 1 ∧
      eucNormSq z * ((eucNorm z)⁻¹) ^ 2 = 1 := by
    intro z hz
    have hpos : 0 < eucNorm z := eucNorm_pos_iff.mpr hz
    have h1 : eucNormSq z * ((eucNorm z)⁻¹) ^ 2 = 1 := by
      rw [← eucNorm_sq, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
    refine ⟨?_, h1⟩
    rw [eucNormSq_smul, mul_comm]; exact h1
  have hne : S.Nonempty :=
    ⟨(eucNorm z₀)⁻¹ • z₀, U.smul_mem _ hz₀, (hnorm z₀ hz₀ne).1⟩
  obtain ⟨v, hvS, hvmax⟩ := hSc.exists_isMaxOn hne (continuous_rayleigh M).continuousOn
  set μ := dot (M *ᵥ v) v with hμ
  have hbound : ∀ z ∈ U, dot (M *ᵥ z) z ≤ μ * eucNormSq z := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · set c := (eucNorm z)⁻¹
      have hmem : c • z ∈ S := ⟨U.smul_mem _ hz, (hnorm z hz0).1⟩
      have hq : dot (M *ᵥ (c • z)) (c • z) = c ^ 2 * dot (M *ᵥ z) z := by
        rw [mulVec_smul, dot_smul_left, dot_smul_right]; ring
      have h1 : dot (M *ᵥ (c • z)) (c • z) ≤ μ := hvmax hmem
      have h2 := (hnorm z hz0).2
      calc dot (M *ᵥ z) z = (eucNormSq z * c ^ 2) * dot (M *ᵥ z) z := by rw [h2, one_mul]
        _ = eucNormSq z * dot (M *ᵥ (c • z)) (c • z) := by rw [hq]; ring
        _ ≤ eucNormSq z * μ := mul_le_mul_of_nonneg_left h1 (eucNormSq_nonneg z)
        _ = μ * eucNormSq z := by ring
  have hB : ∀ u ∈ U, dot (M *ᵥ v) u - μ * dot v u = 0 := by
    intro u hu
    set B := dot (M *ᵥ v) u - μ * dot v u
    set C := dot (M *ᵥ u) u - μ * eucNormSq u
    have hsym : dot (M *ᵥ u) v = dot (M *ᵥ v) u := by
      rw [dot_mulVec_symm hM, dot_comm]
    have hall : ∀ t : ℝ, 2 * t * B + t ^ 2 * C ≤ 0 := by
      intro t
      have h := hbound (v + t • u) (U.add_mem hvS.1 (U.smul_mem t hu))
      rw [mulVec_add, mulVec_smul, dot_add_left, dot_add_right, dot_add_right,
        dot_smul_left, dot_smul_right, dot_smul_right, dot_smul_left, hsym, eucNormSq_add,
        eucNormSq_smul, dot_smul_right, hvS.2, ← hμ] at h
      simp only [B, C]
      nlinarith [h]
    set s : ℝ := 1 / (|C| + 1)
    have hs : 0 < s := by positivity
    have hsC : s * |C| ≤ 1 := by
      rw [show s * |C| = |C| / (|C| + 1) by ring]
      rw [div_le_one (by positivity)]; linarith
    have h1 := hall (B * s)
    have h2 : 2 * (B * s) * B + (B * s) ^ 2 * C = s * B ^ 2 * (2 + s * C) := by ring
    have h3 : 1 ≤ 2 + s * C := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le C) hs.le
      linarith
    have h4 : s * B ^ 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.le (sq_nonneg B))
      linarith
    have h5 : B ^ 2 ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_pos hs hcon]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h5 (sq_nonneg B))
  refine ⟨v, hvS.1, ?_, μ, ?_⟩
  · intro hv0
    have := hvS.2
    rw [hv0, eucNormSq_zero] at this
    exact zero_ne_one this
  · have hw : M *ᵥ v - μ • v ∈ U := U.sub_mem (hU v hvS.1) (U.smul_mem μ hvS.1)
    have h1 := hB _ hw
    have h2 : dot (M *ᵥ v - μ • v) (M *ᵥ v - μ • v) = 0 := by
      rw [dot_sub_left, dot_smul_left]; exact h1
    exact sub_eq_zero.mp (eq_zero_of_dot_self h2)

/-- **Theorem 1.** Intrinsic identification of the spectral subspace. -/
theorem specSub_eq_of_invariant {M : Matrix (Fin m) (Fin m) ℝ} (hM : Mᵀ = M)
    (W : Submodule ℝ (Fin m → ℝ)) (hW : ∀ z ∈ W, M *ᵥ z ∈ W) {a b θ : ℝ}
    (hbθ : b < θ) (hθa : θ < a)
    (ha : ∀ z ∈ W, a * eucNormSq z ≤ dot (M *ᵥ z) z)
    (hb : ∀ z, (∀ w ∈ W, dot z w = 0) → dot (M *ᵥ z) z ≤ b * eucNormSq z) :
    specSub M θ = W := by
  have hle : specSub M θ ≤ W := by
    apply specSub_le
    intro μ hμ v hv
    obtain ⟨w, hw, w', hw', rfl⟩ := exists_decomp W v
    have hMw := hW w hw
    have hMw' := dotOrth_invariant hM hW w' hw'
    have hx : μ • w - M *ᵥ w = M *ᵥ w' - μ • w' := by
      rw [mulVec_add, smul_add] at hv
      rw [sub_eq_sub_iff_add_eq_add, ← hv]; abel
    have h0 : M *ᵥ w' - μ • w' = 0 := by
      apply eq_zero_of_mem_of_mem_dotOrth (W := W)
      · rw [← hx]; exact W.sub_mem (W.smul_mem μ hw) hMw
      · exact (dotOrth W).sub_mem hMw' ((dotOrth W).smul_mem μ hw')
    have heig : M *ᵥ w' = μ • w' := sub_eq_zero.mp h0
    have h1 := hb w' hw'
    rw [heig, dot_smul_left, ← eucNormSq_eq_dot] at h1
    have hbμ : b < μ := hbθ.trans hμ
    have h2 : eucNormSq w' = 0 :=
      le_antisymm (by nlinarith [eucNormSq_nonneg w']) (eucNormSq_nonneg w')
    rw [eucNormSq_eq_zero.mp h2, add_zero]; exact hw
  have hge : W ≤ specSub M θ := by
    intro z hz
    obtain ⟨s, hs, s', hs', hzs⟩ := exists_decomp (specSub M θ) z
    have hs'W : s' ∈ W := by
      have : s' = z - s := by rw [hzs]; abel
      rw [this]; exact W.sub_mem hz (hle hs)
    have hs'0 : s' = 0 := by
      by_contra hne
      set U := W ⊓ dotOrth (specSub M θ)
      have hU : ∀ z ∈ U, M *ᵥ z ∈ U := fun z hz =>
        Submodule.mem_inf.mpr ⟨hW z (Submodule.mem_inf.mp hz).1,
          dotOrth_invariant hM (specSub_invariant M θ) z (Submodule.mem_inf.mp hz).2⟩
      obtain ⟨v, hvU, hv0, μ, hv⟩ :=
        exists_eigvec_of_invariant hM U hU (Submodule.mem_inf.mpr ⟨hs'W, hs'⟩) hne
      have hvU' := Submodule.mem_inf.mp hvU
      have hvpos : 0 < eucNormSq v := by
        rcases (eucNormSq_nonneg v).eq_or_lt with h | h
        · exact absurd (eucNormSq_eq_zero.mp h.symm) hv0
        · exact h
      have h1 := ha v hvU'.1
      rw [hv, dot_smul_left, ← eucNormSq_eq_dot] at h1
      have hμ : θ < μ := lt_of_lt_of_le hθa (le_of_mul_le_mul_right h1 hvpos)
      exact hv0 (eq_zero_of_mem_of_mem_dotOrth (eigvec_mem_specSub hμ hv) hvU'.2)
    rw [hzs, hs'0, add_zero]; exact hs
  exact le_antisymm hle hge

end Spectral

/-! ## The explicit graph projector -/

section GraphProj

variable {k n : ℕ}

/-- `z ↦ ePart z` as a linear map. -/
def ePartLin : (Fin (k + n) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd n)

/-- `z ↦ fPart z` as a linear map. -/
def fPartLin : (Fin (k + n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd k)

/-- The linear map `(xE, xF) ↦ (T u, u)`, `u = (1 + TᵀT)⁻¹ (xF + Tᵀ xE)`. -/
def graphProjLin (T : Matrix (Fin k) (Fin n) ℝ) :
    (Fin (k + n) → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) :=
  graphLin T ∘ₗ Matrix.toLin' (1 + Tᵀ * T)⁻¹ ∘ₗ (fPartLin + Matrix.toLin' Tᵀ ∘ₗ ePartLin)

/-- The explicit orthogonal projector onto `graphSub T`. -/
def graphProj (T : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  LinearMap.toMatrix' (graphProjLin T)

lemma graphProj_mulVec (T : Matrix (Fin k) (Fin n) ℝ) (z : Fin (k + n) → ℝ) :
    graphProj T *ᵥ z = graphVec T ((1 + Tᵀ * T)⁻¹ *ᵥ (fPart z + Tᵀ *ᵥ ePart z)) := by
  rw [graphProj, toMatrix'_mulVec]
  simp only [graphProjLin, LinearMap.comp_apply, LinearMap.add_apply, toLin'_apply]
  rfl

lemma graphProj_mulVec_append (T : Matrix (Fin k) (Fin n) ℝ) (xE : Fin k → ℝ)
    (xF : Fin n → ℝ) :
    graphProj T *ᵥ Fin.append xE xF =
      graphVec T ((1 + Tᵀ * T)⁻¹ *ᵥ (xF + Tᵀ *ᵥ xE)) := by
  rw [graphProj_mulVec, ePart_append, fPart_append]

lemma gram_coercive (T : Matrix (Fin k) (Fin n) ℝ) (f : Fin n → ℝ) :
    1 * eucNormSq f ≤ dot ((1 + Tᵀ * T) *ᵥ f) f := by
  rw [add_mulVec, one_mulVec, ← mulVec_mulVec, dot_add_left, dot_mulVec_left Tᵀ (T *ᵥ f) f,
    transpose_transpose, ← eucNormSq_eq_dot, ← eucNormSq_eq_dot]
  linarith [eucNormSq_nonneg (T *ᵥ f)]

lemma gram_mulVec (T : Matrix (Fin k) (Fin n) ℝ) (f : Fin n → ℝ) :
    (1 + Tᵀ * T) *ᵥ f = f + Tᵀ *ᵥ (T *ᵥ f) := by
  rw [add_mulVec, one_mulVec, ← mulVec_mulVec]

lemma dot_graphVec (T : Matrix (Fin k) (Fin n) ℝ) (z : Fin (k + n) → ℝ) (u : Fin n → ℝ) :
    dot z (graphVec T u) = dot (Tᵀ *ᵥ ePart z + fPart z) u := by
  conv_lhs => rw [← append_parts z]
  rw [graphVec, dot_append, dot_add_left, dot_mulVec_left Tᵀ, transpose_transpose]

/-- The cograph is the dot-orthogonal complement of the graph. -/
lemma cographSub_eq_dotOrth (T : Matrix (Fin k) (Fin n) ℝ) :
    cographSub T = dotOrth (graphSub T) := by
  ext z
  constructor
  · intro hz w hw
    obtain ⟨e, rfl⟩ := mem_cographSub.mp hz
    obtain ⟨f, rfl⟩ := mem_graphSub.mp hw
    rw [dot_graphVec, cographVec, ePart_append, fPart_append, add_neg_cancel, dot_zero_left]
  · intro hz
    refine mem_cographSub.mpr ⟨ePart z, ?_⟩
    have key : Tᵀ *ᵥ ePart z + fPart z = 0 := by
      apply eq_zero_of_dot_self
      have := hz (graphVec T (Tᵀ *ᵥ ePart z + fPart z)) (mem_graphSub.mpr ⟨_, rfl⟩)
      rwa [dot_graphVec] at this
    have hf : fPart z = -(Tᵀ *ᵥ ePart z) := eq_neg_of_add_eq_zero_right key
    rw [cographVec, ← hf, append_parts]

lemma graphProj_isDotProj (T : Matrix (Fin k) (Fin n) ℝ) :
    IsDotProj (graphSub T) (graphProj T) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨f, rfl⟩ := mem_graphSub.mp hz
    rw [graphVec, graphProj_mulVec_append, ← gram_mulVec,
      coercive_inv_mulVec one_pos (gram_coercive T)]
    rfl
  · rw [← cographSub_eq_dotOrth] at hz
    obtain ⟨e, rfl⟩ := mem_cographSub.mp hz
    rw [cographVec, graphProj_mulVec_append, neg_add_cancel, mulVec_zero, graphVec_zero]

lemma graphProj_transpose (T : Matrix (Fin k) (Fin n) ℝ) : (graphProj T)ᵀ = graphProj T :=
  (graphProj_isDotProj T).transpose_eq

lemma graphProj_mul_self (T : Matrix (Fin k) (Fin n) ℝ) :
    graphProj T * graphProj T = graphProj T :=
  (graphProj_isDotProj T).mul_self

lemma graphProj_mulVec_of_mem {T : Matrix (Fin k) (Fin n) ℝ} {z : Fin (k + n) → ℝ}
    (hz : z ∈ graphSub T) : graphProj T *ᵥ z = z := (graphProj_isDotProj T).1 z hz

lemma graphProj_mulVec_of_mem_cograph {T : Matrix (Fin k) (Fin n) ℝ} {z : Fin (k + n) → ℝ}
    (hz : z ∈ cographSub T) : graphProj T *ᵥ z = 0 :=
  (graphProj_isDotProj T).2 z (by rw [← cographSub_eq_dotOrth]; exact hz)

/-- `graphProj 0` is the coordinate projection onto `F`. -/
lemma graphProj_zero (xE : Fin k → ℝ) (xF : Fin n → ℝ) :
    graphProj (0 : Matrix (Fin k) (Fin n) ℝ) *ᵥ Fin.append xE xF =
      Fin.append (0 : Fin k → ℝ) xF := by
  rw [graphProj_mulVec_append]; simp [graphVec]

/-- Uniqueness of orthogonal projectors: `specProj M θ = graphProj T`. -/
theorem specProj_eq_graphProj {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {θ : ℝ}
    {T : Matrix (Fin k) (Fin n) ℝ} (h : specSub M θ = graphSub T) :
    specProj M θ = graphProj T := by
  have h1 := specProj_isDotProj M θ
  rw [h] at h1
  exact h1.unique (graphProj_isDotProj T)

end GraphProj

/-! ## The anisotropic norm `w` -/

section Aniso

variable {k l : ℕ} (w : (Fin k → ℝ) → ℝ)

lemma w_zero (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x) : w 0 = 0 := by
  simpa using hw_smul 0 0

lemma w_neg (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x) (x : Fin k → ℝ) :
    w (-x) = w x := by
  simpa using hw_smul (-1) x

lemma w_sub_le (hw_add : ∀ x y, w (x + y) ≤ w x + w y)
    (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x) (x y : Fin k → ℝ) :
    w (x - y) ≤ w x + w y := by
  rw [sub_eq_add_neg, ← w_neg w hw_smul y]; exact hw_add _ _

lemma eucNorm_le_w {ρ : ℝ} (hρ : 0 < ρ) (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x)
    (x : Fin k → ℝ) : eucNorm x ≤ w x / (2 * ρ) := by
  rw [le_div_iff₀ (by positivity)]; linarith [hw_lo x]

lemma eucNorm_of_w_bound {ρ : ℝ} (hρ : 0 < ρ) (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x)
    {X : Matrix (Fin k) (Fin l) ℝ} {c : ℝ} (h : ∀ f, w (X *ᵥ f) ≤ c * eucNorm f)
    (f : Fin l → ℝ) : eucNorm (X *ᵥ f) ≤ c / (2 * ρ) * eucNorm f := by
  have h1 := hw_lo (X *ᵥ f)
  have h2 := h f
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end Aniso

/-! ## Theorem 2: existence of the Riccati graph -/

section Riccati

variable {k n : ℕ}

/-- The Riccati fixed-point map `Φ T = (M_EF + M_EE T - T M_FE T) M_FF⁻¹`. -/
def riccatiMap (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (T : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  (blkEF M + blkEE M * T - T * blkFE M * T) * (blkFF M)⁻¹

lemma riccatiMap_mulVec (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (T : Matrix (Fin k) (Fin n) ℝ) (g : Fin n → ℝ) :
    riccatiMap M T *ᵥ g =
      blkEF M *ᵥ ((blkFF M)⁻¹ *ᵥ g) + blkEE M *ᵥ (T *ᵥ ((blkFF M)⁻¹ *ᵥ g)) -
        T *ᵥ (blkFE M *ᵥ (T *ᵥ ((blkFF M)⁻¹ *ᵥ g))) := by
  simp only [riccatiMap, ← mulVec_mulVec, add_mulVec, sub_mulVec]

lemma riccatiMap_bound (w : (Fin k → ℝ) → ℝ) (hw_add : ∀ x y, w (x + y) ≤ w x + w y)
    (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {α βw ε γ r : ℝ}
    (hβ : 0 ≤ βw) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hD : ∀ g, α * eucNorm ((blkFF M)⁻¹ *ᵥ g) ≤ eucNorm g)
    (hEE : ∀ v, w (blkEE M *ᵥ v) ≤ βw * w v)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ γ * w v)
    (hsum : ε + βw * r + γ * r * r ≤ α * r)
    {T : Matrix (Fin k) (Fin n) ℝ} (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f) (g : Fin n → ℝ) :
    w (riccatiMap M T *ᵥ g) ≤ r * eucNorm g := by
  rw [riccatiMap_mulVec]
  set f := (blkFF M)⁻¹ *ᵥ g
  have h1 := hEF f
  have h2 : w (blkEE M *ᵥ (T *ᵥ f)) ≤ βw * (r * eucNorm f) :=
    (hEE _).trans (mul_le_mul_of_nonneg_left (hT f) hβ)
  have h3 : w (T *ᵥ (blkFE M *ᵥ (T *ᵥ f))) ≤ r * (γ * (r * eucNorm f)) :=
    (hT _).trans (mul_le_mul_of_nonneg_left
      ((hFE _).trans (mul_le_mul_of_nonneg_left (hT f) hγ)) hr)
  have h4 := w_sub_le w hw_add hw_smul (blkEF M *ᵥ f + blkEE M *ᵥ (T *ᵥ f))
    (T *ᵥ (blkFE M *ᵥ (T *ᵥ f)))
  have h5 := hw_add (blkEF M *ᵥ f) (blkEE M *ᵥ (T *ᵥ f))
  have h6 : (ε + βw * r + γ * r * r) * eucNorm f ≤ (α * r) * eucNorm f :=
    mul_le_mul_of_nonneg_right hsum (eucNorm_nonneg f)
  have h7 : r * (α * eucNorm f) ≤ r * eucNorm g := mul_le_mul_of_nonneg_left (hD g) hr
  linarith

lemma riccatiMap_contract (w : (Fin k → ℝ) → ℝ) (hw_add : ∀ x y, w (x + y) ≤ w x + w y)
    (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {α βw γ r : ℝ}
    (hβ : 0 ≤ βw) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hD : ∀ g, α * eucNorm ((blkFF M)⁻¹ *ᵥ g) ≤ eucNorm g)
    (hEE : ∀ v, w (blkEE M *ᵥ v) ≤ βw * w v)
    (hFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ γ * w v)
    (hcontr : βw + 2 * γ * r ≤ α / 2)
    {T T' : Matrix (Fin k) (Fin n) ℝ} (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f)
    (hT' : ∀ f, w (T' *ᵥ f) ≤ r * eucNorm f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hX : ∀ f, w ((T - T') *ᵥ f) ≤ δ * eucNorm f) (g : Fin n → ℝ) :
    w ((riccatiMap M T - riccatiMap M T') *ᵥ g) ≤ δ / 2 * eucNorm g := by
  rw [sub_mulVec, riccatiMap_mulVec, riccatiMap_mulVec]
  set f := (blkFF M)⁻¹ *ᵥ g
  have hid : (blkEF M *ᵥ f + blkEE M *ᵥ (T *ᵥ f) - T *ᵥ (blkFE M *ᵥ (T *ᵥ f))) -
      (blkEF M *ᵥ f + blkEE M *ᵥ (T' *ᵥ f) - T' *ᵥ (blkFE M *ᵥ (T' *ᵥ f))) =
      blkEE M *ᵥ ((T - T') *ᵥ f) - (T - T') *ᵥ (blkFE M *ᵥ (T *ᵥ f)) -
        T' *ᵥ (blkFE M *ᵥ ((T - T') *ᵥ f)) := by
    simp only [sub_mulVec, mulVec_sub]; abel
  rw [hid]
  have h1 : w (blkEE M *ᵥ ((T - T') *ᵥ f)) ≤ βw * (δ * eucNorm f) :=
    (hEE _).trans (mul_le_mul_of_nonneg_left (hX f) hβ)
  have h2 : w ((T - T') *ᵥ (blkFE M *ᵥ (T *ᵥ f))) ≤ δ * (γ * (r * eucNorm f)) :=
    (hX _).trans (mul_le_mul_of_nonneg_left
      ((hFE _).trans (mul_le_mul_of_nonneg_left (hT f) hγ)) hδ)
  have h3 : w (T' *ᵥ (blkFE M *ᵥ ((T - T') *ᵥ f))) ≤ r * (γ * (δ * eucNorm f)) :=
    (hT' _).trans (mul_le_mul_of_nonneg_left
      ((hFE _).trans (mul_le_mul_of_nonneg_left (hX f) hγ)) hr)
  have h4 := w_sub_le w hw_add hw_smul
    (blkEE M *ᵥ ((T - T') *ᵥ f) - (T - T') *ᵥ (blkFE M *ᵥ (T *ᵥ f)))
    (T' *ᵥ (blkFE M *ᵥ ((T - T') *ᵥ f)))
  have h5 := w_sub_le w hw_add hw_smul (blkEE M *ᵥ ((T - T') *ᵥ f))
    ((T - T') *ᵥ (blkFE M *ᵥ (T *ᵥ f)))
  have h6 : δ * (βw + 2 * γ * r) * eucNorm f ≤ δ * (α / 2) * eucNorm f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcontr hδ) (eucNorm_nonneg f)
  have h7 : δ / 2 * (α * eucNorm f) ≤ δ / 2 * eucNorm g :=
    mul_le_mul_of_nonneg_left (hD g) (by positivity)
  linarith

/-- **Theorem 2.** Existence of a small Riccati graph (contraction iteration). -/
theorem exists_riccati_graph (w : (Fin k → ℝ) → ℝ) {ρ Wmax : ℝ} (hρ : 0 < ρ)
    (hw_add : ∀ x y, w (x + y) ≤ w x + w y) (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x) (hw_hi : ∀ x, w x ≤ Wmax * eucNorm x)
    (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) {α βw ε γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ βw) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hFF : ∀ f, α * eucNormSq f ≤ dot (blkFF M *ᵥ f) f)
    (hEE : ∀ v, w (blkEE M *ᵥ v) ≤ βw * w v)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ γ * w v)
    (hsmall1 : βw ≤ α / 4) (hsmall2 : γ * (2 * ε / α) ≤ α / 8) :
    ∃ T : Matrix (Fin k) (Fin n) ℝ, (∀ f, w (T *ᵥ f) ≤ (2 * ε / α) * eucNorm f) ∧
      blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T) := by
  set r := 2 * ε / α with hr_def
  have hr : 0 ≤ r := by positivity
  have hαr : α * r = 2 * ε := by rw [hr_def]; field_simp
  have hD := coercive_inv_norm hα hFF
  have hsum : ε + βw * r + γ * r * r ≤ α * r := by
    have e1 := mul_le_mul_of_nonneg_right hsmall1 hr
    have e2 := mul_le_mul_of_nonneg_right hsmall2 hr
    have e3 : α / 4 * r = ε / 2 := by linarith
    have e4 : α / 8 * r = ε / 4 := by linarith
    linarith
  have hcontr : βw + 2 * γ * r ≤ α / 2 := by linarith
  let S : ℕ → Matrix (Fin k) (Fin n) ℝ := fun j =>
    Nat.rec (motive := fun _ => Matrix (Fin k) (Fin n) ℝ) 0 (fun _ T => riccatiMap M T) j
  have hSs : ∀ j, S (j + 1) = riccatiMap M (S j) := fun j => rfl
  have hSb : ∀ j f, w (S j *ᵥ f) ≤ r * eucNorm f := by
    intro j
    induction j with
    | zero =>
      intro f
      show w ((0 : Matrix (Fin k) (Fin n) ℝ) *ᵥ f) ≤ r * eucNorm f
      rw [zero_mulVec, w_zero w hw_smul]
      exact mul_nonneg hr (eucNorm_nonneg f)
    | succ j ih =>
      intro f
      rw [hSs]
      exact riccatiMap_bound w hw_add hw_smul M hβ hγ hr hD hEE hEF hFE hsum ih f
  have hSd : ∀ j f, w ((S (j + 1) - S j) *ᵥ f) ≤ r * (1 / 2) ^ j * eucNorm f := by
    intro j
    induction j with
    | zero =>
      intro f
      show w ((S 1 - 0) *ᵥ f) ≤ r * (1 / 2) ^ 0 * eucNorm f
      rw [sub_zero, pow_zero, mul_one]; exact hSb 1 f
    | succ j ih =>
      intro f
      show w ((riccatiMap M (S (j + 1)) - riccatiMap M (S j)) *ᵥ f) ≤ _
      have := riccatiMap_contract w hw_add hw_smul M hβ hγ hr hD hEE hFE hcontr
        (hSb (j + 1)) (hSb j) (by positivity) ih f
      calc _ ≤ _ := this
        _ = r * (1 / 2) ^ (j + 1) * eucNorm f := by ring
  have hentry : ∀ j a b, |S (j + 1) a b - S j a b| ≤ r / (2 * ρ) * (1 / 2) ^ j := by
    intro j a b
    have e1 : S (j + 1) a b - S j a b = ((S (j + 1) - S j) *ᵥ Pi.single b 1) a := by
      rw [mulVec_single_one]; rfl
    rw [e1]
    have h1 := abs_apply_le_eucNorm ((S (j + 1) - S j) *ᵥ Pi.single b 1) a
    have h3 := eucNorm_of_w_bound w hρ hw_lo (hSd j) (Pi.single b 1)
    have h4 : eucNorm (Pi.single b (1 : ℝ) : Fin n → ℝ) = 1 := eucNorm_stdBasis b
    rw [h4, mul_one] at h3
    calc _ ≤ _ := h1
      _ ≤ _ := h3
      _ = r / (2 * ρ) * (1 / 2) ^ j := by ring
  have hcauchy : ∀ a b, CauchySeq (fun j => S j a b) := fun a b =>
    cauchySeq_of_le_geometric (1 / 2) (r / (2 * ρ)) (by norm_num) (fun j => by
      rw [Real.dist_eq, abs_sub_comm]; exact hentry j a b)
  have hlim : ∀ a b, ∃ x, Tendsto (fun j => S j a b) atTop (𝓝 x) := fun a b =>
    cauchySeq_tendsto_of_complete (hcauchy a b)
  choose L hL using hlim
  set L' : Matrix (Fin k) (Fin n) ℝ := L
  have hSL : Tendsto S atTop (𝓝 L') := by
    rw [tendsto_pi_nhds]; intro a; rw [tendsto_pi_nhds]; intro b; exact hL a b
  have hΦc : Continuous (riccatiMap M) := by
    unfold riccatiMap; fun_prop
  have hfix : riccatiMap M L' = L' := by
    have h1 : Tendsto (fun j => riccatiMap M (S j)) atTop (𝓝 (riccatiMap M L')) :=
      (hΦc.tendsto L').comp hSL
    have h2 : Tendsto (fun j => S (j + 1)) atTop (𝓝 L') := hSL.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hdet := coercive_isUnit_det hα hFF
  refine ⟨L', fun f => ?_, ?_⟩
  · have hcont : Continuous fun X : Matrix (Fin k) (Fin n) ℝ => X *ᵥ f := by fun_prop
    have hv : Tendsto (fun j => S j *ᵥ f) atTop (𝓝 (L' *ᵥ f)) := (hcont.tendsto L').comp hSL
    have hlimit : Tendsto (fun j => r * eucNorm f + Wmax * eucNorm (L' *ᵥ f - S j *ᵥ f))
        atTop (𝓝 (r * eucNorm f + Wmax * eucNorm (L' *ᵥ f - L' *ᵥ f))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((continuous_eucNorm.tendsto _).comp (tendsto_const_nhds.sub hv)))
    rw [sub_self, eucNorm_zero, mul_zero, add_zero] at hlimit
    refine ge_of_tendsto' hlimit fun j => ?_
    have e : S j *ᵥ f + (L' *ᵥ f - S j *ᵥ f) = L' *ᵥ f := by abel
    calc w (L' *ᵥ f) = w (S j *ᵥ f + (L' *ᵥ f - S j *ᵥ f)) := by rw [e]
      _ ≤ w (S j *ᵥ f) + w (L' *ᵥ f - S j *ᵥ f) := hw_add _ _
      _ ≤ r * eucNorm f + Wmax * eucNorm (L' *ᵥ f - S j *ᵥ f) :=
          add_le_add (hSb j f) (hw_hi _)
  · have h := congrArg (fun X => X * blkFF M) hfix
    dsimp only [riccatiMap] at h
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one] at h
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← h]; abel

end Riccati

/-! ## Theorem 3: Rayleigh bounds on the graph and cograph -/

section Rayleigh

variable {k n : ℕ}

/-- Vector form of the Riccati equation. -/
lemma riccati_vec {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {T : Matrix (Fin k) (Fin n) ℝ}
    (hR : blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T)) (v : Fin n → ℝ) :
    blkEF M *ᵥ v + blkEE M *ᵥ (T *ᵥ v) =
      T *ᵥ (blkFF M *ᵥ v) + T *ᵥ (blkFE M *ᵥ (T *ᵥ v)) := by
  have h := congrArg (fun X => X *ᵥ v) hR
  simpa only [add_mulVec, mulVec_add, ← mulVec_mulVec] using h

/-- **Theorem 3 (i).** The Riccati graph is `M`-invariant. -/
theorem graph_invariant {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {T : Matrix (Fin k) (Fin n) ℝ}
    (hR : blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T)) :
    ∀ z ∈ graphSub T, M *ᵥ z ∈ graphSub T := by
  intro z hz
  obtain ⟨f, rfl⟩ := mem_graphSub.mp hz
  refine mem_graphSub.mpr ⟨blkFF M *ᵥ f + blkFE M *ᵥ (T *ᵥ f), ?_⟩
  rw [graphVec, graphVec, mulVec_append, mulVec_add, ← riccati_vec hR f,
    add_comm (blkEE M *ᵥ (T *ᵥ f)), add_comm (blkFE M *ᵥ (T *ᵥ f))]

/-- `dot (M z) z` on the graph vector `(T f, f)` for symmetric `M`. -/
lemma rayleigh_graphVec {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M)
    (T : Matrix (Fin k) (Fin n) ℝ) (f : Fin n → ℝ) :
    dot (M *ᵥ graphVec T f) (graphVec T f) =
      dot (blkEE M *ᵥ (T *ᵥ f)) (T *ᵥ f) + 2 * dot (blkEF M *ᵥ f) (T *ᵥ f) +
        dot (blkFF M *ᵥ f) f := by
  rw [graphVec, mulVec_append, dot_append, dot_add_left, dot_add_left,
    blkFE_eq_transpose hM, dot_mulVec_left (blkEF M)ᵀ, transpose_transpose,
    dot_comm (T *ᵥ f) (blkEF M *ᵥ f)]
  ring

/-- `dot (M z) z` on the cograph vector `(e, -Tᵀ e)` for symmetric `M`. -/
lemma rayleigh_cographVec {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M)
    (T : Matrix (Fin k) (Fin n) ℝ) (e : Fin k → ℝ) :
    dot (M *ᵥ cographVec T e) (cographVec T e) =
      dot (blkEE M *ᵥ e) e - 2 * dot (blkEF M *ᵥ (Tᵀ *ᵥ e)) e +
        dot (blkFF M *ᵥ (Tᵀ *ᵥ e)) (Tᵀ *ᵥ e) := by
  rw [cographVec, mulVec_append, dot_append, dot_add_left, dot_add_left, mulVec_neg,
    mulVec_neg, dot_neg_left, dot_neg_right, dot_neg_right, dot_neg_left,
    blkFE_eq_transpose hM, dot_mulVec_left (blkEF M)ᵀ e, transpose_transpose,
    dot_comm e (blkEF M *ᵥ (Tᵀ *ᵥ e))]
  ring

/-- **Theorem 3 (ii).** Rayleigh lower bound on `graph(T)`. -/
theorem graph_rayleigh_lower (w : (Fin k → ℝ) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x)
    {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M) (T : Matrix (Fin k) (Fin n) ℝ)
    {α ε β2 r : ℝ} (hε : 0 ≤ ε) (hβ2 : 0 ≤ β2)
    (hFF : ∀ f, α * eucNormSq f ≤ dot (blkFF M *ᵥ f) f)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hEE2 : ∀ v, |dot (blkEE M *ᵥ v) v| ≤ β2 * eucNormSq v)
    (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f)
    (hN : 0 ≤ α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2)) :
    ∀ z ∈ graphSub T,
      (α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2)) / (1 + r ^ 2 / (4 * ρ ^ 2)) *
        eucNormSq z ≤ dot (M *ᵥ z) z := by
  intro z hz
  obtain ⟨f, rfl⟩ := mem_graphSub.mp hz
  rw [rayleigh_graphVec hM]
  set N := α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2) with hNdef
  set q := r ^ 2 / (4 * ρ ^ 2) with hqdef
  have hq : 0 ≤ q := by positivity
  set aN := eucNorm f
  set tN := eucNorm (T *ᵥ f)
  set AN := eucNorm (blkEF M *ᵥ f)
  have haN : 0 ≤ aN := eucNorm_nonneg _
  have htN : 0 ≤ tN := eucNorm_nonneg _
  have hAN : 0 ≤ AN := eucNorm_nonneg _
  have ht : tN ≤ r / (2 * ρ) * aN := eucNorm_of_w_bound w hρ hw_lo hT f
  have hA : AN ≤ ε / (2 * ρ) * aN := eucNorm_of_w_bound w hρ hw_lo hEF f
  have htsq : tN ^ 2 ≤ q * aN ^ 2 := by
    have := pow_le_pow_left₀ htN ht 2
    calc tN ^ 2 ≤ (r / (2 * ρ) * aN) ^ 2 := this
      _ = q * aN ^ 2 := by rw [hqdef]; field_simp; ring
  have hAt : AN * tN ≤ ε * r / (4 * ρ ^ 2) * aN ^ 2 := by
    calc AN * tN ≤ (ε / (2 * ρ) * aN) * (r / (2 * ρ) * aN) :=
          mul_le_mul hA ht htN (by positivity)
      _ = ε * r / (4 * ρ ^ 2) * aN ^ 2 := by field_simp; ring
  have hcross : -(AN * tN) ≤ dot (blkEF M *ᵥ f) (T *ᵥ f) :=
    neg_le_of_abs_le (abs_dot_le_eucNorm_mul _ _)
  have hEEv : -(β2 * tN ^ 2) ≤ dot (blkEE M *ᵥ (T *ᵥ f)) (T *ᵥ f) := by
    have := neg_le_of_abs_le (hEE2 (T *ᵥ f))
    rwa [← eucNorm_sq] at this
  have hFFv : α * aN ^ 2 ≤ dot (blkFF M *ᵥ f) f := by
    rw [eucNorm_sq]; exact hFF f
  have hβt : β2 * tN ^ 2 ≤ β2 * (q * aN ^ 2) := mul_le_mul_of_nonneg_left htsq hβ2
  have hsumN : N * aN ^ 2 ≤ dot (blkEE M *ᵥ (T *ᵥ f)) (T *ᵥ f) +
      2 * dot (blkEF M *ᵥ f) (T *ᵥ f) + dot (blkFF M *ᵥ f) f := by
    have e1 : ε * r / (2 * ρ ^ 2) = 2 * (ε * r / (4 * ρ ^ 2)) := by ring
    have e2 : β2 * r ^ 2 / (4 * ρ ^ 2) * aN ^ 2 = β2 * (q * aN ^ 2) := by rw [hqdef]; ring
    rw [hNdef, e1]
    linarith
  have hz2 : eucNormSq (graphVec T f) ≤ (1 + q) * aN ^ 2 := by
    rw [graphVec, eucNormSq_append, ← eucNorm_sq, ← eucNorm_sq]
    linarith
  calc N / (1 + q) * eucNormSq (graphVec T f) ≤ N / (1 + q) * ((1 + q) * aN ^ 2) :=
        mul_le_mul_of_nonneg_left hz2 (div_nonneg hN (by positivity))
    _ = N * aN ^ 2 := by field_simp; ring
    _ ≤ _ := hsumN

/-- **Theorem 3 (iii).** Rayleigh upper bound on `cograph(T)`. -/
theorem cograph_rayleigh_upper (w : (Fin k → ℝ) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x)
    {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M) (T : Matrix (Fin k) (Fin n) ℝ)
    {ε β2 r αu : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) (hβ2 : 0 ≤ β2) (hαu : 0 ≤ αu)
    (hFFu : ∀ f, dot (blkFF M *ᵥ f) f ≤ αu * eucNormSq f)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hEE2 : ∀ v, |dot (blkEE M *ᵥ v) v| ≤ β2 * eucNormSq v)
    (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f) :
    ∀ z ∈ cographSub T, dot (M *ᵥ z) z ≤
      (β2 + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2)) * eucNormSq z := by
  intro z hz
  obtain ⟨e, rfl⟩ := mem_cographSub.mp hz
  rw [rayleigh_cographVec hM]
  set s := Tᵀ *ᵥ e
  set eN := eucNorm e
  set sN := eucNorm s
  set AN := eucNorm (blkEF M *ᵥ s)
  have heN : 0 ≤ eN := eucNorm_nonneg _
  have hsN : 0 ≤ sN := eucNorm_nonneg _
  have hAN : 0 ≤ AN := eucNorm_nonneg _
  have hs : sN ≤ r / (2 * ρ) * eN :=
    eucNorm_transpose_le (by positivity) (eucNorm_of_w_bound w hρ hw_lo hT) e
  have hA : AN ≤ ε / (2 * ρ) * sN := eucNorm_of_w_bound w hρ hw_lo hEF s
  have hAe : AN * eN ≤ ε * r / (4 * ρ ^ 2) * eN ^ 2 := by
    calc AN * eN ≤ (ε / (2 * ρ) * (r / (2 * ρ) * eN)) * eN :=
          mul_le_mul_of_nonneg_right (hA.trans
            (mul_le_mul_of_nonneg_left hs (by positivity))) heN
      _ = ε * r / (4 * ρ ^ 2) * eN ^ 2 := by field_simp; ring
  have hssq : sN ^ 2 ≤ r ^ 2 / (4 * ρ ^ 2) * eN ^ 2 := by
    calc sN ^ 2 ≤ (r / (2 * ρ) * eN) ^ 2 := pow_le_pow_left₀ hsN hs 2
      _ = r ^ 2 / (4 * ρ ^ 2) * eN ^ 2 := by field_simp; ring
  have hcross : dot (blkEF M *ᵥ s) e ≥ -(AN * eN) :=
    neg_le_of_abs_le (abs_dot_le_eucNorm_mul _ _)
  have hEEv : dot (blkEE M *ᵥ e) e ≤ β2 * eN ^ 2 := by
    rw [eucNorm_sq]; exact (le_abs_self _).trans (hEE2 e)
  have hFFv : dot (blkFF M *ᵥ s) s ≤ αu * (r ^ 2 / (4 * ρ ^ 2) * eN ^ 2) := by
    have := hFFu s
    rw [← eucNorm_sq] at this
    exact this.trans (mul_le_mul_of_nonneg_left hssq hαu)
  have hb0 : 0 ≤ β2 + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2) := by positivity
  have hz2 : eN ^ 2 ≤ eucNormSq (cographVec T e) := by
    rw [cographVec, eucNormSq_append, eucNormSq_neg, ← eucNorm_sq e]
    linarith [eucNormSq_nonneg s]
  have e1 : ε * r / (2 * ρ ^ 2) = 2 * (ε * r / (4 * ρ ^ 2)) := by ring
  calc dot (blkEE M *ᵥ e) e - 2 * dot (blkEF M *ᵥ s) e + dot (blkFF M *ᵥ s) s
      ≤ (β2 + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2)) * eN ^ 2 := by
        have e2 : αu * r ^ 2 / (4 * ρ ^ 2) * eN ^ 2 = αu * (r ^ 2 / (4 * ρ ^ 2) * eN ^ 2) := by
          ring
        rw [e1]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hz2 hb0

/-- **Theorem 3 (corollary).** Spectral identification of the Riccati graph. -/
theorem specSub_eq_graph (w : (Fin k → ℝ) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hw_lo : ∀ x, 2 * ρ * eucNorm x ≤ w x)
    {M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hM : Mᵀ = M) (T : Matrix (Fin k) (Fin n) ℝ)
    {α ε β2 r αu θ : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) (hβ2 : 0 ≤ β2) (hαu : 0 ≤ αu)
    (hR : blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T))
    (hFF : ∀ f, α * eucNormSq f ≤ dot (blkFF M *ᵥ f) f)
    (hFFu : ∀ f, dot (blkFF M *ᵥ f) f ≤ αu * eucNormSq f)
    (hEF : ∀ f, w (blkEF M *ᵥ f) ≤ ε * eucNorm f)
    (hEE2 : ∀ v, |dot (blkEE M *ᵥ v) v| ≤ β2 * eucNormSq v)
    (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f)
    (hθlo : β2 + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2) < θ)
    (hθhi : θ < (α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2)) /
      (1 + r ^ 2 / (4 * ρ ^ 2))) :
    specSub M θ = graphSub T ∧ specProj M θ = graphProj T := by
  have hb0 : 0 ≤ β2 + ε * r / (2 * ρ ^ 2) + αu * r ^ 2 / (4 * ρ ^ 2) := by positivity
  have hN : 0 ≤ α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2) := by
    by_contra hneg
    push_neg at hneg
    have : (α - ε * r / (2 * ρ ^ 2) - β2 * r ^ 2 / (4 * ρ ^ 2)) /
        (1 + r ^ 2 / (4 * ρ ^ 2)) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    linarith
  have hspec : specSub M θ = graphSub T := by
    refine specSub_eq_of_invariant hM (graphSub T) (graph_invariant hR) hθlo hθhi
      (graph_rayleigh_lower w hρ hw_lo hM T hε hβ2 hFF hEF hEE2 hT hN) ?_
    intro z hz
    have hz' : z ∈ cographSub T := by rw [cographSub_eq_dotOrth]; exact hz
    exact cograph_rayleigh_upper w hρ hw_lo hM T hε hr hβ2 hαu hFFu hEF hEE2 hT z hz'
  exact ⟨hspec, specProj_eq_graphProj hspec⟩

end Rayleigh

/-! ## Theorem 4: Sylvester difference bound -/

section Sylvester

variable {k n : ℕ}

/-- Exact Sylvester identity `X A₁ = R + A₂ X` (vector form), with `X = T' - T`,
`A₁ = M_FF + M_FE T'`, `A₂ = M_EE - T M_FE`, `R = Δ_EF + Δ_EE T' - T' Δ_FF - T' Δ_FE T'`. -/
lemma sylvester_vec {M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {T T' : Matrix (Fin k) (Fin n) ℝ}
    (hR : blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T))
    (hR' : blkEF M' + blkEE M' * T' = T' * (blkFF M' + blkFE M' * T')) (f : Fin n → ℝ) :
    (T' - T) *ᵥ ((blkFF M + blkFE M * T') *ᵥ f) =
      (blkEF (M' - M) *ᵥ f + blkEE (M' - M) *ᵥ (T' *ᵥ f) - T' *ᵥ (blkFF (M' - M) *ᵥ f) -
        T' *ᵥ (blkFE (M' - M) *ᵥ (T' *ᵥ f))) +
      (blkEE M *ᵥ ((T' - T) *ᵥ f) - T *ᵥ (blkFE M *ᵥ ((T' - T) *ᵥ f))) := by
  have e1 := riccati_vec hR' f
  have e2 := riccati_vec hR f
  have e1' : T' *ᵥ (blkFF M' *ᵥ f) = blkEF M' *ᵥ f + blkEE M' *ᵥ (T' *ᵥ f) -
      T' *ᵥ (blkFE M' *ᵥ (T' *ᵥ f)) := by rw [e1]; abel
  have e2' : T *ᵥ (blkFF M *ᵥ f) = blkEF M *ᵥ f + blkEE M *ᵥ (T *ᵥ f) -
      T *ᵥ (blkFE M *ᵥ (T *ᵥ f)) := by rw [e2]; abel
  rw [blkEF_sub, blkEE_sub, blkFF_sub, blkFE_sub]
  simp only [sub_mulVec, mulVec_sub, add_mulVec, mulVec_add, ← mulVec_mulVec]
  rw [e1', e2']
  abel

/-- **Theorem 4.** Perturbation bound for two Riccati graphs. -/
theorem sylvester_diff_bound (w : (Fin k → ℝ) → ℝ)
    (hw_add : ∀ x y, w (x + y) ≤ w x + w y) (hw_smul : ∀ (a : ℝ) x, w (a • x) = |a| * w x)
    {M M' : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {T T' : Matrix (Fin k) (Fin n) ℝ}
    (hR : blkEF M + blkEE M * T = T * (blkFF M + blkFE M * T))
    (hR' : blkEF M' + blkEE M' * T' = T' * (blkFF M' + blkFE M' * T'))
    {α βw γ r r' εΔ βΔ φΔ γΔ : ℝ}
    (hβ : 0 ≤ βw) (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (hεΔ : 0 ≤ εΔ) (hβΔ : 0 ≤ βΔ) (hφΔ : 0 ≤ φΔ) (hγΔ : 0 ≤ γΔ)
    (hFF : ∀ f, α * eucNormSq f ≤ dot (blkFF M *ᵥ f) f)
    (hEE : ∀ v, w (blkEE M *ᵥ v) ≤ βw * w v)
    (hFE : ∀ v, eucNorm (blkFE M *ᵥ v) ≤ γ * w v)
    (hT : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f)
    (hT' : ∀ f, w (T' *ᵥ f) ≤ r' * eucNorm f)
    (hΔEF : ∀ f, w (blkEF (M' - M) *ᵥ f) ≤ εΔ * eucNorm f)
    (hΔEE : ∀ v, w (blkEE (M' - M) *ᵥ v) ≤ βΔ * w v)
    (hΔFF : ∀ f, eucNorm (blkFF (M' - M) *ᵥ f) ≤ φΔ * eucNorm f)
    (hΔFE : ∀ v, eucNorm (blkFE (M' - M) *ᵥ v) ≤ γΔ * w v)
    (hpos : 0 < α - γ * r' - βw - r * γ) :
    ∀ f, w ((T' - T) *ᵥ f) ≤
      (εΔ + βΔ * r' + r' * φΔ + γΔ * r' ^ 2) / (α - γ * r' - βw - r * γ) * eucNorm f := by
  obtain ⟨Rn, hRn⟩ : ∃ x : ℝ, x = εΔ + βΔ * r' + r' * φΔ + γΔ * r' ^ 2 := ⟨_, rfl⟩
  obtain ⟨α₁, hα₁⟩ : ∃ x : ℝ, x = α - γ * r' := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = βw + r * γ := ⟨_, rfl⟩
  have hden : α - γ * r' - βw - r * γ = α₁ - κ := by rw [hα₁, hκ]; ring
  rw [← hRn, hden]
  rw [hden] at hpos
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hRn0 : 0 ≤ Rn := by rw [hRn]; positivity
  have hα₁0 : 0 < α₁ := by linarith
  -- coercivity of `A₁ = M_FF + M_FE T'`
  have hA₁c : ∀ f, α₁ * eucNormSq f ≤ dot ((blkFF M + blkFE M * T') *ᵥ f) f := by
    intro f
    rw [hα₁, add_mulVec, ← mulVec_mulVec, dot_add_left]
    have h1 := hFF f
    have h2 : |dot (blkFE M *ᵥ (T' *ᵥ f)) f| ≤ γ * (r' * eucNorm f) * eucNorm f :=
      (abs_dot_le_eucNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((hFE _).trans (mul_le_mul_of_nonneg_left (hT' f) hγ)) (eucNorm_nonneg f))
    have h3 := neg_le_of_abs_le h2
    rw [← eucNorm_sq] at h1 ⊢
    linarith
  -- one improvement step
  have hstep : ∀ c, 0 ≤ c → (∀ f, w ((T' - T) *ᵥ f) ≤ c * eucNorm f) →
      ∀ g, w ((T' - T) *ᵥ g) ≤ (Rn + κ * c) / α₁ * eucNorm g := by
    intro c hc hXc g
    set f := (blkFF M + blkFE M * T')⁻¹ *ᵥ g with hfdef
    have hAf : (blkFF M + blkFE M * T') *ᵥ f = g := coercive_mulVec_inv hα₁0 hA₁c g
    have hfg : α₁ * eucNorm f ≤ eucNorm g := coercive_inv_norm hα₁0 hA₁c g
    have hid : (T' - T) *ᵥ g =
        (blkEF (M' - M) *ᵥ f + blkEE (M' - M) *ᵥ (T' *ᵥ f) - T' *ᵥ (blkFF (M' - M) *ᵥ f) -
          T' *ᵥ (blkFE (M' - M) *ᵥ (T' *ᵥ f))) +
        (blkEE M *ᵥ ((T' - T) *ᵥ f) - T *ᵥ (blkFE M *ᵥ ((T' - T) *ᵥ f))) := by
      rw [← hAf]; exact sylvester_vec hR hR' f
    rw [hid]
    have h1 := hΔEF f
    have h2 : w (blkEE (M' - M) *ᵥ (T' *ᵥ f)) ≤ βΔ * (r' * eucNorm f) :=
      (hΔEE _).trans (mul_le_mul_of_nonneg_left (hT' f) hβΔ)
    have h3 : w (T' *ᵥ (blkFF (M' - M) *ᵥ f)) ≤ r' * (φΔ * eucNorm f) :=
      (hT' _).trans (mul_le_mul_of_nonneg_left (hΔFF f) hr')
    have h4 : w (T' *ᵥ (blkFE (M' - M) *ᵥ (T' *ᵥ f))) ≤ r' * (γΔ * (r' * eucNorm f)) :=
      (hT' _).trans (mul_le_mul_of_nonneg_left
        ((hΔFE _).trans (mul_le_mul_of_nonneg_left (hT' f) hγΔ)) hr')
    have h5 : w (blkEE M *ᵥ ((T' - T) *ᵥ f)) ≤ βw * (c * eucNorm f) :=
      (hEE _).trans (mul_le_mul_of_nonneg_left (hXc f) hβ)
    have h6 : w (T *ᵥ (blkFE M *ᵥ ((T' - T) *ᵥ f))) ≤ r * (γ * (c * eucNorm f)) :=
      (hT _).trans (mul_le_mul_of_nonneg_left
        ((hFE _).trans (mul_le_mul_of_nonneg_left (hXc f) hγ)) hr)
    have t1 := hw_add
      (blkEF (M' - M) *ᵥ f + blkEE (M' - M) *ᵥ (T' *ᵥ f) - T' *ᵥ (blkFF (M' - M) *ᵥ f) -
        T' *ᵥ (blkFE (M' - M) *ᵥ (T' *ᵥ f)))
      (blkEE M *ᵥ ((T' - T) *ᵥ f) - T *ᵥ (blkFE M *ᵥ ((T' - T) *ᵥ f)))
    have t2 := w_sub_le w hw_add hw_smul
      (blkEF (M' - M) *ᵥ f + blkEE (M' - M) *ᵥ (T' *ᵥ f) - T' *ᵥ (blkFF (M' - M) *ᵥ f))
      (T' *ᵥ (blkFE (M' - M) *ᵥ (T' *ᵥ f)))
    have t3 := w_sub_le w hw_add hw_smul
      (blkEF (M' - M) *ᵥ f + blkEE (M' - M) *ᵥ (T' *ᵥ f)) (T' *ᵥ (blkFF (M' - M) *ᵥ f))
    have t4 := hw_add (blkEF (M' - M) *ᵥ f) (blkEE (M' - M) *ᵥ (T' *ᵥ f))
    have t5 := w_sub_le w hw_add hw_smul (blkEE M *ᵥ ((T' - T) *ᵥ f))
      (T *ᵥ (blkFE M *ᵥ ((T' - T) *ᵥ f)))
    have hsum : (Rn + κ * c) * eucNorm f = εΔ * eucNorm f + βΔ * (r' * eucNorm f) +
        r' * (φΔ * eucNorm f) + r' * (γΔ * (r' * eucNorm f)) + βw * (c * eucNorm f) +
        r * (γ * (c * eucNorm f)) := by rw [hRn, hκ]; ring
    have h7 : (Rn + κ * c) / α₁ * (α₁ * eucNorm f) ≤ (Rn + κ * c) / α₁ * eucNorm g :=
      mul_le_mul_of_nonneg_left hfg (by positivity)
    have h8 : (Rn + κ * c) / α₁ * (α₁ * eucNorm f) = (Rn + κ * c) * eucNorm f := by
      field_simp; ring
    linarith
  -- iterate the step from the a priori bound `r + r'`
  set q := κ / α₁ with hqdef
  set K := Rn / (α₁ - κ) with hKdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hqdef, div_lt_one hα₁0]; linarith
  have hK0 : 0 ≤ K := by rw [hKdef]; exact div_nonneg hRn0 hpos.le
  have hiter : ∀ j : ℕ, ∀ g, w ((T' - T) *ᵥ g) ≤ (K + q ^ j * (r + r')) * eucNorm g := by
    intro j
    induction j with
    | zero =>
      intro g
      rw [sub_mulVec]
      have h1 := w_sub_le w hw_add hw_smul (T' *ᵥ g) (T *ᵥ g)
      have h2 := hT' g
      have h3 := hT g
      have h4 : 0 ≤ K * eucNorm g := mul_nonneg hK0 (eucNorm_nonneg g)
      rw [pow_zero]
      linarith
    | succ j ih =>
      intro g
      have hc : 0 ≤ K + q ^ j * (r + r') := by positivity
      have := hstep _ hc ih g
      have hne1 : α₁ ≠ 0 := hα₁0.ne'
      have hne2 : α₁ - κ ≠ 0 := hpos.ne'
      have heq : (Rn + κ * (K + q ^ j * (r + r'))) / α₁ = K + q ^ (j + 1) * (r + r') := by
        rw [hKdef, hqdef, pow_succ]
        field_simp
        ring
      rwa [heq] at this
  intro f
  have hlim : Tendsto (fun j : ℕ => (K + q ^ j * (r + r')) * eucNorm f) atTop
      (𝓝 ((K + 0 * (r + r')) * eucNorm f)) :=
    (tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul
      tendsto_const_nhds)).mul tendsto_const_nhds
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun j => hiter j f

end Sylvester

/-! ## Theorem 5: graph-projector difference bound -/

section ProjDiff

variable {k n : ℕ}

/-- **Theorem 5.** Difference of the two graph projectors on `(xE, xF)`. -/
theorem graphProj_diff_bound (w g : (Fin k → ℝ) → ℝ)
    (hg : ∀ a v, |dot a v| ≤ g a * w v) (hg0 : ∀ a, 0 ≤ g a)
    (T T' : Matrix (Fin k) (Fin n) ℝ) {s r xw xo : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hxw : 0 ≤ xw) (hxo : 0 ≤ xo)
    (hTs : ∀ f, eucNorm (T *ᵥ f) ≤ s * eucNorm f)
    (hT's : ∀ f, eucNorm (T' *ᵥ f) ≤ s * eucNorm f)
    (hTr : ∀ f, w (T *ᵥ f) ≤ r * eucNorm f)
    (hXw : ∀ f, w ((T' - T) *ᵥ f) ≤ xw * eucNorm f)
    (hXo : ∀ f, eucNorm ((T' - T) *ᵥ f) ≤ xo * eucNorm f)
    (xE : Fin k → ℝ) (xF : Fin n → ℝ) :
    eucNorm (graphProj T' *ᵥ Fin.append xE xF - graphProj T *ᵥ Fin.append xE xF) ≤
      (1 + s) * xw * g xE + (1 + 2 * s * (1 + s)) * xo * (eucNorm xF + r * g xE) := by
  rw [graphProj_mulVec_append, graphProj_mulVec_append]
  set u := (1 + Tᵀ * T)⁻¹ *ᵥ (xF + Tᵀ *ᵥ xE) with hu
  set u' := (1 + T'ᵀ * T')⁻¹ *ᵥ (xF + T'ᵀ *ᵥ xE) with hu'
  have e1 : (1 + T'ᵀ * T') *ᵥ u' = xF + T'ᵀ *ᵥ xE :=
    coercive_mulVec_inv one_pos (gram_coercive T') _
  have e2 : u + Tᵀ *ᵥ (T *ᵥ u) = xF + Tᵀ *ᵥ xE := by
    rw [← gram_mulVec]; exact coercive_mulVec_inv one_pos (gram_coercive T) _
  have hxF : xF = u + Tᵀ *ᵥ (T *ᵥ u) - Tᵀ *ᵥ xE := by rw [e2]; abel
  have hGd : (1 + T'ᵀ * T') *ᵥ (u' - u) = (T' - T)ᵀ *ᵥ xE -
      ((T' - T)ᵀ *ᵥ (T' *ᵥ u) + Tᵀ *ᵥ ((T' - T) *ᵥ u)) := by
    rw [mulVec_sub, e1, gram_mulVec T' u, hxF]
    simp only [transpose_sub, sub_mulVec, mulVec_sub]
    abel
  have hd : eucNorm (u' - u) ≤ xw * g xE + xo * (s * eucNorm u) + s * (xo * eucNorm u) := by
    have h1 : 1 * eucNorm (u' - u) ≤ eucNorm ((1 + T'ᵀ * T') *ᵥ (u' - u)) :=
      coercive_norm (gram_coercive T') (u' - u)
    rw [hGd] at h1
    have h2 := eucNorm_transpose_le_gauge w g hg hg0 hxw hXw xE
    have h3 : eucNorm ((T' - T)ᵀ *ᵥ (T' *ᵥ u)) ≤ xo * (s * eucNorm u) :=
      (eucNorm_transpose_le hxo hXo _).trans (mul_le_mul_of_nonneg_left (hT's u) hxo)
    have h4 : eucNorm (Tᵀ *ᵥ ((T' - T) *ᵥ u)) ≤ s * (xo * eucNorm u) :=
      (eucNorm_transpose_le hs hTs _).trans (mul_le_mul_of_nonneg_left (hXo u) hs)
    have h5 := eucNorm_sub_le ((T' - T)ᵀ *ᵥ xE)
      ((T' - T)ᵀ *ᵥ (T' *ᵥ u) + Tᵀ *ᵥ ((T' - T) *ᵥ u))
    have h6 := eucNorm_add_le ((T' - T)ᵀ *ᵥ (T' *ᵥ u)) (Tᵀ *ᵥ ((T' - T) *ᵥ u))
    linarith
  have hU : eucNorm u ≤ eucNorm xF + r * g xE := by
    have h1 : 1 * eucNorm u ≤ eucNorm (xF + Tᵀ *ᵥ xE) :=
      coercive_inv_norm one_pos (gram_coercive T) (xF + Tᵀ *ᵥ xE)
    have h2 := eucNorm_add_le xF (Tᵀ *ᵥ xE)
    have h3 := eucNorm_transpose_le_gauge w g hg hg0 hr hTr xE
    linarith
  rw [graphVec, graphVec, ← append_sub]
  have hmain := eucNorm_append_le (T' *ᵥ u' - T *ᵥ u) (u' - u)
  have hsplit : T' *ᵥ u' - T *ᵥ u = T' *ᵥ (u' - u) + (T' - T) *ᵥ u := by
    rw [mulVec_sub, sub_mulVec]; abel
  have h7 : eucNorm (T' *ᵥ u' - T *ᵥ u) ≤ s * eucNorm (u' - u) + xo * eucNorm u := by
    rw [hsplit]; exact (eucNorm_add_le _ _).trans (add_le_add (hT's _) (hXo _))
  have h8 : (1 + s) * eucNorm (u' - u) ≤
      (1 + s) * (xw * g xE + xo * (s * eucNorm u) + s * (xo * eucNorm u)) :=
    mul_le_mul_of_nonneg_left hd (by linarith)
  have h9 : (1 + 2 * s * (1 + s)) * xo * eucNorm u ≤
      (1 + 2 * s * (1 + s)) * xo * (eucNorm xF + r * g xE) :=
    mul_le_mul_of_nonneg_left hU (by positivity)
  linarith

end ProjDiff

end SpectralGraph
end DefinableSelector
