import Mathlib

namespace ScaleInvRM

/-!
# Euclidean vectors, regret and the duality gap of a bilinear zero-sum game

Zhang, Anagnostides and Sandholm, *Scale-Invariant Regret Matching and Online Learning with
Optimal Convergence*, arXiv:2510.04407v3, Section 2, problem (2), regret (3) and duality gap (4),
pp. 3–4 (PDF 5–6).

**Formalization Note.**
* Vectors of `ℝ^ι` are functions `ι → ℝ` on a finite index type `ι`. Inner products and norms are
  written out explicitly: `dot u v = ∑ᵢ uᵢ vᵢ` and `l2 v = √(∑ᵢ vᵢ²)` (the Euclidean norm `‖·‖₂`;
  Mathlib's own norm on `ι → ℝ` is the sup norm and is not used).
* Rounds are numbered `t = 1, 2, …`; a sequence is a function `ℕ → (ι → ℝ)` whose value at `0` is
  never read. Sums over rounds run over `Finset.Icc 1 T`.
* `regret X x u T = max_{x* ∈ X} ∑_{t=1}^T ⟨x* − x(t), u(t)⟩` (utility maximization, eq. (3)) is a
  real supremum over the image of `X`. Every statement using it assumes `X` nonempty and compact,
  where the image of the continuous map is nonempty, bounded and the supremum is attained.
* The bilinear game (2) is `max_{x ∈ X} min_{y ∈ Y} xᵀAy` with a real matrix `A`;
  `dualityGap X Y A x y = max_{x* ∈ X} ⟨x*, Ay⟩ − min_{y* ∈ Y} ⟨y*, Aᵀx⟩` (eq. (4)).
* In the simultaneous setup Player X observes `u_X(t) = A y(t)` and Player Y observes
  `u_Y(t) = −Aᵀ x(t)` (p. 4, PDF 6).
-/

open Finset

/-- Euclidean inner product `⟨u, v⟩ = ∑ᵢ uᵢ vᵢ`. -/
def dot {ι : Type} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ i, u i * v i

/-- Euclidean norm `‖v‖₂ = √(∑ᵢ vᵢ²)`. -/
noncomputable def l2 {ι : Type} [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- The regret (3) of a learner over the strategy set `X` that played `x(1), …, x(T)` against the
utilities `u(1), …, u(T)`: `max_{x* ∈ X} ∑_{t=1}^T ⟨x* − x(t), u(t)⟩`. -/
noncomputable def regret {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (x u : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  sSup ((fun xs : ι → ℝ => ∑ t ∈ Icc 1 T, dot (xs - x t) (u t)) '' X)

/-- The average `x̄(T) = (1/T) ∑_{t=1}^T x(t)` of the first `T` rounds. -/
noncomputable def avgIterate {ι : Type} [Fintype ι] (x : ℕ → ι → ℝ) (T : ℕ) : ι → ℝ :=
  ((T : ℝ)⁻¹) • ∑ t ∈ Icc 1 T, x t

/-- The duality gap (4) of `(x, y)` in the zero-sum game `max_{x ∈ X} min_{y ∈ Y} xᵀAy`:
`max_{x* ∈ X} ⟨x*, Ay⟩ − min_{y* ∈ Y} ⟨y*, Aᵀx⟩`. -/
noncomputable def dualityGap {m n : Type} [Fintype m] [Fintype n] (X : Set (m → ℝ))
    (Y : Set (n → ℝ)) (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) : ℝ :=
  sSup ((fun xs : m → ℝ => dot xs (A.mulVec y)) '' X) -
    sInf ((fun ys : n → ℝ => dot ys (A.transpose.mulVec x)) '' Y)

end ScaleInvRM
