import Mathlib

open MeasureTheory

namespace GloriaOtto.Variance

/-- A lattice site `x ∈ ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The canonical basis vector `e_i` of `ℤ^d`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

/-- An edge `[z, z + e_i]` of `ℤ^d`, encoded by the pair `(z, i)`; each unordered
nearest-neighbour edge is listed exactly once. -/
abbrev Edge (d : ℕ) := Site d × Fin d

/-- Membership in `A_{αβ}` (Definition 2.1): every edge conductivity lies in `[α, β]`.
The coefficient field `a : Edge d → ℝ` stores `a (z, i) = a(z, z + e_i) = a(z + e_i, z)`. -/
def InA {d : ℕ} (α β : ℝ) (a : Edge d → ℝ) : Prop :=
  ∀ e, a e ∈ Set.Icc α β

/-- Euclidean norm `|x|` of a lattice point. -/
noncomputable def latNorm {d : ℕ} (x : Site d) : ℝ :=
  Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)

/-- Squared Euclidean norm `|v|²` of a vector of `ℝ^d`. -/
def sqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  ∑ i, v i ^ 2

/-- Forward discrete gradient: `∇_i u(x) = u(x + e_i) - u(x)` (Definition 2.2). -/
def grad {d : ℕ} (u : Site d → ℝ) (x : Site d) (i : Fin d) : ℝ :=
  u (x + unit i) - u x

/-- Backward discrete gradient: `∇*_i u(x) = u(x) - u(x - e_i)` (Definition 2.2). -/
def gradStar {d : ℕ} (u : Site d → ℝ) (x : Site d) (i : Fin d) : ℝ :=
  u x - u (x - unit i)

/-- Backward discrete divergence of a vector field:
`∇*·g(x) = ∑_i (g_i(x) - g_i(x - e_i))`. -/
def divStar {d : ℕ} (g : Site d → Fin d → ℝ) (x : Site d) : ℝ :=
  ∑ i, (g x i - g (x - unit i) i)

/-- The flux `A(x)(∇u(x) + ξ)`, with `A(x) = diag[a(x, x+e_1), …, a(x, x+e_d)]`. -/
def flux {d : ℕ} (a : Edge d → ℝ) (u : Site d → ℝ) (ξ : Fin d → ℝ)
    (x : Site d) (i : Fin d) : ℝ :=
  a (x, i) * (grad u x i + ξ i)

/-- `u` is a bounded solution of the approximate corrector equation (2.3):
`T⁻¹ u(x) - ∇*·A(x)(∇u(x) + ξ) = 0` for all `x ∈ ℤ^d`. -/
def IsApproxCorrector {d : ℕ} (a : Edge d → ℝ) (T : ℝ) (ξ : Fin d → ℝ)
    (u : Site d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ ∀ x, T⁻¹ * u x - divStar (flux a u ξ) x = 0

open scoped Classical in
/-- The approximate corrector `φ_T(·; a)` in direction `ξ`: the unique bounded solution of
(2.3) when it exists and is unique (the case `a ∈ A_{αβ}`, `T > 0`), and `0` otherwise. -/
noncomputable def phiT {d : ℕ} (a : Edge d → ℝ) (T : ℝ) (ξ : Fin d → ℝ) : Site d → ℝ :=
  if h : ∃! u, IsApproxCorrector a T ξ u then h.exists.choose else 0

/-- `g = G_T(·, y; a)` solves the weak Green's-function equation (2.11) in `ℓ²(ℤ^d)`:
`∑_x T⁻¹ g(x) v(x) + ∑_x ∇v(x)·A(x)∇g(x) = v(y)` for every `v ∈ ℓ²(ℤ^d)`. -/
def IsGreen {d : ℕ} (a : Edge d → ℝ) (T : ℝ) (y : Site d) (g : Site d → ℝ) : Prop :=
  Summable (fun x => g x ^ 2) ∧
    ∀ v : Site d → ℝ, Summable (fun x => v x ^ 2) →
      ∑' x, T⁻¹ * g x * v x + ∑' x, ∑ i, grad v x i * a (x, i) * grad g x i = v y

open scoped Classical in
/-- The Green's function `G_T(x, y; a)` of Definition 2.7: the value at `x` of the unique
`ℓ²` solution of (2.11) with pole `y` (and `0` if there is no unique solution). -/
noncomputable def greenT {d : ℕ} (a : Edge d → ℝ) (T : ℝ) (x y : Site d) : ℝ :=
  if h : ∃! g, IsGreen a T y g then h.exists.choose x else 0

/-- The i.i.d. law of the conductivities (Definition 2.4): the product over all edges of a
single law `ν` on `ℝ`. -/
noncomputable def law (d : ℕ) (ν : Measure ℝ) : Measure (Edge d → ℝ) :=
  Measure.infinitePi (fun _ : Edge d => ν)

/-- The averaging mask of (3.15), with the implicit constant of `|∇η_L| ≲ L^{-d-1}` made
explicit as `Cη`: `0 ≤ η ≤ 1`, `supp η ⊂ (-L, L)^d`, `∑_x η(x) = 1`, and every
forward difference of `η` is at most `Cη L^{-d-1}` in absolute value. -/
def IsMask {d : ℕ} (L Cη : ℝ) (η : Site d → ℝ) : Prop :=
  (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    (∀ x, η x ≠ 0 → ∀ i, |((x i : ℤ) : ℝ)| < L) ∧
    ∑' x, η x = 1 ∧
    ∀ x i, |η (x + unit i) - η x| ≤ Cη * L ^ (-(d : ℝ) - 1)

/-- The averaged energy density
`ξ·A_{L,T}ξ = ∑_x (T⁻¹ φ_T(x)² + (∇φ_T(x) + ξ)·A(x)(∇φ_T(x) + ξ)) η(x)`. -/
noncomputable def energyAvg {d : ℕ} (a : Edge d → ℝ) (T : ℝ) (ξ : Fin d → ℝ)
    (η : Site d → ℝ) : ℝ :=
  ∑' x, (T⁻¹ * phiT a T ξ x ^ 2 + ∑ i, a (x, i) * (grad (phiT a T ξ) x i + ξ i) ^ 2) * η x

/-- The average of `f` over the lattice ball `{x ∈ ℤ^d : |x - y| ≤ R}`. -/
noncomputable def ballAvg {d : ℕ} (f : Site d → ℝ) (y : Site d) (R : ℝ) : ℝ :=
  (∑' x, {x : Site d | latNorm (x - y) ≤ R}.indicator f x) /
    (Nat.card {x : Site d // latNorm (x - y) ≤ R} : ℝ)

end GloriaOtto.Variance
