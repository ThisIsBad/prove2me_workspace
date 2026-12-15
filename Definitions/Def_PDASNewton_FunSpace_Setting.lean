import Mathlib
import Definitions.Def_PDASNewton_Local_Setting

namespace PDASNewton.FunSpace

open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal

/-- The scalar function behind the candidate slanting function `G_m` of (4.1), p. 11:
`G_m(y)(x) = gm δ (y x)`, equal to `1` if `y x > 0`, `0` if `y x < 0` and `δ` if `y x = 0`. -/
noncomputable def gm (δ : ℝ) (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then 0 else δ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Property (A) of Definition 1 for `max(0, ·) : L^q(Ω) → L^p(Ω)` at `y` with the candidate
slanting function `G_m` of (4.1), written on functions: for every `ε > 0` there is `η > 0` such
that every `h ∈ L^q` with `‖h‖_{L^q} < η` satisfies
`‖max(0, y + h) - max(0, y) - G_m(y + h) h‖_{L^p} ≤ ε ‖h‖_{L^q}`. -/
def MaxSlantingAt (μ : Measure α) (p q : ℝ≥0∞) (δ : ℝ) (y : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ h : α → ℝ, MemLp h q μ →
    eLpNorm h q μ < ENNReal.ofReal η →
    eLpNorm (fun x => max 0 (y x + h x) - max 0 (y x) - gm δ (y x + h x) * h x) p μ ≤
      ENNReal.ofReal ε * eLpNorm h q μ

/-- System (4.2), p. 12, with the max-operation pointwise a.e.:
`A y + λ = f` in `L²` and `λ - max(0, λ + c (y - ψ)) = 0` a.e. -/
def IsSolution (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f ψ : Lp ℝ 2 μ) (c : ℝ)
    (y lam : Lp ℝ 2 μ) : Prop :=
  A y + lam = f ∧ ∀ᵐ x ∂μ, lam x - max 0 (lam x + c * (y x - ψ x)) = 0

/-- One iteration (ii)–(iii) of the primal-dual active set algorithm in `L²(Ω)`, p. 12:
with `𝓐 = {x : λ(x) + c (y(x) - ψ(x)) > 0}` and `𝓘 = Ω \ 𝓐`, the next iterate satisfies
`A y' + λ' = f`, `y' = ψ` a.e. on `𝓐` and `λ' = 0` a.e. on `𝓘`. -/
def IsStep (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f ψ : Lp ℝ 2 μ) (c : ℝ)
    (y lam y' lam' : Lp ℝ 2 μ) : Prop :=
  A y' + lam' = f ∧
  (∀ᵐ x ∂μ, 0 < lam x + c * (y x - ψ x) → y' x = ψ x) ∧
  (∀ᵐ x ∂μ, lam x + c * (y x - ψ x) ≤ 0 → lam' x = 0)

/-- A run of the algorithm: every consecutive pair of iterates is related by one step.
The initial pair `(y 0, lam 0)` is free; step (iv)'s "Stop" is not modelled. -/
def IsRun (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (f ψ : Lp ℝ 2 μ) (c : ℝ)
    (y lam : ℕ → Lp ℝ 2 μ) : Prop :=
  ∀ k, IsStep A f ψ c (y k) (lam k) (y (k + 1)) (lam (k + 1))

end PDASNewton.FunSpace
