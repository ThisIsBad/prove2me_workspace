import Mathlib

/-!
R. G. Novikov, *Phaseless inverse scattering in the one-dimensional case*, arXiv:1503.02159v1 (2015):
the potentials of eq. (1.2)-(1.3), the scattering solution `ψ⁺` and the coefficients
`s₂₁`, `s₂₂` of eqs. (1.1), (1.4), the function `a` of eq. (2.2), and the phaseless scattering
data `S₁`, `S₂`, `S₃` of eqs. (1.10)-(1.12).
-/

open MeasureTheory Filter Topology

noncomputable section

namespace Arxiv1503_02159

/-- Eq. (1.2)-(1.3), Section 1, p. 1: the potential `v` is real-valued, lies in
`L¹₁(ℝ) = {u ∈ L¹(ℝ) : ∫ (1 + |x|) |u(x)| dx < ∞}`, and `v(x) = 0` for `x < 0`. -/
def IsAdmissiblePotential (v : ℝ → ℝ) : Prop :=
  Integrable v ∧ Integrable (fun x => (1 + |x|) * v x) ∧ ∀ x : ℝ, x < 0 → v x = 0

/-- Eqs. (1.1) and (1.4), Section 1, p. 1: `ψ` is a scattering solution `ψ⁺(·, k)` of
`-ψ'' + v ψ = k² ψ` with reflection coefficient to the left `s21` and transmission
coefficient to the right `s22`. That is, `ψ` is differentiable on `ℝ` and solves the equation in
integrated form, `ψ'(b) - ψ'(a) = ∫_a^b (v(t) - k²) ψ(t) dt` (so `ψ'` is absolutely continuous
and `ψ'' = (v - k²) ψ` almost everywhere); `ψ` is bounded; and
`ψ(x) = e^{ikx} + s21 e^{-ikx} + o(1)` as `x → -∞`, `ψ(x) = s22 e^{ikx} + o(1)` as `x → +∞`. -/
def IsScatteringSolution (v : ℝ → ℝ) (k : ℝ) (ψ : ℝ → ℂ) (s21 s22 : ℂ) : Prop :=
  Differentiable ℝ ψ ∧
  (∀ a b : ℝ, deriv ψ b - deriv ψ a = ∫ t in a..b, ((v t : ℂ) - (k : ℂ) ^ 2) * ψ t) ∧
  (∃ C : ℝ, ∀ x : ℝ, ‖ψ x‖ ≤ C) ∧
  Tendsto (fun x : ℝ => ψ x - (Complex.exp (k * x * Complex.I) +
    s21 * Complex.exp (-(k * x * Complex.I)))) atBot (𝓝 0) ∧
  Tendsto (fun x : ℝ => ψ x - s22 * Complex.exp (k * x * Complex.I)) atTop (𝓝 0)

/-- Eq. (1.4), Section 1, p. 1, for all energies: `ψ x k = ψ⁺(x, k)`, `s21 k = s₂₁(k)` and
`s22 k = s₂₂(k)` are the scattering solution and the scattering coefficients of `v` for every
`k = √E > 0`. -/
def IsScatteringData (v : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (s21 s22 : ℝ → ℂ) : Prop :=
  ∀ k : ℝ, 0 < k → IsScatteringSolution v k (fun x => ψ x k) (s21 k) (s22 k)

/-- Eq. (2.2), Section 2, p. 3: `a(x, k) = |ψ⁺(x, k)|² - 1`, for the scattering solution
`ψ = ψ⁺(·, k)` at a fixed `k`. -/
def phaselessA (ψ : ℝ → ℂ) (x : ℝ) : ℝ :=
  ‖ψ x‖ ^ 2 - 1

/-- Eq. (1.10), Section 1, p. 3: the phaseless data
`S₁(x₁, x₂, k) = {|s₂₁(k)|², |ψ⁺(x₁, k)|², |ψ⁺(x₂, k)|²}`. -/
def dataS1 (ψ : ℝ → ℝ → ℂ) (s21 : ℝ → ℂ) (x1 x2 k : ℝ) : ℝ × ℝ × ℝ :=
  (‖s21 k‖ ^ 2, ‖ψ x1 k‖ ^ 2, ‖ψ x2 k‖ ^ 2)

/-- Eq. (1.11), Section 1, p. 3: the phaseless data
`S₂(x₁, x₂, x₃, k) = {|ψ⁺(x₁, k)|², |ψ⁺(x₂, k)|², |ψ⁺(x₃, k)|²}`. -/
def dataS2 (ψ : ℝ → ℝ → ℂ) (x1 x2 x3 k : ℝ) : ℝ × ℝ × ℝ :=
  (‖ψ x1 k‖ ^ 2, ‖ψ x2 k‖ ^ 2, ‖ψ x3 k‖ ^ 2)

/-- Eq. (1.12), Section 1, p. 3: the phaseless data
`S₃(x, k) = {|ψ⁺(x, k)|², d|ψ⁺(x, k)|²/dx}`. -/
def dataS3 (ψ : ℝ → ℝ → ℂ) (x k : ℝ) : ℝ × ℝ :=
  (‖ψ x k‖ ^ 2, deriv (fun y => ‖ψ y k‖ ^ 2) x)

end Arxiv1503_02159
