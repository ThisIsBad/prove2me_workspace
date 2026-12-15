import Mathlib
import Definitions.Def_NicaiseDelayWave_Shared_MixedDomain

open MeasureTheory

namespace NicaiseDelayWave.BoundaryStab

variable {n : ℕ}

/-- Time derivative `u_t(x, t)`. -/
noncomputable def ut (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s => u x s) t

/-- Second time derivative `u_tt(x, t)`. -/
noncomputable def utt (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s => ut u x s) t

/-- Spatial Laplacian `Δu(x, t) = ∑ᵢ ∂²u/∂xᵢ²(x, t)`. -/
noncomputable def laplacianX (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∑ i : Fin n, iteratedFDeriv ℝ 2 (fun y => u y t) x
    ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]

/-- Normal derivative `∂u/∂ν(x, t) = ∇ₓu(x, t) · ν(x)`. -/
noncomputable def normalDeriv (D : NicaiseDelayWave.Shared.MixedDomain n) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  fderiv ℝ (fun y => u y t) x (D.ν x)

/-- A regular (classical) solution of (1.1)–(1.5): a `C²` function `u` of `(x, t) ∈ ℝⁿ × ℝ`
solving the wave equation in `Ω × (0, ∞)`, the Dirichlet condition on `Γ_D × (0, ∞)` and the
delayed feedback `∂u/∂ν(x,t) = -μ₁ u_t(x,t) - μ₂ u_t(x,t-τ)` on `Γ_N × (0, ∞)`. The initial data
(1.4)–(1.5) are the values `u(·,0)`, `u_t(·,0)` and the history `u_t` on `Γ_N × (-τ, 0)`. -/
structure IsRegularSolution (D : NicaiseDelayWave.Shared.MixedDomain n) (μ1 μ2 τ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin n) × ℝ => u p.1 p.2)
  /-- (1.1) -/
  wave : ∀ x ∈ D.Ω, ∀ t > 0, utt u x t - laplacianX u x t = 0
  /-- (1.2) -/
  dirichlet : ∀ x ∈ D.ΓD, ∀ t > 0, u x t = 0
  /-- (1.3) -/
  feedback : ∀ x ∈ D.ΓN, ∀ t > 0,
    normalDeriv D u x t = -μ1 * ut u x t - μ2 * ut u x (t - τ)

/-- The energy (1.9):
`E(t) = ½ ∫_Ω (u_t² + |∇u|²) dx + (ξ/2) ∫_{Γ_N} ∫₀¹ u_t²(x, t - τρ) dρ dΓ`. -/
noncomputable def energy (D : NicaiseDelayWave.Shared.MixedDomain n) (ξ τ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in D.Ω, (ut u x t ^ 2 + ‖gradient (fun y => u y t) x‖ ^ 2)
    + (ξ / 2) * ∫ x in D.ΓN, (∫ ρ in (0 : ℝ)..1, ut u x (t - τ * ρ) ^ 2) ∂D.σ

/-- The boundary dissipation `∫_{Γ_N} {u_t²(x, t) + u_t²(x, t - τ)} dΓ`. -/
noncomputable def boundaryDissipation (D : NicaiseDelayWave.Shared.MixedDomain n) (τ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in D.ΓN, (ut u x t ^ 2 + ut u x (t - τ) ^ 2) ∂D.σ

end NicaiseDelayWave.BoundaryStab
