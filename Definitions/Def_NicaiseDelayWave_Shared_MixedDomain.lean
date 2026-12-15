import Mathlib

open MeasureTheory

namespace NicaiseDelayWave.Shared

/-- The divergence `div F = ∑ᵢ ∂ᵢ Fᵢ` of a vector field `F : ℝⁿ → ℝⁿ`. -/
noncomputable def divergence {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i 1)) i

/-- A bounded open set `Ω ⊂ ℝⁿ` with boundary of class `C²`, given by a global `C²` defining
function `ψ` (`Ω = {ψ < 0}`, `∂Ω = {ψ = 0}`, `∇ψ ≠ 0` on `∂Ω`), whose boundary is split as
`∂Ω = Γ_D ∪ Γ_N` with `closure Γ_D ∩ closure Γ_N = ∅` and `Γ_D ≠ ∅`, together with the surface
measure `σ` on `∂Ω`, pinned down by the Gauss–Green formula with the outer unit normal
`ν = ∇ψ / ‖∇ψ‖`. -/
structure MixedDomain (n : ℕ) where
  /-- The domain `Ω`. -/
  Ω : Set (EuclideanSpace ℝ (Fin n))
  /-- The Dirichlet part `Γ_D` of the boundary. -/
  ΓD : Set (EuclideanSpace ℝ (Fin n))
  /-- The Neumann (feedback) part `Γ_N` of the boundary. -/
  ΓN : Set (EuclideanSpace ℝ (Fin n))
  /-- A global `C²` defining function of `Ω`. -/
  ψ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The surface measure `dΓ` on `∂Ω`. -/
  σ : Measure (EuclideanSpace ℝ (Fin n))
  isOpen_Ω : IsOpen Ω
  isBounded_Ω : Bornology.IsBounded Ω
  contDiff_ψ : ContDiff ℝ 2 ψ
  Ω_eq : Ω = {x | ψ x < 0}
  frontier_eq : frontier Ω = {x | ψ x = 0}
  gradient_ne_zero : ∀ x ∈ frontier Ω, gradient ψ x ≠ 0
  union_eq : ΓD ∪ ΓN = frontier Ω
  disjoint_closure : Disjoint (closure ΓD) (closure ΓN)
  ΓD_nonempty : ΓD.Nonempty
  isFiniteMeasure_σ : IsFiniteMeasure σ
  σ_compl_frontier : σ (frontier Ω)ᶜ = 0
  /-- Gauss–Green formula: `∫_Ω div F dx = ∫_{∂Ω} F · ν dΓ` for every `C¹` vector field `F`. -/
  gaussGreen : ∀ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ 1 F →
    ∫ x in Ω, divergence F x =
      ∫ x, inner ℝ (F x) (‖gradient ψ x‖⁻¹ • gradient ψ x) ∂σ

/-- The outer unit normal `ν(x) = ∇ψ(x) / ‖∇ψ(x)‖` (meaningful on `∂Ω`). -/
noncomputable def MixedDomain.ν {n : ℕ} (D : MixedDomain n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖gradient D.ψ x‖⁻¹ • gradient D.ψ x

end NicaiseDelayWave.Shared
