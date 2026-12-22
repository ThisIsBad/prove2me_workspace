import Mathlib
import Definitions.Def_TeschlQM_Shared_compactOperators

namespace TeschlQM.TraceClass

universe u

open scoped InnerProductSpace
open Filter Topology

/-- Teschl, Theorem 6.7 (canonical form of compact operators), p. 137. Let `K` be compact. There
exist orthonormal sets `{φ̂_j}`, `{φ_j}` and positive numbers `s_j = s_j(K)` such that
`K = ∑_j s_j ⟨φ_j, ·⟩ φ̂_j` and `K* = ∑_j s_j ⟨φ̂_j, ·⟩ φ_j` (6.6), the series converging for every
vector. Moreover `Kφ_j = s_j φ̂_j`, `K*φ̂_j = s_j φ_j`; the numbers `s_j²` are the nonzero eigenvalues
of `KK*`, respectively `K*K`, counted with multiplicity (for each `μ > 0`, the number of `j` with
`s_j² = μ` equals `dim Ker(K*K - μ)` and `dim Ker(KK* - μ)`, as cardinals in `ℕ ∪ {∞}`); and there
are either finitely many `s_j` or they converge to zero (`s_j → 0` along the cofinite filter). -/
theorem canonical_form {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : H →L[ℂ] H) (hK : K ∈ TeschlQM.Shared.compactOperators H) :
    ∃ (ι : Type u) (φhat φ : ι → H) (s : ι → ℝ),
      Orthonormal ℂ φhat ∧ Orthonormal ℂ φ ∧ (∀ j, 0 < s j) ∧
      (∀ ψ : H, HasSum (fun j => ((s j : ℂ) * ⟪φ j, ψ⟫_ℂ) • φhat j) (K ψ)) ∧
      (∀ ψ : H, HasSum (fun j => ((s j : ℂ) * ⟪φhat j, ψ⟫_ℂ) • φ j)
        (ContinuousLinearMap.adjoint K ψ)) ∧
      (∀ j, K (φ j) = (s j : ℂ) • φhat j ∧
        ContinuousLinearMap.adjoint K (φhat j) = (s j : ℂ) • φ j) ∧
      (∀ μ : ℝ, 0 < μ →
        ENat.card {j // s j ^ 2 = μ} = Cardinal.toENat (Module.rank ℂ (Module.End.eigenspace
          ((ContinuousLinearMap.adjoint K ∘L K : H →L[ℂ] H) : H →ₗ[ℂ] H) (μ : ℂ))) ∧
        ENat.card {j // s j ^ 2 = μ} = Cardinal.toENat (Module.rank ℂ (Module.End.eigenspace
          ((K ∘L ContinuousLinearMap.adjoint K : H →L[ℂ] H) : H →ₗ[ℂ] H) (μ : ℂ)))) ∧
      Tendsto s cofinite (𝓝 0) := by sorry

end TeschlQM.TraceClass

