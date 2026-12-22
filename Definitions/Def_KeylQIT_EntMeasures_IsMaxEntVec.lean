import Mathlib
import Definitions.Def_DHRUniq_IsUnitVec

namespace KeylQIT.EntMeasures

/-- **Maximally entangled vector** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Equation (3.2), p. 24, and Subsection 3.1.1): a vector of `H ⊗ H`,
`dim H = d`, of the form `Ψ = d^{-1/2} ∑_{j=1}^d φ_j ⊗ ψ_j` with two orthonormal bases
`φ_1, …, φ_d` and `ψ_1, …, ψ_d` of `H`. The state `|Ψ⟩⟨Ψ|` is then *maximally entangled*.

**Formalization Note** `H = ℂ^a` for a finite type `a`, `d = card a`. The orthonormal bases are
the columns of two unitary matrices `U`, `V` (`φ_j = U(·, j)`, `ψ_j = V(·, j)`), so
`Ψ(x, y) = d^{-1/2} ∑_j U x j · V y j`. The clause `IsUnitVec Ψ` (published
`DHRUniq.IsUnitVec`) follows from the formula whenever `a` is nonempty; it only excludes the
zero-dimensional space `a = ∅`, where there is no state at all. -/
def IsMaxEntVec {a : Type} [Fintype a] [DecidableEq a] (Ω : a × a → ℂ) : Prop :=
  DHRUniq.IsUnitVec Ω ∧
    ∃ U V : Matrix a a ℂ, U ∈ Matrix.unitaryGroup a ℂ ∧ V ∈ Matrix.unitaryGroup a ℂ ∧
      ∀ x y, Ω (x, y) = ((Real.sqrt (Fintype.card a) : ℝ) : ℂ)⁻¹ * ∑ j, U x j * V y j

end KeylQIT.EntMeasures
