import Mathlib
import Definitions.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Lemma 3.13** (Eisert, arXiv:quant-ph/0610253v1, p. 69, PDF 79). Let `|φ⟩ ∈ H` and let
`|ψ⟩ = |ψ⟩_A ⊗ |ψ⟩_B` be a product state vector. Let `β_1 ≥ … ≥ β_N` be the ordered eigenvalues
of `tr_A[|φ⟩⟨φ|]`. Then `F_LOCC(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = β_1`. -/
theorem lemma_3_13 {N : ℕ} (φ : EuclideanSpace ℂ (Fin N × Fin N)) (hφ : ‖φ‖ = 1)
    (x y : EuclideanSpace ℂ (Fin N)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    FLOCC (pureDensity (kronVec x y)) φ = ⨆ i, eigDesc (traceLeft (pureDensity φ)) i := by sorry

end EisertEntQIT.Transformations

