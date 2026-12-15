import Mathlib
import Definitions.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Entanglement

/-- arXiv:quant-ph/0505071v2, Ref. [39] (footnote, p. 4): `‖ρ^Γ‖₁` (`Γ` the partial transpose on
Alice's side) does not increase under the four basic operations from which LOCC is built.
For density matrices `ρ`:
* i) appending a local ancilla `C` in any pure state `|φ⟩`, on Alice's or on Bob's side, keeps the
  nonzero eigenvalues of `ρ^Γ` with their multiplicities (the characteristic polynomial only gains
  the factor `X^((|C|-1)|A||B|)` of the extra zero eigenvalues), hence keeps `‖ρ^Γ‖₁`;
* ii) a unitary of Alice or of Bob leaves the spectrum of `ρ^Γ` invariant;
* iii) for projectors `P_i^A`, `P_i^B` (same finite index set) whose local products
  `P_i^A ⊗ P_i^B` are mutually orthogonal, `Σ_i ‖((P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ‖₁
  = ‖(Σ_i (P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ‖₁ ≤ ‖ρ^Γ‖₁`;
* iv) tracing out an ancilla `C` held by Alice (`Γ` on `C ⊗ A`) or by Bob does not increase
  `‖ρ^Γ‖₁`. -/
theorem ref39_basic_operations {A B C ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype ι] :
    -- i) pure local ancilla on Alice's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaA φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaA φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- i) pure local ancilla on Bob's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaB φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaB φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- ii) a unitary of Alice
    (∀ U ∈ Matrix.unitaryGroup A ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst ((U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- ii) a unitary of Bob
    (∀ V ∈ Matrix.unitaryGroup B ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ V) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- iii) local projections with subselection
    (∀ (PA : ι → Matrix A A ℂ) (PB : ι → Matrix B B ℂ),
      (∀ i, (PA i).IsHermitian ∧ PA i * PA i = PA i) →
      (∀ i, (PB i).IsHermitian ∧ PB i * PB i = PB i) →
      (∀ i j, i ≠ j → PA i ⊗ₖ PB i * (PA j ⊗ₖ PB j) = 0) →
      ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
        ∑ i, traceNorm (partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) =
            traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ∧
          traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ≤
            traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Alice
    (∀ ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaA ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Bob
    (∀ ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaB ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) := by sorry

end LogNegMonotone

