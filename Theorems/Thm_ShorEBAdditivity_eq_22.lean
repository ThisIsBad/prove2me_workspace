import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_ShorEBAdditivity_sigmaABC

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (22), p.4 ("We also have that H(σB) = H(Φ(TrAρi))"), proved
through the three lines of eq. (13), p.3:
`σ_B = Σ_j q_j |b_j⟩⟨b_j| = Tr_A (I ⊗ Φ)(ρ) = Φ(Tr_A ρ)`.

Let `Ψ`, `Φ` be channels, `ρ` a density matrix on `A ⊗ B`, and
`(I ⊗ Φ)(ρ) = Σ_j q_j |a_j⟩⟨a_j| ⊗ |b_j⟩⟨b_j|` with unit vectors `|a_j⟩` (the decomposition (18)).
Then the `B`-marginal of the flagged state (19) is `Σ_j q_j |b_j⟩⟨b_j|`, which equals
`Tr_A (I ⊗ Φ)(ρ)`, which equals `Φ(Tr_A ρ)`. In particular `H(σ_B) = H(Φ(Tr_A ρ))`.

**Formalization Note.** `σ_B = traceLeft (traceRight (sigmaABC Ψ q a b))`: first the flag
register, then the `A'` register is traced out. The paper's `Tr_A` traces out the first factor,
so it is `QAlgorithms.traceLeft`. The decomposition (18) is the hypothesis `hdec`; the unit length
of the `|a_j⟩` is the paper's reading of (18) (pure states). -/
theorem eq_22 {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℂ A) (ha : ∀ j, ‖a j‖ = 1) (b : Fin m → EuclideanSpace ℂ B')
    (hdec : idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j))) :
    traceLeft (traceRight (sigmaABC Ψ q a b)) = ∑ j, (q j : ℂ) • pureDensity (b j) ∧
      ∑ j, (q j : ℂ) • pureDensity (b j) = traceLeft (idTensorSuperop Φ ρ) ∧
      traceLeft (idTensorSuperop Φ ρ) = Φ (traceLeft ρ) := by sorry

end ShorEBAdditivity

