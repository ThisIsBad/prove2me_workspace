import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_ShorEBAdditivity_tensorChannel
import Definitions.Def_ShorEBAdditivity_sigmaABC

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (21), p.4 ("As before, H(σAB) = H((Ψ ⊗ Φ)(ρi))"), proved through
the two lines of eq. (10), p.3: `σ_AB = Σ_j q_j Ψ(|a_j⟩⟨a_j|) ⊗ |b_j⟩⟨b_j| = (Ψ ⊗ Φ)(ρ)`.

Let `Ψ`, `Φ` be channels and `ρ` a density matrix on `A ⊗ B` with
`(I ⊗ Φ)(ρ) = Σ_j q_j |a_j⟩⟨a_j| ⊗ |b_j⟩⟨b_j|` (the decomposition (18)). Then the marginal
`σ_AB = Tr_C σ_ABC` of the flagged state (19) equals `Σ_j q_j Ψ(|a_j⟩⟨a_j|) ⊗ |b_j⟩⟨b_j|`, and this
equals `(Ψ ⊗ Φ)(ρ)`. In particular `σ_AB = (Ψ ⊗ Φ)(ρ)`, so `H(σ_AB) = H((Ψ ⊗ Φ)(ρ))`.

**Formalization Note.** The decomposition (18) is a hypothesis (`hdec`); entanglement breaking
is used in the paper only to obtain it. `σ_ABC` is `sigmaABC Ψ q a b` on `(A' × B') × Fin m`, so
`σ_AB = traceRight σ_ABC` (trace over the flag register). `Ψ ⊗ Φ` is `tensorChannel Ψ Φ`. No
condition on `q`, `a`, `b` beyond `hdec` is needed. -/
theorem eq_21 {A A' B B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Ψ : Superop A A') (Φ : Superop B B') (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ)
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) {m : ℕ} (q : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℂ A) (b : Fin m → EuclideanSpace ℂ B')
    (hdec : idTensorSuperop Φ ρ = ∑ j, (q j : ℂ) • (pureDensity (a j) ⊗ₖ pureDensity (b j))) :
    traceRight (sigmaABC Ψ q a b) = ∑ j, (q j : ℂ) • (Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) ∧
      ∑ j, (q j : ℂ) • (Ψ (pureDensity (a j)) ⊗ₖ pureDensity (b j)) = tensorChannel Ψ Φ ρ := by sorry

end ShorEBAdditivity

