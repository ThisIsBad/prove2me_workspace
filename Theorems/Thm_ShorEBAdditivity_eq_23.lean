import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Channel
import Definitions.Def_QAlgorithms_Defs_Ensemble
import Definitions.Def_ShorEBAdditivity_sigmaABC

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (23), p.4: "H(σABC) − H(σBC) = Σ_j qij H(Ψ(|aij⟩⟨aij|))", the
Theorem 2 instance of eq. (11), p.3.

Let `Ψ` be a channel, `q_j ≥ 0`, and `|a_j⟩`, `|b_j⟩` unit vectors. For the flagged state
`σ_ABC = Σ_j q_j Ψ(|a_j⟩⟨a_j|) ⊗ |b_j⟩⟨b_j| ⊗ |j⟩⟨j|` of (19),
`H(σ_ABC) − H(σ_BC) = Σ_j q_j H(Ψ(|a_j⟩⟨a_j|))`.

**Formalization Note.** `σ_ABC` is `sigmaABC Ψ q a b` on `(A' × B') × Fin m`; `σ_BC` traces out
the `A'` register after reassociating to `A' × (B' × Fin m)` along `Equiv.prodAssoc`. `H` is
`QAlgorithms.vnEntropy` (bits). In the paper `q`, `a`, `b` come from the decomposition (18);
the identity only uses that the weights are nonnegative and the vectors have unit length. -/
theorem eq_23 {A A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B'] [DecidableEq B'] (Ψ : Superop A A') (hΨ : IsChannel Ψ) {m : ℕ}
    (q : Fin m → ℝ) (hq : ∀ j, 0 ≤ q j) (a : Fin m → EuclideanSpace ℂ A) (ha : ∀ j, ‖a j‖ = 1)
    (b : Fin m → EuclideanSpace ℂ B') (hb : ∀ j, ‖b j‖ = 1) :
    vnEntropy (sigmaABC Ψ q a b) -
        vnEntropy (traceLeft ((sigmaABC Ψ q a b).reindex (Equiv.prodAssoc A' B' (Fin m))
          (Equiv.prodAssoc A' B' (Fin m)))) =
      ∑ j, q j * vnEntropy (Ψ (pureDensity (a j))) := by sorry

end ShorEBAdditivity

