import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Ensemble

open QAlgorithms
open scoped Kronecker

namespace ShorEBAdditivity

/-- Shor, *Additivity of the Classical Capacity of Entanglement-Breaking Quantum Channels*,
arXiv:quant-ph/0201149v3, eq. (12), p.3: "The second equality follows from the chain rule for
entropy, namely H(Σ_j qj γj ⊗ |j⟩⟨j|) − Σ_j H(qj |j⟩⟨j|) = Σ_j qj H(γj)."

For nonnegative numbers `q_j` and density matrices `γ_j` on a common finite space, with `|j⟩` an
orthonormal flag basis,
`H(Σ_j q_j γ_j ⊗ |j⟩⟨j|) − Σ_j H(q_j |j⟩⟨j|) = Σ_j q_j H(γ_j)`.

**Formalization Note.** `H` is `QAlgorithms.vnEntropy` (bits, `0 log 0 = 0`). The terms
`H(q_j |j⟩⟨j|)` are taken literally: the entropy functional of the unnormalized matrix
`q_j |j⟩⟨j|`, which is `−q_j log₂ q_j`. The `γ_j` are density matrices (the paper applies the
rule to the states `Ψ(|a_j⟩⟨a_j|)`); the weights need not sum to one, as on the page. The flag
register is `Fin m`, the second Kronecker factor. -/
theorem eq_12 {G : Type*} [Fintype G] [DecidableEq G] {m : ℕ} (q : Fin m → ℝ)
    (hq : ∀ j, 0 ≤ q j) (γ : Fin m → Matrix G G ℂ) (hγ : ∀ j, IsDensityMatrix (γ j)) :
    vnEntropy (∑ j, (q j : ℂ) • (γ j ⊗ₖ Matrix.single j j (1 : ℂ))) -
        ∑ j, vnEntropy ((q j : ℂ) • Matrix.single j j (1 : ℂ)) =
      ∑ j, q j * vnEntropy (γ j) := by sorry

end ShorEBAdditivity

