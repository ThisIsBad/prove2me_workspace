import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information

open QAlgorithms

namespace ShorEBAdditivity

/-- Shor, arXiv:quant-ph/0201149v3, eq. (1), p.1 ("the maximization is over probability
distributions pi on density matrices ρi over the input space of the channel") and eq. (15), p.3
("over probability distributions pi and density matrices ρi"): a finite ensemble
`{p_i, ρ_i}_{i < n}` of states on the space indexed by `A`: the weights `p_i` form a probability
distribution and each `ρ_i` is a density matrix (positive semidefinite, trace one).

**Formalization Note.** The ensemble is indexed by `Fin n`; its size `n` is arbitrary. The
states `ρ_i` may be mixed. Zero weights are allowed. -/
def IsEnsemble {A : Type*} [Fintype A] {n : ℕ} (p : Fin n → ℝ) (ρ : Fin n → Matrix A A ℂ) :
    Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ i, IsDensityMatrix (ρ i)

end ShorEBAdditivity
