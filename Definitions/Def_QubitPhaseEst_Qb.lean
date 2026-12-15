import Mathlib

namespace QubitPhaseEst

/-- **The computational basis of `N` qubits.** D'Ariano, Macchiavello, Perinotti, *Optimal phase
estimation for qubit mixed states*, arXiv:quant-ph/0411133v3, Sec. II, unnumbered, p. 1: the `N`
qubits on which the phase shift `U_φ` acts. A basis label is a bit string `x : Fin N → Fin 2`.

**Formalization Note.** Bit `0` is the `σ_z` eigenvalue `+1` (spin up) and bit `1` is `−1`.
Operators on `N` qubits are matrices `Matrix (Qb N) (Qb N) ℂ`; the state `R_n = ρ_n^{⊗N}` is the
published `ShadowTomography.UpperBound.tensorPow ρ_n N`, whose index type `Fin N → Fin 2` is `Qb N`. -/
abbrev Qb (N : ℕ) := Fin N → Fin 2

end QubitPhaseEst
