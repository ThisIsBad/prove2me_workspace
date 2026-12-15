import Mathlib
import Definitions.Def_TightQLB_NormalForm
import Definitions.Def_TightQLB_Recording
open QAlgorithms

namespace TightQLB

/-!
# The states of a normal-form experiment as elements of `F`

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…), §4.1, p.23 (PDF p.26), and
§4.2, p.24 (PDF p.27).

"The final state is `Ψ = U_q Q U_{q−1} Q ⋯ U₁ Q U₀ ψ₀`, where `ψ₀` is regarded as a constant function
and the `U_t` act pointwise. We write `Ψ_t` for the state after `t` queries and the unitary `U_t` that
follows them" (p.23), and `Ψ_z = Π_z Ψ` is the output-`z` branch (p.24).

**Formalization Note.** The Fourier ensemble: the query register is `X × T = Qubits n × Bool` and
the oracle is `valueOracle fb`. `H = A ⊗ E = Reg (Qubits n × Bool) W × E`. `stateFn t` is `f ↦ Ψ_t(f)` as an element of
`Fn n H`; `branchFn z` applies `Π_z ⊗ I_E` pointwise to the final state.
-/

namespace NormalForm

variable {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- p.23 (PDF p.26): `Ψ_t ∈ F`, the function `f ↦ Ψ_t(f)`. -/
noncomputable def stateFn (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin (q + 1)) : Fn n (Reg (Qubits n × Bool) W × E) :=
  fun fb => WithLp.ofLp (B.stateVec (valueOracle fb) t)

/-- p.21 (PDF p.24): the final state `Ψ = Ψ_q ∈ F`. -/
noncomputable def finalFn (B : NormalForm n q (Qubits n × Bool) W E) : Fn n (Reg (Qubits n × Bool) W × E) :=
  B.stateFn (Fin.last q)

/-- p.24 (PDF p.27): the output-`z` branch `Ψ_z = Π_z Ψ ∈ F`. -/
noncomputable def branchFn (B : NormalForm n q (Qubits n × Bool) W E) (z : Qubits n) : Fn n (Reg (Qubits n × Bool) W × E) :=
  pw (Matrix.kronecker (B.proj z) (1 : Matrix E E ℂ)) B.finalFn

end NormalForm

end TightQLB
