import Mathlib

namespace ShendeQSD.Synthesis

/-- **The CNOT of Theorem 8, from the extra select qubit to the target.**
Shende, Bullock, Markov, *Synthesis of Quantum Logic Circuits*, arXiv:quant-ph/0406176v5,
Theorem 8, p. 11: in the right-hand circuit, a CNOT whose control is the most significant select
qubit and whose target is the data qubit of the multiplexed rotation.

On the index `Bool × (Bool × σ)` = (target `t`, (select `s₀`, other selects `r`)), it maps
`|t, s₀, r⟩ ↦ |t XOR s₀, s₀, r⟩`.

**Formalization Note.** The order of the tensor factors (target first) is the one of `muxRot`. -/
def cnotFromSelect {σ : Type*} [DecidableEq σ] :
    Matrix (Bool × (Bool × σ)) (Bool × (Bool × σ)) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 ∧ p.1 = xor q.1 q.2.1 then 1 else 0

end ShendeQSD.Synthesis
