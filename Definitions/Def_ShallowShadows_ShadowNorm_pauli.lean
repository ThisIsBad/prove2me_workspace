import Mathlib
import Definitions.Def_ClassicalShadow_Linear_Setting

open ClassicalShadow.Linear

namespace ShallowShadows.ShadowNorm

/-- Bertoni, Haferkamp, Hinsche, Ioannou, Eisert, Pashayan, *Shallow shadows: Expectation
estimation using low-depth random Clifford circuits*, arXiv:2209.12924v3, §II, Eq. (1), p. 3:
the Pauli string indexed by `λ = (x, z) ∈ {0,1}ⁿ × {0,1}ⁿ`,
`P^λ = ⊗_{j ∈ [n]} i^{x_j z_j} X^{x_j} Z^{z_j}`.

The single-qubit factor `i^{xz} X^x Z^z` has `(a, b)` entry `i^{xz} (-1)^{z b}` when `a = b + x`
(mod 2) and `0` otherwise, so `P^(0,0) = 𝕀`, `P^(1,0) = X`, `P^(0,1) = Z` and
`P^(1,1) = i X Z = Y = [[0, -i], [i, 0]]`. The entry of the tensor product is the product over the
qubits of the single-qubit entries.

**Formalization Note.** Operators on `n` qubits are `ClassicalShadow.Linear.Op n`, complex matrices
indexed by `Bits n = Fin n → Fin 2`, the bit `0` standing for `|0⟩`. The label set `{0,1}^{2n}` is
`Bits n × Bits n`, the first component `x`, the second `z`. Qubits are indexed from `0`, so the
paper's qubit `j` is index `j − 1`. The construction follows the published
`QAlgorithms.Stabilizer.PauliString`, but on `Bits n` instead of `Fin n → Bool`, so that it lives
on the carrier of the reused HKP measurement channel `ClassicalShadow.Linear.measChannel`. -/
noncomputable def pauli {n : ℕ} (lam : Bits n × Bits n) : Op n :=
  Matrix.of fun a b => ∏ j, (Complex.I ^ ((lam.1 j).val * (lam.2 j).val) *
    if a j = b j + lam.1 j then (-1 : ℂ) ^ ((lam.2 j).val * (b j).val) else 0)

end ShallowShadows.ShadowNorm
