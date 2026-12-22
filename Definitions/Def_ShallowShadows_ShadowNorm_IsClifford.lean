import Mathlib
import Definitions.Def_ShallowShadows_ShadowNorm_pauli

open ClassicalShadow.Linear

namespace ShallowShadows.ShadowNorm

/-- Bertoni, Haferkamp, Hinsche, Ioannou, Eisert, Pashayan, *Shallow shadows: Expectation
estimation using low-depth random Clifford circuits*, arXiv:2209.12924v3, §II, p. 3: "We use
`𝒞_n` to denote the `n`-qubit Clifford group". A unitary `U` on `k` qubits is Clifford when it maps
every Pauli string to a Pauli string up to a sign: for every `λ` there is `μ` with
`U P^λ U† = P^μ` or `U P^λ U† = −P^μ`.

**Formalization Note.** Every `P^λ` is Hermitian, so `U P^λ U†` is Hermitian and the only phases a
conjugated Pauli string can carry are `±1`; this is the unitary normalizer of the Pauli group. The
definition follows the published `QAlgorithms.Clifford.normalizer`, on `Bits k` instead of
`Fin k → Bool`. -/
def IsClifford {k : ℕ} (U : Matrix.unitaryGroup (Bits k) ℂ) : Prop :=
  ∀ lam : Bits k × Bits k, ∃ mu : Bits k × Bits k,
    (U : Op k) * pauli lam * star (U : Op k) = pauli mu ∨
      (U : Op k) * pauli lam * star (U : Op k) = -pauli mu

end ShallowShadows.ShadowNorm
