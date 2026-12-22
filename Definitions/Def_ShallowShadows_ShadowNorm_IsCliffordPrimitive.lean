import Mathlib
import Definitions.Def_ShallowShadows_ShadowNorm_IsClifford

open ClassicalShadow.Linear

namespace ShallowShadows.ShadowNorm

/-- Bertoni, Haferkamp, Hinsche, Ioannou, Eisert, Pashayan, *Shallow shadows: Expectation
estimation using low-depth random Clifford circuits*, arXiv:2209.12924v3, §III, p. 3: "a unitary
`U` is independently chosen from a subset `𝕌 ⊆ 𝒞_n` of Clifford unitaries with probability
`μ(U)`. This defines an ensemble of `n`-qubits Clifford gates `𝒰 = (𝕌, μ)`." A finite ensemble is
a Clifford ensemble when every unitary drawn with positive probability is Clifford. -/
def IsCliffordPrimitive {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι) : Prop :=
  ∀ i, 0 < E.w.prob i → IsClifford (E.U i)

end ShallowShadows.ShadowNorm
