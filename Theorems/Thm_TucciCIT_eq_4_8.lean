import Mathlib
import Definitions.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.Def_TucciCIT_metaDensity
import Definitions.Def_TucciCIT_sTanglement
import Definitions.Def_TucciCIT_jointProb

open QAlgorithms

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (4.8), p.9 (PDF p.9), with eq. (4.7), p.8: "Let
P(x, y) = |ψ(x, y)|². With this P(x, y), one can calculate H(x : y). Eq.(4.6) reduces to
Sµ(x : y|e) = H(x : y)."

For a unit amplitude `ψ` (`Σ_{x,y} |ψ(x,y)|² = 1`), the S-tanglement of its meta density matrix
equals the classical mutual information (bits) of the joint law `P(x, y) = |ψ(x, y)|²`,
`H(x : y) = Σ_{x,y} P_{xy} log₂ (P_{xy} / (P_{x−} P_{−y}))` with `P_{x−} = Σ_y P(x, y)` and
`P_{−y} = Σ_x P(x, y)` (the form printed in eq. (4.11), p.9).

**Formalization Note.** `H(x : y)` is the published `QAlgorithms.mutualInfoBits` of `P` viewed as
a function on `S_x × S_y`; terms with `P_{xy} = 0` contribute `0` (`Real.logb 2 0 = 0`). -/
theorem eq_4_8 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (ψ : Matrix X Y ℂ) (hψ : ∑ x, ∑ y, ‖ψ x y‖ ^ 2 = 1) :
    sTanglement (metaDensity ψ) = mutualInfoBits (fun p : X × Y => jointProb ψ p.1 p.2) := by sorry

end TucciCIT

