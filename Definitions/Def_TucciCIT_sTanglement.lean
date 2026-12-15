import Mathlib
import Definitions.Def_QAlgorithms_Defs_Ensemble
import Definitions.Def_QAlgorithms_Papers_Independent_Gap48_P20

open QAlgorithms QAlgorithms.Papers.Independent.Gap48.P20

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, eq. (3.2) with `n = 2`, p.6 (PDF p.6); written `S_μ(x : y|e)` in §4.

The S-tanglement of two single-node listeners `x`, `y` and a speaker `e`, for a density matrix
`ρ` on `H_e ⊗ H_x ⊗ H_y`:
`ST_ρ(x : y | e) = S_ρ(x|e) + S_ρ(y|e) − S_ρ(x, y|e)`,
with the conditional entropy `S_ρ(A|E) = S_ρ(A, E) − S_ρ(E)` of Ref. [5]. Each `S_ρ(·)` is the
von Neumann entropy (bits) of the reduced density matrix of `ρ` on the named registers.

**Formalization Note.** A basis index is `(e, x, y)`. `S_ρ(x, e)`, `S_ρ(y, e)`, `S_ρ(e)` are
`subsystemEntropy ρ keep forget` (the platform's `Gap48.P20` partial trace, with `keep` the
retained coordinates and `forget` the traced-out ones, which are complementary in every use).
`S_ρ(x, y, e)` is `vnEntropy ρ`. Entropies are real numbers in bits (`log₂`, eqs. (2.9), (4.11)),
with `0 log 0 = 0`. The paper's convention `S(A|E) = S(A,E) − S(E)` is not written out in this
paper; it is forced by its eqs. (6.5), (6.7), (6.8). -/
noncomputable def sTanglement {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y]
    [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    (ρ : Matrix (E × X × Y) (E × X × Y) ℂ) : ℝ :=
  (subsystemEntropy ρ (fun p => (p.1, p.2.1)) (fun p => p.2.2) -
      subsystemEntropy ρ (fun p => p.1) (fun p => p.2)) +
    (subsystemEntropy ρ (fun p => (p.1, p.2.2)) (fun p => p.2.1) -
      subsystemEntropy ρ (fun p => p.1) (fun p => p.2)) -
    (vnEntropy ρ - subsystemEntropy ρ (fun p => p.1) (fun p => p.2))

end TucciCIT
