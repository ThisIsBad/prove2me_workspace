import Mathlib
import Definitions.Def_QAlgorithms_Defs_Ensemble
import Definitions.Def_QAlgorithms_Defs_Information

open QAlgorithms

namespace TucciCIT

/-- Tucci, *Quantum Entanglement and Conditional Information Transmission*,
arXiv:quant-ph/9909041v2, Appendix C, eqs. (C.1)–(C.2), p.31 (PDF p.31): for
"R = Σa,a′ Ra,a′|a = a, b = a⟩⟨a = a′, b = a′|, where the nodes a and b have the same states
(Sa = Sb)", and "the smaller density matrix ρ = Σa,a′ Ra,a′|a⟩⟨a′|. Next we will show that
S(R) = S(ρ)."

Let `ρ` be a density matrix on `H_a` (basis `S_a`), and let `R` be the matrix on `H_a ⊗ H_b`
(`S_b = S_a`) with `R_{(a,b),(a',b')} = ρ_{a a'}` if `a = b` and `a' = b'`, and `0` otherwise
(repeated index pairs). Then `S(R) = S(ρ)` (von Neumann entropies in bits).

**Formalization Note.** The paper calls both `R` and `ρ` density matrices; `R` is one exactly
when `ρ` is, so the hypothesis is put on `ρ`. -/
theorem appC_repeated_index_entropy {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : Matrix A A ℂ) (hρ : IsDensityMatrix ρ) :
    vnEntropy (Matrix.of fun i j : A × A => if i.1 = i.2 ∧ j.1 = j.2 then ρ i.1 j.1 else 0) =
      vnEntropy ρ := by sorry

end TucciCIT

