import Mathlib
import Definitions.Def_GaussToomCook_vandMatrix
import Definitions.Def_GaussToomCook_Step

namespace GaussToomCook

/-- **A successful interpolation phase (V)**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.1, p. 30 (PDF 32):
"We start with the set W₀ ⊆ W containing the row vectors of V(S) … This procedure ends when the vectors
q_j, for j = 0, …, 2k − 2, have been added. That is q_j ∈ W_N for j = 0, …, 2k − 2 and some N ∈ ℤ≥0."

`IsInterpolation k S prog` holds when every step of `prog` is valid, starting from the list of rows of
`V(S)` (in the order of `S`), and every standard basis vector `q_c = Pi.single c 1` occurs in the final list.

**Formalization Note.** The program may contain further steps after the last `q_c` is reached; such
steps can only add divisions, so every count below is at least that of the shortest successful prefix. -/
def IsInterpolation (k : ℕ) (S : Fin (2 * k - 1) → GaussianInt × GaussianInt)
    (prog : List Step) : Prop :=
  ∃ W, run (List.ofFn (vandRow k S)) prog = some W ∧
    ∀ c : Fin (2 * k - 1), (Pi.single c 1 : Fin (2 * k - 1) → ℂ) ∈ W

/-- **The number of divisions whose divisor satisfies `P`**, Spiizer, Steiner, *Rational and Gaussian long integer multiplication*, manuscript (STOC 2027 submission; sha256 f50b5362…27ad70), §9.1, p. 30:
the number of steps of type (ii) in `prog` whose divisor `λ` satisfies `P`. With `P = (p ∣ ·)` this is
"the number of divisions by multiples of `p`" (Theorem 9.3).

**Formalization Note.** Steps are counted with multiplicity, as steps of the sequence. -/
noncomputable def numDiv (P : GaussianInt → Prop) (prog : List Step) : ℕ := by
  classical
  exact ((prog.filterMap Step.divisor?).filter (fun l => decide (P l))).length

end GaussToomCook
