import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence
import Definitions.Def_QCopyMono_FourierSampling

namespace QCopyMono

open QAlgorithms

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), proof of Proposition 1, pp.7–8, eqs. (5)–(6):
the two one-copy estimators of the Fourier tester, from their actual outcome laws.

1. Fourier sampling (apply `H^{⊗(n+1)}`, measure in the computational basis): the last qubit is
   `1` with probability `1/2`, and the outcome `(S, 1)` has probability `ĝ(S)²/2`.
2. `Y = 2|S|` on last qubit `1`, else `0`: `E[Y] = I[g]`, `Var(Y) ≤ E[Y²]`,
   `E[Y²] = 2 ∑_S |S|² ĝ(S)²`, and `2 ∑_S |S|² ĝ(S)² ≤ 2n I[g]` (eq. (5)).
3. Computational-basis measurement gives a uniformly random labeled example `(x, f(x))`, and
   `Z = g(z) ∑ᵢ zᵢ` has `E[Z] = ∑ᵢ ĝ({i})`, `Var(Z) ≤ E[Z²]`, `E[Z²] = n` (eq. (6)).

**Formalization Note.** Expectations are finite sums against the outcome probabilities
`fourierProb f` and `compProb f`; `Var(W)` is `∑ P(ω)(W(ω) − E[W])²`. A subset `S ⊆ [n]` is a
measured bit string `s` with `S = outSet s`. -/
theorem eq_5_6 (n : ℕ) (f : Qubits n → Bool) :
    (∀ s : Qubits n, fourierProb f (s, true) = fourierCoeff f (outSet s) ^ 2 / 2) ∧
    (∑ s : Qubits n, fourierProb f (s, true) = 1 / 2) ∧
    (∑ a : X n, fourierProb f a * fourierY a = influence f) ∧
    (∑ a : X n, fourierProb f a * (fourierY a - influence f) ^ 2 ≤
      ∑ a : X n, fourierProb f a * fourierY a ^ 2) ∧
    (∑ a : X n, fourierProb f a * fourierY a ^ 2 =
      2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2) ∧
    (2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * fourierCoeff f S ^ 2 ≤ 2 * n * influence f) ∧
    (∀ a : X n, compProb f a = if a.2 = f a.1 then 1 / 2 ^ n else 0) ∧
    (∑ a : X n, compProb f a * estZ a = ∑ i : Fin n, fourierCoeff f {i}) ∧
    (∑ a : X n, compProb f a * (estZ a - ∑ i : Fin n, fourierCoeff f {i}) ^ 2 ≤
      ∑ a : X n, compProb f a * estZ a ^ 2) ∧
    (∑ a : X n, compProb f a * estZ a ^ 2 = n) := by sorry

end QCopyMono

