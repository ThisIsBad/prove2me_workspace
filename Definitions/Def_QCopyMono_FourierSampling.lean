import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_Influence

namespace QCopyMono

open QAlgorithms Matrix

/-! # The two one-copy measurements of the Fourier tester

P. Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), proof of Proposition 1, pp.7–8.

**Formalization Note.** The `n + 1` qubits of one copy are `X n = Qubits n × Bool`, the last
qubit (the function value) being the `Bool`. `H^{⊗(n+1)}` has entries
`⟨s, b| H^{⊗(n+1)} |x, c⟩ = 2^{-(n+1)/2} (−1)^{s·x + b c}`. A computational-basis outcome
`(s, b)` has probability `|⟨s, b| H^{⊗(n+1)} |ψ_f⟩|²`, and `s` is read as the set
`S = {i : sᵢ = 1}`. Outcome laws are given by their probability mass functions on the finite
outcome set, so expectations are finite sums. -/

/-- The Hadamard transform `H^{⊗(n+1)}` on one copy. -/
noncomputable def hadMat (n : ℕ) : Matrix (X n) (X n) ℂ :=
  fun a b => (((Real.sqrt (2 ^ (n + 1)))⁻¹ : ℝ) : ℂ) *
    ((sgn (dotBits a.1 b.1 + (a.2 && b.2)) : ℝ) : ℂ)

/-- p.7: "Apply `H^{⊗(n+1)}` to a quantum function state and measure in the computational
basis": the probability of outcome `(s, b)`. -/
noncomputable def fourierProb {n : ℕ} (f : Qubits n → Bool) (a : X n) : ℝ :=
  Complex.normSq ((hadMat n *ᵥ fnState f) a)

/-- The set `S = {i : sᵢ = 1}` read off the first `n` measured qubits. -/
def outSet {n : ℕ} (s : Qubits n) : Finset (Fin n) :=
  Finset.univ.filter fun i => s i = true

/-- p.8: "Define `Y = 2|S|` when the last qubit is 1, and `Y = 0` otherwise." -/
def fourierY {n : ℕ} (a : X n) : ℝ :=
  if a.2 then 2 * ((outSet a.1).card : ℝ) else 0

/-- p.8: measuring `|ψ_f⟩` in the computational basis: the probability of outcome `(x, c)`. -/
noncomputable def compProb {n : ℕ} (f : Qubits n → Bool) (a : X n) : ℝ :=
  Complex.normSq (fnState f a)

/-- p.8: `Z := g(z) ∑ᵢ zᵢ` for the labeled example `(z, g(z))` in the sign representation, read
from the computational-basis outcome `(x, c)` as `z = (−1)^x` and `g(z) = (−1)^c`. -/
def estZ {n : ℕ} (a : X n) : ℝ :=
  sgn a.2 * ∑ i : Fin n, sgn (a.1 i)

end QCopyMono
