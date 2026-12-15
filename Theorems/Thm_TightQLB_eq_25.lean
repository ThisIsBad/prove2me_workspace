import Mathlib
import Definitions.Def_TightQLB_RecordingState
open QAlgorithms

namespace TightQLB

/-- **§4.1, Eq. (25) (degree bound)**, p.24 (PDF p.27).

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…).

"By induction on t, (Ψ_t)_S = 0 whenever |S| > t, hence ⟨Φ, DΦ⟩ ≤ t ‖Φ‖² (25) for every Φ that is
obtained from Ψ_t by applying operators that act pointwise, such as P^c_x or Π_z."

**Formalization Note.** `B` is an experiment in the normal form of Lemma 3.2 and `Ψ_t = B.stateFn t`.
"Obtained from `Ψ_t` by applying operators that act pointwise" is `pw T Ψ_t` for an arbitrary matrix
`T` on `H = A ⊗ E` (a composition of pointwise operators is pointwise; `T = 1` gives `Ψ_t`).
`⟨Φ, DΦ⟩` is real, and its real part is taken. `n ≥ 1` is not needed. -/
theorem eq_25 {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (B : NormalForm n q (Qubits n × Bool) W E) (t : Fin (q + 1)) :
    (∀ S : Finset (Qubits n), (t : ℕ) < S.card → coeff (B.stateFn t) S = 0) ∧
    (∀ T : Matrix (Reg (Qubits n × Bool) W × E) (Reg (Qubits n × Bool) W × E) ℂ,
      (ip (pw T (B.stateFn t)) (Dop (pw T (B.stateFn t)))).re ≤
        (t : ℝ) * nsq (pw T (B.stateFn t))) := by sorry

end TightQLB

