import Mathlib
import Definitions.Def_TightQLB_RecordingState

open QAlgorithms

namespace TightQLB

/-- **Lemma 4.3 (Score bound)**, p.24 (PDF p.27), Eq. (30).

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…).

"Let Ψ be the final state of the experiment, let Ψ_z = Π_zΨ be its output-z branches, and let
λ = λ(Ψ). Then B(A) ≤ 3 − 2/N + 2λ + 2(1 − 1/N)λ² − 2(1 − 1/N) Σ_z ‖(D_z − I)Ψ_z‖²."

**Formalization Note.** `B` is an experiment in the normal form of Lemma 3.2; `λ` is evaluated on the
whole final state `B.finalFn`, and the last sum on the branches `B.branchFn z`. `N = 2^n`;
`n ≥ 1` is not needed. -/
theorem lemma_4_3 {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (B : NormalForm n q (Qubits n × Bool) W E) :
    B.score ≤ 3 - 2 / (2 : ℝ) ^ n + 2 * lam B.finalFn
        + 2 * (1 - 1 / (2 : ℝ) ^ n) * lam B.finalFn ^ 2
        - 2 * (1 - 1 / (2 : ℝ) ^ n) *
          ∑ z, nsq (bOpAdj z (bOp z (B.branchFn z)) - B.branchFn z) := by sorry

end TightQLB

