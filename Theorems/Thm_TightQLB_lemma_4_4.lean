import Mathlib
import Definitions.Def_TightQLB_RecordingState

open QAlgorithms

namespace TightQLB

/-- **Lemma 4.4 (Growth bound)**, p.26 (PDF p.29), Eq. (34).

Bhateja, Esmaili, Mantri, *Tight Query Lower Bounds for Quantum Sampling, with an Application to
Certified Randomness*, arXiv:2610.06721 (version of sha256 00a999f1…).

"For 0 ≤ t < q, λ(Ψ_{t+1}) ≤ λ(Ψ_t) + 2√(t/N). Consequently,
λ(Ψ) ≤ λ̄_q := (2/√N) Σ_{t=0}^{q−1} √t ≤ (4/3) · q^{3/2}/√N."

**Formalization Note.** `B` is an experiment in the normal form of Lemma 3.2, `Ψ_t = B.stateFn t`
(indexed by `Fin (q + 1)`) and `Ψ = B.finalFn`. The three clauses are the step bound, the bound by
`λ̄_q` and the bound on `λ̄_q`. `q^{3/2}` is `Real.rpow`; `N = 2^n`; `n ≥ 1` is not needed. -/
theorem lemma_4_4 {n q : ℕ} {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
    (B : NormalForm n q (Qubits n × Bool) W E) :
    (∀ (t : ℕ) (h : t < q),
      lam (B.stateFn ⟨t + 1, by omega⟩) ≤
        lam (B.stateFn ⟨t, by omega⟩) + 2 * Real.sqrt ((t : ℝ) / (2 : ℝ) ^ n)) ∧
    lam B.finalFn ≤ 2 / Real.sqrt ((2 : ℝ) ^ n) * ∑ t ∈ Finset.range q, Real.sqrt (t : ℝ) ∧
    2 / Real.sqrt ((2 : ℝ) ^ n) * ∑ t ∈ Finset.range q, Real.sqrt (t : ℝ) ≤
      4 / 3 * (q : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt ((2 : ℝ) ^ n) := by sorry

end TightQLB

