import Definitions.Def_StationarityTest_Pauli

open Matrix

namespace StationarityTest.Supplement

/-!
# Reduced states on sets of sites, von Neumann entropy and mutual information

T. Bergamaschi, *The stationarity test: a framework for learning quantum many-body systems from
their thermal states*, arXiv:2610.01074 (held file sha256 0b7e46fb…), Theorem 1.12 and footnote 4,
p.8; Lemma B.2 and (268)–(269), p.61.

**Formalization Note.** The system is `n` sites (`Fin n`) of `q` qubits, with Hilbert space the
functions on `QAlgorithms.Qubits (n * q)` (qubit `j` of site `i` is wire `finProdFinEquiv (i, j)`,
as in `StationarityTest.Pauli`). For a set of sites `A ⊆ [n]`, the subsystem `A` has computational
basis `A → Fin q → Bool`, and `σ_A = tr_{Ā}[σ]` is the partial trace over the sites of
`Ā = [n] \ A`: `(σ_A)_{a a'} = Σ_e σ_{(a,e),(a',e)}`. The entropy is the von Neumann entropy
`S(ρ) = −tr ρ log ρ` with the natural logarithm (the paper's (268) expands
`D(α‖ρ_G) = −S + β tr[Gα] + log tr e^{−βG}`, which holds only for the natural logarithm),
computed with Mathlib's continuous functional calculus; `0 log 0 = 0` because `Real.log 0 = 0`.
The mutual information is footnote 4: `I(A : Ā)_σ := S(σ_A) + S(σ_Ā) − S(σ)`.
-/

variable {n q : ℕ}

/-- The computational-basis string of all `n * q` qubits whose sites in `A` read `a` and whose
sites in `Aᶜ` read `e`. -/
def glue (A : Finset (Fin n)) (a : ↥A → Fin q → Bool) (e : ↥(Aᶜ) → Fin q → Bool) :
    QAlgorithms.Qubits (n * q) :=
  fun w =>
    if h : (finProdFinEquiv.symm w).1 ∈ A then a ⟨(finProdFinEquiv.symm w).1, h⟩ (finProdFinEquiv.symm w).2
    else e ⟨(finProdFinEquiv.symm w).1, Finset.mem_compl.mpr h⟩ (finProdFinEquiv.symm w).2

/-- The reduced state `σ_A = tr_{Ā}[σ]` on the sites of `A`: the partial trace over the sites of
the complement `Ā = [n] \ A`. -/
noncomputable def reducedState (A : Finset (Fin n)) (σ : Op n q) :
    Matrix (↥A → Fin q → Bool) (↥A → Fin q → Bool) ℂ :=
  Matrix.of fun a a' => ∑ e : ↥(Aᶜ) → Fin q → Bool, σ (glue A a e) (glue A a' e)

/-- The von Neumann entropy `S(ρ) = −tr[ρ log ρ]` in nats (natural logarithm), as
`Re tr f(ρ)` with `f(x) = −x log x` applied by the continuous functional calculus. -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  (cfc (fun x : ℝ => -(x * Real.log x)) ρ).trace.re

/-- Footnote 4, p.8: the quantum mutual information `I(A : Ā)_σ := S(σ_A) + S(σ_Ā) − S(σ)`
between a set of sites `A` and its complement `Ā = [n] \ A`. -/
noncomputable def mutualInfo (A : Finset (Fin n)) (σ : Op n q) : ℝ :=
  vnEntropy (reducedState A σ) + vnEntropy (reducedState Aᶜ σ) - vnEntropy σ

end StationarityTest.Supplement
