import Mathlib

namespace OptimalSignalEnsembles

/-- `IsEnsemble A p ρ`: `(p, ρ)` is a **finite ensemble of `A`-states** — the weights are a
probability vector (`pₖ ≥ 0`, `∑ₖ pₖ = 1`) and every member `ρₖ` lies in the set `A`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, Sec. 1, p.1
("Alice prepares the system in the signal state ρ_k with probability p_k") and Sec. 2, p.3
("an ensemble of signal states in the available set A").

**Formalization Note.** Ensembles are indexed by `Fin n` for some `n : ℕ`; this covers every
finite index set. Zero weights are allowed (a member with `pₖ = 0` plays no role). With
`A = {σ | IsDensityMatrix σ}` this is an arbitrary finite ensemble of density matrices. -/
def IsEnsemble {d : Type} {n : ℕ} (A : Set (Matrix d d ℂ)) (p : Fin n → ℝ)
    (ρ : Fin n → Matrix d d ℂ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ ∀ k, ρ k ∈ A

end OptimalSignalEnsembles
