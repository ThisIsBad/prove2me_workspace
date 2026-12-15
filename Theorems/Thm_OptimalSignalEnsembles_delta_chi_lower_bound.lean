import Mathlib
import Definitions.Def_pme_quantum_basics
import Definitions.Def_OptimalSignalEnsembles_IsEnsemble
import Definitions.Def_OptimalSignalEnsembles_holevoChi

open ProjectiveMeasurementEquilibration

namespace OptimalSignalEnsembles

/-- **Lower bound on `Δχ`**, eq. (14). Let `(p, ρ)` be a finite ensemble of density matrices with
average state `ρ̄` and Holevo quantity `χ`, let `ρ₀` be a density matrix and `0 ≤ η ≤ 1`. The
*modified ensemble* has members `ρ₀, ρ₁, …, ρₙ` with weights `η, (1 − η)p₁, …, (1 − η)pₙ`; its
average state is `ρ′ = (1 − η)ρ̄ + ηρ₀` (11) and its Holevo quantity is `χ′`. Then
`Δχ = χ′ − χ ≥ η (D(ρ₀‖ρ′) − χ)`.

Schumacher–Westmoreland, *Optimal signal ensembles*, arXiv:quant-ph/9912122v1, eqs. (11)–(14), p.6.

**Formalization Note.** The modified ensemble is indexed by `Fin (n + 1)`, the new member `ρ₀`
at index `0` (`Fin.cons`). The inequality is in `EReal`; for `η > 0` it forces
`D(ρ₀‖ρ′) < ⊤`. At `η = 0` both sides are `0` (`EReal` has `0 * ⊤ = 0`), so the endpoint is
included. -/
theorem delta_chi_lower_bound {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (p : Fin n → ℝ) (ρ : Fin n → Matrix d d ℂ) (hens : IsEnsemble {σ | IsDensityMatrix σ} p ρ)
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsDensityMatrix ρ₀) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    (η : EReal) * (relEntropy ρ₀ (((1 - η : ℝ) : ℂ) • avgState p ρ + ((η : ℝ) : ℂ) • ρ₀) -
        (holevoChi p ρ : EReal)) ≤
      ((holevoChi (Fin.cons η (fun k => (1 - η) * p k) : Fin (n + 1) → ℝ)
          (Fin.cons ρ₀ ρ : Fin (n + 1) → Matrix d d ℂ) - holevoChi p ρ : ℝ) : EReal) := by sorry

end OptimalSignalEnsembles

