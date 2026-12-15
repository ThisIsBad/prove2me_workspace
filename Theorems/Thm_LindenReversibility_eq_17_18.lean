import Mathlib
import Definitions.Def_QAlgorithms_Defs_Information
import Definitions.Def_QAlgorithms_Defs_Measurement
import Definitions.Def_LindenReversibility_liftB
import Definitions.Def_LindenReversibility_liftC
import Definitions.Def_LindenReversibility_IsKrausFamily
import Definitions.Def_LindenReversibility_entA

open QAlgorithms (act traceRight pureDensity)
open scoped Matrix ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eqs. (17)–(18), p.3:
when Bob measures, before he communicates, Alice's average state is unchanged,
`ρ^A = ∑_k p_k ρ^A_k` (17), and therefore ("the convexity [concavity] of entropy")
`S(ρ^A) ≥ ∑_k p_k S(ρ^A_k)` (18). The same holds for a measurement by Claire.

Clauses 1–2 are (17) and (18) for Bob, clauses 3–4 for Claire.

**Formalization Note.** Alice is the first factor `A`; `ρ^A = Tr_{BC}` (`traceRight`). A
measurement is a complete family `K_k` (`IsKrausFamily`) on Bob's `B` (resp. Claire's `C`).
With `φ_k = (1 ⊗ K_k ⊗ 1) ψ`, (17) is stated for the unnormalized branches,
`Tr_{BC} |φ_k⟩⟨φ_k| = p_k ρ^A_k`; in (18), `p_k = ‖φ_k‖²` and `S(ρ^A_k)` is `entA` of the
normalized branch `φ_k / ‖φ_k‖`, in `ℝ≥0∞`. -/
theorem eq_17_18 {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1) :
    (∀ (n : ℕ) (K : Fin n → Matrix B B ℂ), IsKrausFamily K →
      ∑ k, traceRight (pureDensity (act (liftB (K k)) ψ)) = traceRight (pureDensity ψ)) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix B B ℂ), IsKrausFamily K →
      ∑ k, ENNReal.ofReal (‖act (liftB (K k)) ψ‖ ^ 2) *
          entA ((‖act (liftB (K k)) ψ‖⁻¹ : ℝ) • act (liftB (K k)) ψ) ≤ entA ψ) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix C C ℂ), IsKrausFamily K →
      ∑ k, traceRight (pureDensity (act (liftC (K k)) ψ)) = traceRight (pureDensity ψ)) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix C C ℂ), IsKrausFamily K →
      ∑ k, ENNReal.ofReal (‖act (liftC (K k)) ψ‖ ^ 2) *
          entA ((‖act (liftC (K k)) ψ‖⁻¹ : ℝ) • act (liftC (K k)) ψ) ≤ entA ψ) := by sorry

end LindenReversibility

