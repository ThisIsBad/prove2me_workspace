import Mathlib
import Definitions.Def_EditPRC_Boost_Machine
import Definitions.Def_EditPRC_Boost_SelfMatching

namespace EditPRC.Boost

/-- **Proposition 3.15.** (1) For every finite alphabet `Γ` there is a constant `C` such that for
every `ε` some unit-cost real-RAM program decides, on every `s ∈ Γ^n`, whether `s` is
`ε`-self-matching within `C n² + C` steps. (2) If `|Γ| ≥ 2e²ε^{−2}` and a distribution `μ` on
`Γ^n` gives the event "`ε`-self-matching" a probability within `a` of its probability under the
uniform distribution (the advantage of the checking algorithm is at most `a = 1/f(λ)`), then
under `μ` the string is `ε`-self-matching with probability at least `1 − 2^{−εn} − a`. -/
theorem proposition_3_15 :
    (∀ (Γ : Type) [Fintype Γ], ∃ C : ℕ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n : ℕ) (s : Fin n → Γ), ∃ b : Bool,
        SmaleNinth.RAMDecidesInTime R (ramInput1 s) (C * n ^ 2 + C) b ∧
        (b = true ↔ IsSelfMatching ε s)) ∧
    (∀ (Γ : Type) [Fintype Γ] (ε : ℝ),
      2 * Real.exp 2 * ε ^ (-2 : ℤ) ≤ (Fintype.card Γ : ℝ) →
      ∀ (n : ℕ) (μ : PMF (Fin n → Γ)) (a : ℝ),
        |(μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal -
            unifProb (fun s : Fin n → Γ => IsSelfMatching ε s)| ≤ a →
        1 - (2 : ℝ) ^ (-(ε * n)) - a ≤ (μ.toOuterMeasure {s | IsSelfMatching ε s}).toReal) := by sorry

end EditPRC.Boost

