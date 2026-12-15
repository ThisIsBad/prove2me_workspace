import Mathlib
import Definitions.Def_ReplicableDecisions_forcedDist
import Definitions.Def_ReplicableDecisions_profileValues

namespace ReplicableDecisions

/-- **Theorem 3.2 (Exact binary profiles), the value clauses.** Chen, *Replicable Decisions in Finite
Experiments*, STOC 2027 submission (sha256 52d181db…), Theorem 3.2, p.11 (PDF p.13). Let
`D = dist_G(A₀, A₁)`. If `D < ∞` and `k = ⌈D/2⌉`, then `Φ(G) = 1/(k + 1)` and `Ψ(G) = 1/k`. If
`3 ≤ D < ∞`, then `Λ(G) = 1/(k − 1)`; if `D ≤ 2`, no neighborhood-correct selector exists. If `D = ∞`,
all three profiles are zero.

**Formalization Note.** `G` is an arbitrary graph on the models, and forced classes may be empty (then
`D = ∞`). Each value is `IsLeast` of the program's value set, so attainment is part of the statement.
`k − 1` is a real subtraction. The last sentence of the theorem, the `O(M + |E|)` construction time, is
not formalized: the paper fixes no machine model for it. -/
theorem theorem_3_2 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty) :
    (∀ D : ℕ, forcedDist G Γ false true = D →
      IsLeast (phiValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) + 1)) ∧
        IsLeast (psiValues G Γ) (1 / (⌈(D : ℝ) / 2⌉₊ : ℝ)) ∧
        (3 ≤ D → IsLeast (lambdaValues G Γ) (1 / ((⌈(D : ℝ) / 2⌉₊ : ℝ) - 1))) ∧
        (D ≤ 2 → ¬ ∃ f : ι → Bool, NeighborhoodCorrect G Γ f)) ∧
      (forcedDist G Γ false true = ⊤ →
        IsLeast (phiValues G Γ) 0 ∧ IsLeast (psiValues G Γ) 0 ∧ IsLeast (lambdaValues G Γ) 0) := by sorry

end ReplicableDecisions

