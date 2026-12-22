import Mathlib
import Definitions.Def_EditPRC_Boost_SelfMatching

open Classical

namespace EditPRC.Boost

/-- **Theorem 3.16 ([HS21]).** For every finite alphabet `Γ` there is a constant `C` such that for
every `ε` some unit-cost real-RAM program, given `s ∈ Γ^n` and `s' ∈ Γ^{n'}` only, halts
within `C n²/√ε + C` steps and outputs a matching (a partial injection from positions of `s` to
positions of `s'`) with the following property: whenever `s` is `ε`-self-matching and `s'` arises
from `s` by `d_d` deletions and `d_i ≤ n` insertions, at least a `1 − δ − 3√ε` fraction of the
`n` symbols of `s` are matched to their own copies in `s'`, where `δ = (d_d + d_i)/n`. -/
theorem theorem_3_16 (Γ : Type) [Fintype Γ] :
    ∃ C : ℝ, ∀ ε : ℝ, ∃ R : SmaleNinth.RAMProgram,
      ∀ (n n' : ℕ) (s : Fin n → Γ) (s' : Fin n' → Γ) (dd di : ℕ) (surv : Finset (Fin n))
        (emb : Fin n → Fin n'),
        IsSelfMatching ε s → IsInsDel s s' dd di surv emb → di ≤ n →
        ∃ t : ℕ, (t : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.sqrt ε + C ∧
          SmaleNinth.RAMHaltedWith R (SmaleNinth.RAMRun R (ramInput2 s s') t) true ∧
          (∀ i₁ i₂ j : ℕ, i₁ < n → i₂ < n → j < n' →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₁ j →
            RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t) i₂ j → i₁ = i₂) ∧
          (1 - ((dd : ℝ) + di) / n - 3 * Real.sqrt ε) * n ≤
            ((surv.filter (fun i : Fin n => RAMMatches (SmaleNinth.RAMRun R (ramInput2 s s') t)
              (i : ℕ) (emb i : ℕ))).card : ℝ) := by sorry

end EditPRC.Boost

