import Mathlib
import Definitions.Def_NeedPersuasion_FirstBest_Model
import Definitions.Def_NeedPersuasion_FirstBest_Objects

namespace NeedPersuasion.FirstBest

theorem lemma_4 (M : Model) (hM : M.Standing) :
    (FiniteHWelfare M → ∃ p, IsNIEquilibrium M p) ∧
    (∀ p, IsNIEquilibrium M p → niDist M p ∈ PiSM M) ∧
    ((Summable (fun k => M.lam ^ k * M.uL k) ∧ 0 ≤ ∑' k, M.lam ^ k * M.uL k) →
      ∀ p, IsNIEquilibrium M p → p = 1) ∧
    ((Summable (fun k => M.lamH ^ k * M.uL k) ∧ ∑' k, M.lamH ^ k * M.uL k ≤ 0) →
      ∀ p, IsNIEquilibrium M p → p = 0) ∧
    (¬ (Summable (fun k => M.lam ^ k * M.uL k) ∧ 0 ≤ ∑' k, M.lam ^ k * M.uL k) →
      ¬ (Summable (fun k => M.lamH ^ k * M.uL k) ∧ ∑' k, M.lamH ^ k * M.uL k ≤ 0) →
      ∀ p, IsNIEquilibrium M p →
        p ∈ Set.Ioo (0 : ℝ) 1 ∧ HasSum (fun k => (M.lamL * p + M.lamH) ^ k * M.uL k) 0) := by sorry

end NeedPersuasion.FirstBest

