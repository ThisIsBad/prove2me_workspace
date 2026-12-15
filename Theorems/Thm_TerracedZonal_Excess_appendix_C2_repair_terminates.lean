import Definitions.Def_TerracedZonal_Excess_Stage1

namespace TerracedZonal.Excess

/-- App. C.2, p. 21 (PDF 22): for every `N ≥ 3` a window minimizer exists; every repair move
strictly decreases `|diff|` (so at most `|diff₀|` iterations occur); along every run of the
loop from a minimizer an admissible move exists while `diff ≠ 0`; hence the loop ends with
`∑_k m_k = N - 2`. -/
theorem appendix_C2_repair_terminates (N : ℕ) (hN : 3 ≤ N) :
    (∃ m₀ : Pops N, IsPreRepair N m₀) ∧
    (∀ m m' : Pops N, RepairStep N m m' → |residual N m'| < |residual N m|) ∧
    (∀ m₀ : Pops N, IsPreRepair N m₀ → ∀ m : Pops N, Relation.ReflTransGen (RepairStep N) m₀ m →
      residual N m ≠ 0 → ∃ m' : Pops N, RepairStep N m m') ∧
    (∀ m₀ : Pops N, IsPreRepair N m₀ → ∃ m : Pops N,
      Relation.ReflTransGen (RepairStep N) m₀ m ∧ ∑ k, m k + 2 = N) := by sorry

end TerracedZonal.Excess

