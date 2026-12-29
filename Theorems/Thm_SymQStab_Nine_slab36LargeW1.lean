import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab36LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 9 / 10 ≤ ρ → ρ ≤ 15 / 16 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry

