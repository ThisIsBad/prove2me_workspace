import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab35SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 17 / 20 ≤ ρ → ρ ≤ 9 / 10 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry

