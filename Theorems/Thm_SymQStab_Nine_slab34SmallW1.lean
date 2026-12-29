import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab34SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 41 / 50 ≤ ρ → ρ ≤ 17 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry

