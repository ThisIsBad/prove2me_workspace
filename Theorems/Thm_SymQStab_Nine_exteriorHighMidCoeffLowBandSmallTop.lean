import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)


theorem SymQStab.Nine.exteriorHighMidCoeffLowBandSmallTop :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 7 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 99 / 100 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry

