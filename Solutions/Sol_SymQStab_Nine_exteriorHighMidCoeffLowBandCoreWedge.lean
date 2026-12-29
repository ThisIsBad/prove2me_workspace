import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Nine_exteriorHigh

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)


theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 3 / 4 →
      (∀ i : Fin N, fc g {i} < 33 / 100 - 11 / 10 * (ρ - 15 / 16)) →
      (∃ i : Fin N, 1 / 6 + 2 * (ρ - 15 / 16) < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 1939 / 2000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hb hB hm hd _ _ _ _ h1 h2
  exact SymQStab.Nine.exteriorHigh N g ρ hb hB hm hd h1 (lt_of_le_of_lt h2 (by norm_num))
