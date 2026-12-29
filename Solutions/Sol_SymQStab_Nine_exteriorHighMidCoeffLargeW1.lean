import Definitions.Def_SymQStabSpec
import Definitions.Def_SymQStabStructure
import Theorems.Thm_SymQStab_Nine_exteriorHigh

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem solution :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  intro N g ρ hb hB hm hd _ _ _ h1 h2
  exact SymQStab.Nine.exteriorHigh N g ρ hb hB hm hd h1 h2
