import Definitions.Def_SymQStabSpec

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp Sq)

theorem SymQStab.Nine.intervalInterpolationMid :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
      ∀ q : ℝ, 2 ≤ q → q ≤ 3 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  sorry

