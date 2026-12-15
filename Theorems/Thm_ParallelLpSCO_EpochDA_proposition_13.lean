import Mathlib
import Definitions.Def_ParallelLpSCO_EpochDA_Basics
import Definitions.Def_ParallelLpSCO_EpochDA_Algorithms

open MeasureTheory

namespace ParallelLpSCO.EpochDA

/-- Proposition 13 (p. 63). For every admissible `C_p` there is a constant `C` such that, under
Problem 1 and with `ρ = r`, Algorithm 9 is a `(ϕ, λ)`-ball optimization oracle for `f̂_ρ` (local
minimization over `B_p(x̄, r)`), its `2T` queries (one parallel round) are at most
`C L^p / (λ ϕ^{p−1})`, and so are its Bregman proximal updates. -/
theorem proposition_13 (p : ℝ) (hp : 2 ≤ p) (Cp : ℝ) (hCp : alg9CpMin p ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ) (f : Vec d → ℝ), ConvexOn ℝ Set.univ f → ∀ (L : ℝ), 0 < L →
      ∀ (g : Oracle d), Measurable (Function.uncurry g) → IsGradOracle p L f g →
      ∀ (xbar : Vec d) (r lam phi : ℝ), 0 < r → 0 < lam → 0 < phi →
      ∀ xstar : Vec d, IsBallProx p (fHat p r f) Set.univ r lam xbar xstar →
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (ξ : ℕ → Ω → Vec d) (U : ℕ → Ω → unitInterval), IsAlg9SampleLaw p r P ξ U →
          BallOracleGuarantee p (fHat p r f) lam phi xbar xstar P fun ω =>
            alg9Output p r lam phi L Cp xbar (fun i => ξ i ω)
              (fun i => g (xbar + ξ i ω) (U i ω))) ∧
        (alg9Queries p L lam phi Cp : ℝ) ≤ C * (L ^ p / (lam * phi ^ (p - 1))) ∧
        (alg9Updates p L lam phi Cp : ℝ) ≤ C * (L ^ p / (lam * phi ^ (p - 1))) := by sorry

end ParallelLpSCO.EpochDA

