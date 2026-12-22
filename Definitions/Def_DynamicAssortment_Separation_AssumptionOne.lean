import Mathlib
import Definitions.Def_DynamicAssortment_Separation_ChoiceModel
import Definitions.Def_DynamicAssortment_Separation_SeparationPolicy

namespace DynamicAssortment.Separation

/-- Domain of the inverse on an assortment `A`: purchase-probability vectors that are positive on
`A` and leave positive no-purchase probability, `{ρ | ρ_i > 0 (i ∈ A), ∑_{i ∈ A} ρ_i < 1}`. -/
def etaDomain {N : ℕ} (A : Finset (Fin N)) : Set (Fin N → ℝ) :=
  {ρ | (∀ i ∈ A, 0 < ρ i) ∧ ∑ i ∈ A, ρ i < 1}

/-- Assumption 1 (Identifiability, p. 393), in its per-assortment form on the test assortments,
with `eta A` the inverse of `p(A, ·)`:
1. `inverse`: `p_i(A_j, η(ρ)) = ρ_i` for `i ∈ A_j`, for every `ρ` in the domain;
2. `unique`: any `μ'` with `p_i(A_j, μ') = ρ_i` for all `i ∈ A_j` agrees with `η(ρ)` on `A_j`;
3. `locallyLipschitz`: `η` is Lipschitz (in the max-norm on `A_j`) on a neighbourhood of every
   point of the domain;
4. `lipschitz`: every `p(S, ·)`, `S ∈ 𝒮`, is Lipschitz (sup norms) with one constant `K`. -/
structure Identifiability {N : ℕ} (f : ℝ → ℝ) (C : ℕ)
    (eta : Finset (Fin N) → (Fin N → ℝ) → (Fin N → ℝ)) : Prop where
  inverse : ∀ j < numTests N C, ∀ ρ ∈ etaDomain (testAssortment N C j),
    ∀ i ∈ testAssortment N C j,
      choiceProb f (eta (testAssortment N C j) ρ) (testAssortment N C j) i = ρ i
  unique : ∀ j < numTests N C, ∀ ρ ∈ etaDomain (testAssortment N C j), ∀ μ' : Fin N → ℝ,
    (∀ i ∈ testAssortment N C j, choiceProb f μ' (testAssortment N C j) i = ρ i) →
      ∀ i ∈ testAssortment N C j, μ' i = eta (testAssortment N C j) ρ i
  locallyLipschitz : ∀ j < numTests N C, ∀ ρ ∈ etaDomain (testAssortment N C j),
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, ∀ ρ' ∈ etaDomain (testAssortment N C j),
      ∀ ρ'' ∈ etaDomain (testAssortment N C j),
        normOn (testAssortment N C j) (ρ' - ρ) < r →
        normOn (testAssortment N C j) (ρ'' - ρ) < r →
        normOn (testAssortment N C j)
            (eta (testAssortment N C j) ρ' - eta (testAssortment N C j) ρ'') ≤
          L * normOn (testAssortment N C j) (ρ' - ρ'')
  lipschitz : ∃ K : NNReal, ∀ S ∈ assortments N C,
    LipschitzWith K (fun ν : Fin N → ℝ => fun i => choiceProb f ν S i)

end DynamicAssortment.Separation
