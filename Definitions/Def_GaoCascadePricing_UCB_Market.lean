import Definitions.Def_GaoCascadePricing_UCB_Cascade

open scoped BigOperators

namespace GaoCascadePricing.UCB

/-- Public market data: positive product and price counts and ordered nonnegative prices. -/
structure Market (J K : ℕ) where
  products_pos : 0 < J
  prices_pos : 0 < K
  price : Fin K → ℝ
  price_nonneg : ∀ k, 0 ≤ price k
  price_strictMono : StrictMono price

/-- Maximum of finitely many nonnegative prices on the chosen vector. -/
noncomputable def priceNorm {J K : ℕ} (M : Market J K) (p : Action J K) : ℝ :=
  sSup (Set.range fun j => |M.price (p j)|)

noncomputable def largestPrice {J K : ℕ} (M : Market J K) : ℝ :=
  M.price ⟨K - 1, by have := M.prices_pos; omega⟩

/-- Expected revenue, the expansion of the backward revenue recursion. -/
noncomputable def revenue {J K : ℕ} (M : Market J K) (θ : Cascade J K)
    (p : Action J K) : ℝ :=
  ∑ j, reach θ p j * θ.beta j (p j) * θ.alpha j (p j) * M.price (p j)

/-- Finite nonempty feasible set; its supremum is attained. -/
noncomputable def optimalRevenue {J K : ℕ} (M : Market J K) (θ : Cascade J K) : ℝ :=
  sSup (Set.range (revenue M θ))

noncomputable def betaLower {J K : ℕ} (θ : Cascade J K) : ℝ :=
  sInf (Set.range fun jk : Fin J × Fin K => θ.beta jk.1 jk.2)

noncomputable def betaUpper {J K : ℕ} (θ : Cascade J K) : ℝ :=
  sSup (Set.range fun jk : Fin J × Fin K => θ.beta jk.1 jk.2)

noncomputable def alphaUpper {J K : ℕ} (θ : Cascade J K) : ℝ :=
  sSup (Set.range fun jk : Fin J × Fin K => θ.alpha jk.1 jk.2)

/-- Extended nonnegative reciprocals preserve boundary parameters, with 1/0 = infinity. -/
noncomputable def regretCoefficient {J K : ℕ} (θ : Cascade J K) : ENNReal :=
  min (ENNReal.ofReal (betaLower θ))⁻¹
    (min (ENNReal.ofReal (1 - betaUpper θ))⁻¹
      (ENNReal.ofReal (betaLower θ * (1 - alphaUpper θ)))⁻¹)

end GaoCascadePricing.UCB
