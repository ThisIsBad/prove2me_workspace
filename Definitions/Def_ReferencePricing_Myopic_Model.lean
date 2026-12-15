import Mathlib

namespace ReferencePricing.Myopic

/-- Demand `D(p, r) = D(p, p) + R(r - p, r)` (Popescu–Wu 2007, p. 415): base demand `d p = D(p, p)`
plus the reference effect `R x r` evaluated at the perceived gain `x = r - p`. -/
def demand (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (p r : ℝ) : ℝ :=
  d p + R (r - p) r

/-- Short-term profit `Π(p, r) = p D(p, r)` with unit cost `c = 0` (p. 417). -/
def profit (d : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (p r : ℝ) : ℝ :=
  p * demand d R p r

/-- Base profit `π(p) = Π(p, p) = p D(p, p)` (p. 417). -/
def baseProfit (d : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * d p

/-- Reference profit `Π^R(p, r) = p R(r - p, r)` (p. 417). -/
def refProfit (R : ℝ → ℝ → ℝ) (p r : ℝ) : ℝ :=
  p * R (r - p) r

/-- Slope of the reference effect at zero gain, `λ(r) = R_x(0, r)` (p. 417). -/
noncomputable def refSlope (R : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (fun x => R x r) 0

/-- Reference price formation (1), p. 417: `r_0` given and `r_{t+1} = α r_t + (1 - α) p_t`
for the price sequence `p`. -/
def refPath (α r₀ : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => α * refPath α r₀ p t + (1 - α) * p t

end ReferencePricing.Myopic
