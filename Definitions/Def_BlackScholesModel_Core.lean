import Mathlib

namespace BlackScholesModel

open Real MeasureTheory

/-- The standard normal cumulative distribution function
`N(x) = (1/√(2π)) ∫_{-∞}^x e^{-z²/2} dz`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * ∫ z in Set.Iic x, Real.exp (-z ^ 2 / 2)

/-- The standard normal probability density function `N'(x) = (1/√(2π)) e^{-x²/2}`. -/
noncomputable def stdNormalPDF (x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)

/-- `d₊ = (ln(S/K) + (r + σ²/2) τ) / (σ √τ)`, where `τ = T - t` is the time to maturity. -/
noncomputable def dPlus (S K r σ τ : ℝ) : ℝ :=
  (Real.log (S / K) + (r + σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ)

/-- `d₋ = d₊ - σ √τ`. -/
noncomputable def dMinus (S K r σ τ : ℝ) : ℝ :=
  dPlus S K r σ τ - σ * Real.sqrt τ

/-- Black–Scholes price at time `t` of a European call with strike `K`, expiry `T`,
risk-free rate `r` and volatility `σ`, on a non-dividend-paying stock with spot price `S`:
`C(S, t) = N(d₊) S - N(d₋) K e^{-r(T-t)}`. -/
noncomputable def callPrice (K r σ T : ℝ) (S t : ℝ) : ℝ :=
  stdNormalCDF (dPlus S K r σ (T - t)) * S
    - stdNormalCDF (dMinus S K r σ (T - t)) * K * Real.exp (-r * (T - t))

/-- Black–Scholes price at time `t` of the corresponding European put:
`P(S, t) = N(-d₋) K e^{-r(T-t)} - N(-d₊) S`. -/
noncomputable def putPrice (K r σ T : ℝ) (S t : ℝ) : ℝ :=
  stdNormalCDF (-dMinus S K r σ (T - t)) * K * Real.exp (-r * (T - t))
    - stdNormalCDF (-dPlus S K r σ (T - t)) * S

/-- Forward-form `d₊ = (ln(F/K) + σ² τ / 2) / (σ √τ)` (Black '76 parameters). -/
noncomputable def dPlusFwd (F K σ τ : ℝ) : ℝ :=
  (Real.log (F / K) + σ ^ 2 * τ / 2) / (σ * Real.sqrt τ)

/-- Forward-form `d₋ = d₊ - σ √τ`. -/
noncomputable def dMinusFwd (F K σ τ : ℝ) : ℝ :=
  dPlusFwd F K σ τ - σ * Real.sqrt τ

/-- Call value in the alternative (Black '76) formulation:
`C(F, τ) = D [N(d₊) F - N(d₋) K]`, with discount factor `D` and forward price `F`. -/
noncomputable def callPriceFwd (D F K σ τ : ℝ) : ℝ :=
  D * (stdNormalCDF (dPlusFwd F K σ τ) * F - stdNormalCDF (dMinusFwd F K σ τ) * K)

/-- Put value in the alternative (Black '76) formulation:
`P(F, τ) = D [N(-d₋) K - N(-d₊) F]`. -/
noncomputable def putPriceFwd (D F K σ τ : ℝ) : ℝ :=
  D * (stdNormalCDF (-dMinusFwd F K σ τ) * K - stdNormalCDF (-dPlusFwd F K σ τ) * F)

/-- Risk-neutral terminal stock price, as a function of a standard normal sample `z`:
`S_T = S exp((r - σ²/2) τ + σ √τ z)`. -/
noncomputable def terminalPrice (S r σ τ : ℝ) (z : ℝ) : ℝ :=
  S * Real.exp ((r - σ ^ 2 / 2) * τ + σ * Real.sqrt τ * z)

end BlackScholesModel
