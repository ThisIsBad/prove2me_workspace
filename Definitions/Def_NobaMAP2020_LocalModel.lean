import Definitions.Def_PerezBailout2018_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace NobaMAP2020.Local
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ}

/-- One-sided derivative from the right; no differentiability is assumed. -/
def rightSlope (w : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin w (Ioi x) x

/-- Assumption 4.3: retain both limiting derivative conditions as limits. -/
def TerminalPayoff (β : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ ConcaveOn ℝ (Ici 0) w ∧
  (∃ d₀ : ℝ, Tendsto (rightSlope w) (𝓝[>] (0:ℝ)) (𝓝 d₀) ∧ d₀ ≤ β) ∧
  (∃ dInf : ℝ, Tendsto (rightSlope w) atTop (𝓝 dInf) ∧ dInf ∈ Icc (0:ℝ) 1)

/-- Assumptions 4.1–4.2 in the existing stochastic-process model. -/
abbrev Standing (X : SpectrallyNegativeLevy P F) (δ : ℝ) : Prop :=
  PerezBailout2018.Standing X δ

/-- The discounted positive part of the actual continuous terminal flow,
not an abstract payoff functional. Real time is used in the source. -/
def terminalPositive (P : Measure Ω) (α : ℝ) (D : PerezBailout2018.Policy Ω)
    (w : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal
    (Real.exp (-α*t) * max (w (D.V t.toNNReal ω)) 0) ∂volume ∂P

/-- The negative part is kept separately so negative rewards cannot be
silently discarded by `ENNReal.ofReal`. -/
def terminalNegative (P : Measure Ω) (α : ℝ) (D : PerezBailout2018.Policy Ω)
    (w : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal
    (Real.exp (-α*t) * max (-(w (D.V t.toNNReal ω))) 0) ∂volume ∂P

/-- Equation (4.2), with α=q+r and both signs of terminal payoff retained.
The time-zero injection atom is included in the reused injection payment. -/
def value (P : Measure Ω) (q r β : ℝ) (D : PerezBailout2018.Policy Ω)
    (w : ℝ → ℝ) : EReal :=
  PerezBailout2018.policyValue P (q+r) β D +
    (r : EReal) * ((terminalPositive P (q+r) D w : EReal) -
                    (terminalNegative P (q+r) D w : EReal))

/-- The source requires finite expected discounted injection cost, not
merely an almost-sure finite cost. -/
def Admissible (X : SpectrallyNegativeLevy P F) (δ q r x : ℝ)
    (D : PerezBailout2018.Policy Ω) : Prop :=
  PerezBailout2018.IsAdmissible X δ (q+r) x D ∧
  PerezBailout2018.injectionPayment P (q+r) D < ⊤

/-- The value is taken over actual admissible physical controls. -/
def optimum (X : SpectrallyNegativeLevy P F) (δ q r β x : ℝ)
    (w : ℝ → ℝ) : EReal :=
  sSup {v | ∃ D : PerezBailout2018.Policy Ω, Admissible X δ q r x D ∧
    v = value P q r β D w}

end NobaMAP2020.Local
