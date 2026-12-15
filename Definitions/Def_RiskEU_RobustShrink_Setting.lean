import Mathlib

namespace RiskEU.RobustShrink

/-- The fixed market and preference parameters in the closed-form analysis. -/
structure Params where
  N : ℕ
  gamma : ℝ
  sigmaG2 : ℝ
  psi2 : ℝ
  muG : ℝ
  lam : ℝ

/-- Assumption 1's stock count, the positive risk and covariance parameters, and (20)'s weight. -/
def Params.Standing (p : Params) : Prop :=
  2 ≤ p.N ∧ 0 < p.gamma ∧ 0 < p.sigmaG2 ∧ 0 ≤ p.psi2 ∧ 0 ≤ p.lam

/-- The polynomial C(T,N,ψ²) following (19), with real arithmetic throughout. -/
def C (T N : ℕ) (psi2 : ℝ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := N
  (2 * t * psi2 + n - 1) *
    (n^4 + n^3*t - 3*n^3 - 4*n^2*t^2 + 22*n^2*t - 31*n^2 + n*t^3 -
      7*n*t^2 + 13*n*t - 5*n + t^4 - 12*t^3 + 53*t^2 - 100*t + 70) +
    t^2 * psi2^2 *
    (n^3 + 2*n^2*t - 6*n^2 - 7*n*t^2 + 40*n*t - 53*n +
      4*t^3 - 34*t^2 + 88*t - 70)

/-- Coefficient a₁ of the OOSU variance polynomial, (16). -/
noncomputable def Params.a1 (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  t^2 * (t - 2) * C T p.N p.psi2 /
    (2 * p.gamma^2 * (t - n)^2 * (t - n - 1)^2 * (t - n - 2) *
      (t - n - 3)^2 * (t - n - 5) * (t - n - 7))

/-- Coefficient a₂ of the OOSU variance polynomial, (17). -/
noncomputable def Params.a2 (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  (-2 * p.psi2 * t^2 * (t - 2) * (t + n - 3 + 2*t*p.psi2)) /
    (p.gamma^2 * (t - n) * (t - n - 1)^2 * (t - n - 3) * (t - n - 5))

/-- Coefficient a₃ of the OOSU variance polynomial, (18). -/
noncomputable def Params.a3 (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  p.psi2 / p.gamma^2 *
    (2*t*(n + 1) + t^2*(t - n - 3 + 2*(t - n)*p.psi2)) /
      ((t - n)*(t - n - 1)^2*(t - n - 3)) +
  p.sigmaG2 *
    (t*(t - 2)*(t + n - 3)*(t*p.psi2 + n - 1)) /
      ((t - n)*(t - n - 1)^2*(t - n - 3)*(t - n - 5))

/-- Coefficient a₄ of the OOSU variance polynomial, (19). -/
noncomputable def Params.a4 (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  (-2*p.sigmaG2*p.psi2*t*(t - 2)) /
    ((t - n - 1)^2*(t - n - 3))

/-- OOSU variance of the sample global-minimum-variance portfolio, (14). -/
noncomputable def Params.varGMV (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  p.sigmaG2*p.psi2/(t - n - 1) +
    p.gamma^2*p.sigmaG2^2*(n - 1)*(t - 2) /
      (2*(t - n - 1)^2*(t - n - 3))

/-- The fourth-degree OOSU variance increment, (15). -/
noncomputable def Params.Delta (p : Params) (T : ℕ) (kappa : ℝ) : ℝ :=
  p.a1 T*kappa^4 + p.a2 T*kappa^3 + p.a3 T*kappa^2 + p.a4 T*kappa

/-- The closed-form OOSU variance in Proposition 1, (13)–(19). -/
noncomputable def Params.oosuVar (p : Params) (T : ℕ) (kappa : ℝ) : ℝ :=
  p.varGMV T + p.Delta T kappa

/-- OOSU mean of the sample global-minimum-variance portfolio, (IA1). -/
noncomputable def Params.meanGMV (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  p.muG - p.gamma/2 * (t - 2)/(t - n - 1)*p.sigmaG2

/-- The closed-form OOSU mean of a shrinkage portfolio, (IA2). -/
noncomputable def Params.oosuMean (p : Params) (T : ℕ) (kappa : ℝ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  p.meanGMV T + 1/p.gamma * t/(t - n - 1) *
    (kappa*p.psi2 - kappa^2*(p.psi2 + (n - 1)/t) *
      (t*(t - 2))/(2*(t - n)*(t - n - 3)))

/-- The mean-risk criterion, (20), specialized to the shrinkage portfolio. -/
noncomputable def Params.meanRisk (p : Params) (T : ℕ) (kappa : ℝ) : ℝ :=
  p.oosuMean T kappa - p.lam * Real.sqrt (p.oosuVar T kappa)

/-- The OOSU mean-maximizing intensity, (IA3). -/
noncomputable def Params.kappaE (p : Params) (T : ℕ) : ℝ :=
  let t : ℝ := T
  let n : ℝ := p.N
  ((t - n)*(t - n - 3))/(t*(t - 2)) *
    p.psi2/(p.psi2 + (n - 1)/t)

end RiskEU.RobustShrink
