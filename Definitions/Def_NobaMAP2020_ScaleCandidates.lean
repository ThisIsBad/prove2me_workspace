import Definitions.Def_PerezBailout2018_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical PerezRefracted2018
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false
namespace NobaMAP2020.Local

/-- The paper's right derivative, valid even when the concave payoff has kinks. -/
def candidateRightSlope (w : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin w (Ioi x) x

/-- Integral from the barrier to infinity appearing in (4.8). -/
def barrierTail (W : ℝ → ℝ) (φ b : ℝ) : ℝ :=
  ∫ y in Ioi b, Real.exp (-φ*y) * W y

def shiftedTail (W : ℝ → ℝ) (φ b z : ℝ) : ℝ :=
  ∫ u in Ioi b, Real.exp (-φ*u) * W (u-z)

/-- Equation (4.8): source-selected gap, including the two genuinely new
terminal-payoff terms. The strict crossing in (4.9) is not `≤`. -/
def candidateGap (W : ScaleFamily) (β α φ δ r : ℝ) (w : ℝ → ℝ) (b : ℝ) : ℝ :=
  β * Z W α b - 1 - PerezBailout2018.fScale W β α φ b * W α b +
  r * (∫ z in Ioo (0:ℝ) b,
    candidateRightSlope w z * (shiftedTail (W α) φ b z / barrierTail (W α) φ b * W α b - W α (b-z))) +
  r * (∫ z in Ioi b,
    candidateRightSlope w z * (Real.exp (-φ*z) / (φ*δ*barrierTail (W α) φ b)) * W α b)

/-- The actual strict infimum in (4.9), retaining infinity when the set is
empty. Finiteness is a theorem, not built into the definition. -/
def candidateThreshold (W : ScaleFamily) (β α φ δ r : ℝ) (w : ℝ → ℝ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ b : ℝ, 0 ≤ b ∧ candidateGap W β α φ δ r w b < 0 ∧ t = ENNReal.ofReal b}

/-- Common resolvent factor appearing in (4.5). -/
def occupationFactor (W WY : ScaleFamily) (α δ b x : ℝ) : ℝ :=
  Z W α x + α*δ * ∫ y in b..x, WY α (x-y)*W α y

/-- Equation (4.5), expressed as the already proved zero-terminal formula
plus the actual extra terminal-resolvent contribution. `μ` is the finite
first moment ψ′(0+), and `φ` the positive α-root of the shifted driver. -/
def candidateValue (W WY : ScaleFamily) (δ β b α φ μ r : ℝ)
    (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  PerezBailout2018.candidateValue W WY δ β b α φ μ x + r * (
    w 0 / α +
    (∫ z in Ioo (0:ℝ) b, candidateRightSlope w z *
      (shiftedTail (W α) φ b z / (α*barrierTail (W α) φ b) * occupationFactor W WY α δ b x -
        (Wbar (W α) (x-z) + δ * ∫ y in b..x, WY α (x-y)*W α (y-z)))) +
    (∫ z in Ioi b, candidateRightSlope w z *
      (Real.exp (-φ*z) / (φ*δ*α*barrierTail (W α) φ b) * occupationFactor W WY α δ b x -
        Wbar (WY α) (x-z))))

end NobaMAP2020.Local
