import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

/-- A Lévy triplet `(c, σ, ν)` without positive jumps: drift parameter `c`, Gaussian
coefficient `σ ≥ 0`, and a Lévy measure `ν` carried by `(-∞, 0)` with
`∫ min(1, y²) ν(dy) < ∞`. -/
structure LevyTriplet where
  c : ℝ
  σ : ℝ
  ν : Measure ℝ
  σ_nonneg : 0 ≤ σ
  ν_nonneg_support : ν (Set.Ici 0) = 0
  ν_levy : ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν < ∞

namespace LevyTriplet

/-- The Laplace exponent `ψ(θ) = cθ + σ²θ²/2 + ∫_{(-∞,0)} (e^{θy} - 1 - θy 1_{|y|<1}) ν(dy)`
(for `θ ≥ 0`; the paper's `ψ`, p. 4, written with the triplet of the generator `Γ`, p. 14). -/
noncomputable def laplaceExponent (T : LevyTriplet) (θ : ℝ) : ℝ :=
  T.c * θ + T.σ ^ 2 * θ ^ 2 / 2 +
    ∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν

/-- Bounded variation: no Gaussian part and `∫_{(-1,0)} |y| ν(dy) < ∞`. -/
def BoundedVariation (T : LevyTriplet) : Prop :=
  T.σ = 0 ∧ ∫⁻ y in Set.Ioo (-1 : ℝ) 0, ‖y‖ₑ ∂T.ν < ∞

/-- The infinitesimal drift `d = c - ∫_{(-1,0)} y ν(dy)` of a bounded-variation triplet
(so that `X_t = d t - S_t` with `S` a subordinator; p. 5 and p. 14). -/
noncomputable def drift (T : LevyTriplet) : ℝ :=
  T.c - ∫ y in Set.Ioo (-1 : ℝ) 0, y ∂T.ν

/-- The paths are monotone exactly when the process is a pure drift (`σ = 0`, `ν = 0`) or has
bounded variation with nonpositive drift `d ≤ 0` (then `X = d t - S_t` is nonincreasing). -/
def MonotonePaths (T : LevyTriplet) : Prop :=
  (T.σ = 0 ∧ T.ν = 0) ∨ (T.BoundedVariation ∧ T.drift ≤ 0)

/-- Standing condition (3.3), p. 5: `σ > 0`, or `∫_{(-1,0)} |y| ν(dy) = ∞` (unbounded
variation without Gaussian part; the paper prints `∫_{-1}^0 x ν(dx) = ∞`), or `ν ≪ Lebesgue`. -/
def Condition33 (T : LevyTriplet) : Prop :=
  0 < T.σ ∨ ∫⁻ y in Set.Ioo (-1 : ℝ) 0, ‖y‖ₑ ∂T.ν = ∞ ∨ T.ν ≪ volume

end LevyTriplet

/-- A spectrally negative Lévy process `X = {X_t, t ≥ 0}` with triplet `(c, σ, ν)`, started at
`X_0 = 0`, on a filtered probability space `(Ω, F, 𝔽, P)` whose filtration satisfies the usual
conditions (right-continuous and containing the `P`-null sets): càdlàg paths, adapted to `𝔽`,
increments `X_t - X_s` independent of `𝓕_s` and stationary, and
`E[e^{θ X_t}] = e^{t ψ(θ)}` for all `θ ≥ 0`. The law `P_x` of the paper is the law of `x + X`. -/
structure SpectrallyNegativeLevy {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) where
  triplet : LevyTriplet
  X : ℝ≥0 → Ω → ℝ
  X_zero : ∀ ω, X 0 ω = 0
  right_continuous : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t
  left_limits : ∀ ω (t : ℝ≥0), 0 < t → ∃ l : ℝ, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l)
  adapted : Adapted 𝓕 X
  indep_increments : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (𝓕 s) P
  stationary_increments : ∀ s t : ℝ≥0, s ≤ t →
    P.map (fun ω => X t ω - X s ω) = P.map (X (t - s))
  laplace : ∀ (t : ℝ≥0) (θ : ℝ), 0 ≤ θ →
    ∫ ω, Real.exp (θ * X t ω) ∂P = Real.exp (t * triplet.laplaceExponent θ)
  filtration_right_continuous : 𝓕.IsRightContinuous
  filtration_complete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s

namespace SpectrallyNegativeLevy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- `ψ'(0+) = E[X_1]` (p. 12: `E_0[X_{η(q)}] = ψ'(0+)/q`). It is finite exactly when
`X_1` is integrable, which is the standing assumption `E_x[X_1] > -∞` of p. 4. -/
noncomputable def psiDerivZero (L : SpectrallyNegativeLevy P 𝓕) : ℝ :=
  ∫ ω, L.X 1 ω ∂P

/-- The standing assumptions of the paper on the process: `X` does not have monotone paths
(p. 2), condition (3.3) holds (p. 5), and `E[X_1] > -∞`, i.e. `X_1 ∈ L¹(P)` (p. 4). -/
def StandingAssumptions (L : SpectrallyNegativeLevy P 𝓕) : Prop :=
  ¬ L.triplet.MonotonePaths ∧ L.triplet.Condition33 ∧ Integrable (L.X 1) P

end SpectrallyNegativeLevy

end AvramDividend.BailOut
