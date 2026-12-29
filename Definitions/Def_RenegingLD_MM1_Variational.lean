import Mathlib
import Definitions.Def_RenegingLD_MM1_Model

namespace RenegingLD.MM1

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The class `C_T` of §4 (p. 18): continuous nonnegative paths on `[0, T]` with
(i) `ξ(0) = x₀`, `ζ(0) = 0`; (ii) `ξ`, `ζ` absolutely continuous and `ζ′(t) = 0` for a.e.
`t ∈ [0, T]` with `ξ(t) = 0`; (iii) `ζ` nondecreasing. -/
def InCT (x0 T : ℝ) (ξ ζ : ℝ → ℝ) : Prop :=
  IsPath T ξ ζ ∧ ξ 0 = x0 ∧ ζ 0 = 0 ∧
    AbsolutelyContinuousOnInterval ξ 0 T ∧ AbsolutelyContinuousOnInterval ζ 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), ξ t = 0 → deriv ζ t = 0) ∧
    MonotoneOn ζ (Set.Icc 0 T)

/-- The local rate `L(x, p, q)` of §4 (p. 19), for `(x, p, q) ∈ ℝ₊ × ℝ × ℝ₊`:
`λℓ((√((p+q)² + 4λµ) + (p+q))/(2λ)) + µℓ((√((p+q)² + 4λµ) − (p+q))/(2µ))
 + θxℓ(q/(θx))·1{x>0} + ∞·1{x=0, q>0}`. -/
noncomputable def Lloc (lam mu θ x p q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lam * ell ((Real.sqrt ((p + q) ^ 2 + 4 * lam * mu) + (p + q)) / (2 * lam)))
    + ENNReal.ofReal (mu * ell ((Real.sqrt ((p + q) ^ 2 + 4 * lam * mu) - (p + q)) / (2 * mu)))
    + (if 0 < x then ENNReal.ofReal (θ * x * ell (q / (θ * x))) else if 0 < q then ⊤ else 0)

/-- `Λ(A, T) = (e^{−θT} − A)/(1 − A)` (§5, p. 23). -/
noncomputable def Lam (θ A T : ℝ) : ℝ := (Real.exp (-θ * T) - A) / (1 - A)

/-- Equation (5.9) for `A`:
`1/(1 − Ae^{θT}) = (1/(2λ[θT − 1 + e^{−θT}])) {θ[γT − x₀ + x₀Λ(A,T)]
  + (θ²[γT − x₀ + x₀Λ(A,T)]² − 4λ[θT − 1 + e^{−θT}] µ [log Λ(A,T) − Λ(A,T) + 1])^{1/2}}`. -/
def eq59 (lam mu θ γ x0 T A : ℝ) : Prop :=
  1 / (1 - A * Real.exp (θ * T)) =
    1 / (2 * lam * (θ * T - 1 + Real.exp (-θ * T))) *
      (θ * (γ * T - x0 + x0 * Lam θ A T)
        + Real.sqrt (θ ^ 2 * (γ * T - x0 + x0 * Lam θ A T) ^ 2
            - 4 * lam * (θ * T - 1 + Real.exp (-θ * T)) * mu
              * (Real.log (Lam θ A T) - Lam θ A T + 1)))

/-- The candidate state trajectory (5.3):
`ξ(t) = ((e^{−θt} − A)/(1 − A)) x₀ + (λB/θ)(e^{θt} − 1)(e^{−θt} − A) + (µ/(θB))(e^{−θt} − 1)/(1 − A)`. -/
noncomputable def xiBar (lam mu θ x0 A B t : ℝ) : ℝ :=
  (Real.exp (-θ * t) - A) / (1 - A) * x0
    + lam * B / θ * (Real.exp (θ * t) - 1) * (Real.exp (-θ * t) - A)
    + mu / (θ * B) * ((Real.exp (-θ * t) - 1) / (1 - A))

/-- The candidate reneging trajectory, second line of (5.4):
`ζ(t) = (λB/θ)[θt − 1 + e^{−θt}] + (µ/(θB))[log((e^{−θt} − A)/(1 − A)) − (e^{−θt} − A)/(1 − A) + 1]
  + ((1 − e^{−θt})/(1 − A)) x₀`. -/
noncomputable def zetaBar (lam mu θ x0 A B t : ℝ) : ℝ :=
  lam * B / θ * (θ * t - 1 + Real.exp (-θ * t))
    + mu / (θ * B) * (Real.log ((Real.exp (-θ * t) - A) / (1 - A))
        - (Real.exp (-θ * t) - A) / (1 - A) + 1)
    + (1 - Real.exp (-θ * t)) / (1 - A) * x0

/-- `γ*_T = (λ − µ) + ((1 − e^{−θT})/T)(x₀ − (λ − µ)/θ)` (Lemma 6.1, p. 30). -/
noncomputable def gammaStar (lam mu θ x0 T : ℝ) : ℝ :=
  (lam - mu) + (1 - Real.exp (-θ * T)) / T * (x0 - (lam - mu) / θ)

end RenegingLD.MM1
