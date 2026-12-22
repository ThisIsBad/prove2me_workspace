import Mathlib
import Definitions.Def_SilverRateLB_oneSidedHuber
import Definitions.Def_SilverRateSC_etaGap

namespace SilverRateSC

/-- The Huber scale `δ_H = D_i η_i / (2 + (κ − 1)(1 − χ_i))`, (13). -/
noncomputable def deltaH (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) : ℝ :=
  D * etaGap κ hs ℓ D / (2 + (κ - 1) * (1 - chiGap κ hs))

/-- **The Huber repair component** (13): `Φ_i(X, Y) = ½ H_{2δ_H}(X − Y − ℓ_i)`, with `H_δ` the
one-sided Huber function and `δ_H = D_i η_i / (2 + (κ − 1)(1 − χ_i))`.

Liu, Ye, *Silver Rate Is (Almost) Optimal for Gradient Descent: The Strongly Convex Case*,
arXiv:2609.26873, §3.2, (13), p. 15.

**Formalization Note** `H_δ` is the published `SilverRateLB.oneSidedHuber`. `hs` are the gap
stepsizes, `ℓ = ℓ_i`, `D = D_i`. -/
noncomputable def repairPhi (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  SilverRateLB.oneSidedHuber (2 * deltaH κ hs ℓ D) (z 0 - z 1 - ℓ) / 2

/-- The outgoing threshold of the Huber repair, `ℓ_{i+1} = (κ − 1)(1 − χ_i) δ_H / 2` (p. 15). -/
noncomputable def repairEll (κ : ℝ) (hs : List ℝ) (ℓ D : ℝ) : ℝ :=
  (κ - 1) * (1 - chiGap κ hs) * deltaH κ hs ℓ D / 2

/-- The outgoing pair `(ℓ_{i+1}, D_{i+1})` of a Huber repair at a checkpoint with stepsize `b`:
`ℓ_{i+1}` as above and `D_{i+1} = D_i (1 − 1/κ) b χ_i η_i / (2[2 + (κ − 1)(1 − χ_i)])`, the
identity (14) of Lemma 3.2. -/
noncomputable def repairStep (κ : ℝ) (hs : List ℝ) (b ℓ D : ℝ) : ℝ × ℝ :=
  (repairEll κ hs ℓ D,
    D * ((1 - 1 / κ) * b * chiGap κ hs * etaGap κ hs ℓ D /
      (2 * (2 + (κ - 1) * (1 - chiGap κ hs)))))

end SilverRateSC
