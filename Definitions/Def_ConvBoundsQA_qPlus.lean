import Mathlib

open MeasureTheory

namespace ConvBoundsQA

/-- The left quantile functional `q⁻_t(μ) = inf {x ∈ ℝ : μ(−∞, x] ⩾ t}`
(Blanchet, Lam, Liu, Wang, *Convolution Bounds on Quantile Aggregation*, arXiv:2007.09320v5, §3, p.7).
The page defines it for `t ∈ (0, 1]`; `q⁻_1` is the essential supremum.

**Formalization Note** The infimum is taken in `EReal`, so `q⁻_1(μ) = +∞` when `μ` has unbounded
support above (the empty set has infimum `⊤`) and the value `−∞` is representable. For a probability
measure and `t ∈ (0, 1)` the value is a real number. Outside `t ∈ (0, 1]` the value is not used. -/
noncomputable def qMinus (t : ℝ) (μ : Measure ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ENNReal.ofReal t ≤ μ (Set.Iic x)})

/-- The right quantile functional `q⁺_t(μ) = inf {x ∈ ℝ : μ(−∞, x] > t}`
(Blanchet, Lam, Liu, Wang, arXiv:2007.09320v5, §3, p.7). The page defines it for `t ∈ [0, 1)`;
`q⁺_0` is the essential infimum.

**Formalization Note** The infimum is taken in `EReal`, so `q⁺_0(μ) = −∞` when `μ` has support
unbounded below (the set is then not bounded below). For a probability measure and `t ∈ (0, 1)` the
value is a real number. Outside `t ∈ [0, 1)` the value is not used (at `t = 1` the set is empty and
the value is `⊤`). -/
noncomputable def qPlus (t : ℝ) (μ : Measure ℝ) : EReal :=
  sInf ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ENNReal.ofReal t < μ (Set.Iic x)})

end ConvBoundsQA
