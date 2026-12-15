import Mathlib
import Definitions.Def_IteratedLP_Gaussian_Model

open MeasureTheory ProbabilityTheory

namespace IteratedLP.Gaussian

open scoped Classical in
/-- Lemma 7.4 (Finite active-count inequality, p. 38). Fix the matrix `A`, the margin `κ_t` and
the entering iterate `x^{(t-1)}` (frozen set `B_{t-1} = {j : |x^{(t-1)}_j| = 1}`, entering free
set `F_{t-1}` its complement). On the strict-feasibility event — some point of the entering box
with the frozen coordinates fixed satisfies every row constraint strictly — almost surely over
`v_t ∼ N(0, I_N)`, every optimizer `x^{(t)}` of the round-`t` LP satisfies
`|F_{t-1}| ≤ |C_t| + |I^act_t|`, where `C_t = {j ∈ F_{t-1} : |x^{(t)}_j| = 1}` and
`I^act_t = {i : u^{(t)}_i = κ_t}`, `u^{(t)} = A x^{(t)}`. -/
theorem lemma_7_4 (M N : ℕ) (A : Fin M → Fin N → ℝ) (κt : ℝ) (xprev : Fin N → ℝ)
    (hstrict : ∃ y ∈ feasibleSet A κt xprev, ∀ i, κt < ∑ j, A i j * y j) :
    ∀ᵐ v ∂(stdGaussVec N), ∀ x ∈ optSet A v κt xprev,
      (Finset.univ.filter (fun j => |xprev j| ≠ 1)).card ≤
        (Finset.univ.filter (fun j => |xprev j| ≠ 1 ∧ |x j| = 1)).card +
          (Finset.univ.filter (fun i => ∑ j, A i j * x j = κt)).card := by sorry

end IteratedLP.Gaussian

