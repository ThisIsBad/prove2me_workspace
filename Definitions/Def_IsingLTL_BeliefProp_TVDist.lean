import Mathlib
import Definitions.Def_IsingLTL_FreeEntropy_IsingModel

namespace IsingLTL.BeliefProp

/-- A **distribution** on a finite set `X` (Dembo–Montanari, *Ising Models on Locally Tree-Like
Graphs*, arXiv:0804.4726v3, §3, p. 9): a function `p : X → ℝ` with nonnegative values summing
to `1`. -/
def IsDistribution {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The **total variation distance** `‖p − q‖_TV = ½ ∑ₓ |p(x) − q(x)|` between two functions
(distributions) on a finite set (arXiv:0804.4726v3, p. 7, used in (2.11), (2.13), (3.3), (4.4)).

Formalization Note: the normalization is `½ ℓ¹`, the one under which the proof of Lemma 3.3
(`|⟨ν,f⟩ − ⟨ν′,f⟩| ≤ f_max ‖ν − ν′‖_TV`) and the proof of Theorem 2.7 are correct. For two
distributions on `{+1, −1}` it equals `|p(+1) − q(+1)|`. -/
noncomputable def tvDist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

end IsingLTL.BeliefProp
