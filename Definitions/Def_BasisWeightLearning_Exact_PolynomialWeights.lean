import Definitions.Def_BasisWeightLearning_Exact_Domain
import Definitions.Def_BasisWeightLearning_Exact_VectorFrontier

namespace BasisWeightLearning.Exact
abbrev Weight := Polynomial ℝ
noncomputable def evaluate (w : Weight) : ValueFunction := fun θ => w.eval (θ : ℝ)
noncomputable def coordinates (d : ℕ) (w : Weight) : Fin (d + 1) → ℝ :=
  fun i => w.coeff i

noncomputable def weightFrontier (W : Set Weight) : Set Weight :=
  {w | w ∈ W ∧ ∃ d : ℕ, (∀ v ∈ W, v.natDegree ≤ d) ∧
    coordinates d w ∈ vectorFrontier (coordinates d '' W)}
end BasisWeightLearning.Exact
