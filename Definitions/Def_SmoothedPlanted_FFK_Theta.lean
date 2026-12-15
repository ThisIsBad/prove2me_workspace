import Definitions.Def_SmoothedPlanted_FFK_ThetaPrime

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

def variableMass {V : Type} {q : ℕ} (M : Gram (V × Fin q)) (i : V) : ℝ :=
  ∑ a, M (some (i,a)) (some (i,a))
def liftedFeasible {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (H : SimpleGraph (V × Fin q)) (k : ℕ) (Δ : ℝ) (M : Gram (V × Fin q)) : Prop :=
  thetaFeasible H k Δ M ∧ ∀ i, variableMass M i ≤ 1
def theta {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (H : SimpleGraph (V × Fin q)) (k : ℕ) (Δ : ℝ) : ℝ :=
  sSup {z | ∃ M : Gram (V × Fin q), liftedFeasible H k Δ M ∧ z = mass M}
def liftedOptimal {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (H : SimpleGraph (V × Fin q)) (k : ℕ) (Δ : ℝ) (M : Gram (V × Fin q)) : Prop :=
  liftedFeasible H k Δ M ∧
    ∀ N : Gram (V × Fin q), liftedFeasible H k Δ N → mass N ≤ mass M

end SmoothedPlanted.FFK
