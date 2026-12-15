import Definitions.Def_SmoothedPlanted_FFK_CSP

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

namespace SmoothedPlanted.FFK

def incompatibility {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) :
    SimpleGraph (V × Fin q) := SimpleGraph.fromRel (fun x y =>
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
      (x.1 ≠ y.1 ∧ allows Y x.1 y.1 x.2 y.2 = false))
def incompatibilityPrime {V : Type} [LinearOrder V] {q : ℕ} (Y : CSP V q) :
    SimpleGraph (V × Fin q) := SimpleGraph.fromRel (fun x y =>
      x.1 ≠ y.1 ∧ allows Y x.1 y.1 x.2 y.2 = false)
def literalSet {V : Type} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset V) (σ : S → Fin q) : Finset (V × Fin q) := by
  classical
  exact Finset.univ.image (fun i : S => (i.val, σ i))
def spannedEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter (fun e => e ∈ T.sym2)).card

end SmoothedPlanted.FFK
