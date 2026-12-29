import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex

namespace Moise

/-- An abstract simplicial complex on vertex type `V` (Moise, Ch. 7): a locally finite
collection of nonempty finite subsets of `V` closed under nonempty subsets. -/
structure AbstractComplex (V : Type*) where
  simplices : Set (Finset V)
  nonempty : ∀ s ∈ simplices, s.Nonempty
  face_closed : ∀ {s t : Finset V}, s ∈ simplices → t.Nonempty → t ⊆ s → t ∈ simplices
  locallyFinite : ∀ v : V, {s ∈ simplices | v ∈ s}.Finite

/-- An abstract complex `A` has dimension at most `d` if every simplex has at most `d + 1`
vertices. -/
def AbstractComplex.dimLe {V : Type*} (A : AbstractComplex V) (d : ℕ) : Prop :=
  ∀ s ∈ A.simplices, s.card ≤ d + 1

/-- A Euclidean complex `K` in `ℝⁿ` is a geometric realization of an abstract complex `A`
if there is an injective vertex embedding `ι : V → ℝⁿ` such that the simplices of `K` are
precisely the images of the simplices of `A` under `ι`. -/
def AbstractComplex.IsRealization {V : Type*} (A : AbstractComplex V) {n : ℕ}
    (K : EuclideanComplex n) : Prop :=
  ∃ ι : V → EuclideanSpace ℝ (Fin n),
    Function.Injective ι ∧
    K.simplices = {σ : Simplex n | ∃ s ∈ A.simplices, σ.vertices = s.image ι} ∧
    ∀ s ∈ A.simplices, ∃ σ ∈ K.simplices, σ.vertices = s.image ι

end Moise
