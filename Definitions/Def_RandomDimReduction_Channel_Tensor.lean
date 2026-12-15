import Mathlib
import Definitions.Def_MixedCloning_Optimal_Model
import Definitions.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.Def_WildeQIT_partialTrace

set_option autoImplicit false

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Word (n d : ℕ) := Fin n → Fin d
abbrev Op (ι : Type*) := Matrix ι ι ℂ

/-- Rectangular tensor power; §1.3, pp.5–6. -/
def tensor {a b : Type} (n : ℕ) (W : Matrix a b ℂ) :
    Matrix (Fin n → a) (Fin n → b) ℂ := fun i j => ∏ t, W (i t) (j t)

/-- The source's fixed coordinate embedding W₀; for k ≤ d it is isometric. -/
def baseEmbedding (k d : ℕ) : Matrix (Fin d) (Fin k) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

/-- Averaging over V defines the source's Haar-random isometry V W₀. -/
def randomEmbedding {d : ℕ} (k : ℕ) (V : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin k) ℂ := (V : Op (Fin d)) * baseEmbedding k d

/-- The continuous n-fold unitary twirl, on arbitrary complex operators. -/
def twirl (n d : ℕ) (X : Op (Word n d)) : Op (Word n d) :=
  ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
    tensor n (U : Op (Fin d)) * X * (tensor n (U : Op (Fin d)))ᴴ
    ∂MixedCloning.Optimal.haar d

/-- Literal orthogonal subspace projector, in the standard tensor basis. -/
def subspaceProjector {ι : Type} [Fintype ι] (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Op ι := fun i j => (S.starProjection ((EuclideanSpace.basisFun ι ℂ) j)) i

end RandomDimReduction.Channel
