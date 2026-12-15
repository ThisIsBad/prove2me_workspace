import Definitions.Def_RandomDimReduction_Channel_Tensor
import Definitions.Def_QAlgorithms_Defs_MatrixDistances

set_option autoImplicit false

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise ENNReal

namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Stabilization of a map by an untouched reference, block by block. -/
def stabilize {a b r : Type} (f : Op a → Op b) (Y : Op (r × a)) : Op (r × b) :=
  fun i j => f (fun x y => Y (i.1, x) (j.1, y)) i.2 j.2

/-- Unhalved stabilized induced trace norm. The reference has the input dimension.
An extended nonnegative supremum avoids the default of a real unbounded supremum.
On the linear maps used by the theorems this is finite, and equals the usual norm. -/
def diamond {a b : Type} [Fintype a] [Fintype b]
    (f : Op a → Op b) : ℝ≥0∞ :=
  ⨆ Y : Op (a × a), ⨆ (_ : QAlgorithms.traceNorm Y ≤ 1),
    ENNReal.ofReal (QAlgorithms.traceNorm (stabilize f Y))

end RandomDimReduction.Channel
