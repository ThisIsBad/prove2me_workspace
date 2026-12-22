import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §17.3, p. 508
(operator-valued random variables).
-/

namespace WildeQIT.Covering

/-- **Measurable structure on operators** (Wilde, arXiv:1106.1445v8, §17.3, p. 508). An
operator-valued random variable is a measurable map into `L(H)`; operators on a
finite-dimensional `H` are matrices, and they carry the product of the Borel σ-algebras of their
complex entries.

**Formalization Note.** A `def`, not a global instance: statements that use it declare it as a
local instance. On `Matrix m n ℂ = m → n → ℂ` with finite `m, n` this is the Borel σ-algebra of
any norm on matrices. -/
@[instance_reducible]
noncomputable def matrixMeasurableSpace (m n : Type) : MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

end WildeQIT.Covering
