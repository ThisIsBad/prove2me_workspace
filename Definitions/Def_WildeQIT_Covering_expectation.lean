import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §17.3, p. 508
(expectation `E{X}` of an operator-valued random variable).
-/

open MeasureTheory

namespace WildeQIT.Covering

/-- **Expectation of an operator-valued random variable** (Wilde, arXiv:1106.1445v8, §17.3,
Lemma 17.3.2, p. 508). For a random operator `X : Ω → L(H)` on a probability space `(Ω, μ)`,
`E{X}` is the operator whose matrix entries are the expectations of the entries of `X`:
`E{X}_{ij} = ∫ X(ω)_{ij} dμ(ω)`.

**Formalization Note.** The entries are Bochner integrals, which are `0` for a non-integrable
entry; the statements that use this definition assume the entries integrable, as the book
presupposes when it writes `E{X}`. -/
noncomputable def expectation {Ω m n : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => ∫ ω, X ω i j ∂μ

end WildeQIT.Covering
