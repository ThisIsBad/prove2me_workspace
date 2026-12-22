import Definitions.Def_WildeQIT_Covering_expectation
import Definitions.Def_WildeQIT_Covering_matrixMeasurableSpace
import Definitions.Def_WildeQIT_Covering_opNorm
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder

attribute [local instance] WildeQIT.Covering.matrixMeasurableSpace

namespace WildeQIT.Covering

/-- **Lemma 17.3.3 (Bernstein Trick)** (Wilde, *From Classical to Quantum Shannon Theory*,
arXiv:1106.1445v8, eq. (17.23), p. 509). Let `X, X₁, …, X_K ∈ L(H)` be i.i.d. Hermitian
operator-valued random variables, and let `A` be a fixed Hermitian operator. Then for any
invertible operator `T`,
`Pr{∑_{k=1}^K X_k ≰ K A} ≤ dim(H) ‖E{exp{T(X − A)T†}}‖_∞^K`.

**Formalization Note.** `H = ℂⁿ` for a finite index type `n`, so `dim(H) = |n|`. The random
operators are maps `Ω → Matrix n n ℂ` on a probability space, Hermitian at every outcome;
matrices carry the entrywise Borel σ-algebra `matrixMeasurableSpace`. `X₁, …, X_K` (indexed by
`Fin K`) are mutually independent and each has the law of `X`; independence of `X` from
`X₁, …, X_K` is not required (the right side depends on `X` only through its law), so the
statement covers the book's i.i.d. family `X, X₁, …, X_K`. `exp{·}` of a Hermitian operator is
the spectral exponential `∑ᵢ exp(aᵢ)|i⟩⟨i|` (the book's convention on p. 508), i.e. the continuous
functional calculus `cfc Real.exp`. `E{·}` is the entrywise expectation; the entries of
`exp{T(X − A)T†}` are assumed integrable, which the book presupposes when it writes the expectation
(otherwise the right side would be infinite). `B ≰ C` is `¬ (C − B).PosSemidef`; `‖·‖_∞` is the
operator norm `WildeQIT.Covering.opNorm`. -/
theorem lemma_17_3_3 {Ω n : Type} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℕ)
    (X : Ω → Matrix n n ℂ) (Xs : Fin K → Ω → Matrix n n ℂ)
    (hXherm : ∀ ω, (X ω).IsHermitian) (hXsherm : ∀ k ω, (Xs k ω).IsHermitian)
    (hindep : iIndepFun Xs μ) (hident : ∀ k, IdentDistrib (Xs k) X μ μ)
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (T : Matrix n n ℂ) (hT : IsUnit T)
    (hint : ∀ i j, Integrable (fun ω => cfc Real.exp (T * (X ω - A) * Tᴴ) i j) μ) :
    (μ {ω | ¬ ((K : ℂ) • A - ∑ k, Xs k ω).PosSemidef}).toReal ≤
      (Fintype.card n : ℝ) *
        opNorm (expectation μ (fun ω => cfc Real.exp (T * (X ω - A) * Tᴴ))) ^ K := by sorry

end WildeQIT.Covering

