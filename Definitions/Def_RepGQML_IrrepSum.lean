import Mathlib

namespace RepGQML

open scoped TensorProduct in
/-- The Hilbert direct sum `⨁_k ℂ^{m_k} ⊗ V_k` on which the decomposition
`U = ⨁_k 𝟙_{m_k} ⊗ U_k` of Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, Theorem 7, p.28, acts. The first factor of each summand is the
multiplicity space and the second carries the irrep.

**Formalization Note** The factor order is the page's: multiplicity first, in (30) as well. `PiLp 2`
gives the orthogonal direct sum of inner product spaces, and each tensor product carries Mathlib's
product inner product. -/
abbrev IrrepSum {K : Type*} [Fintype K] (m : K → ℕ) (V : K → Type*)
    [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℂ (V k)] : Type _ :=
  PiLp 2 fun k => EuclideanSpace ℂ (Fin (m k)) ⊗[ℂ] V k

end RepGQML
