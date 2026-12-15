import Mathlib
import Definitions.Def_RepGQML_IsIrrepDecomposition

namespace RepGQML

/-- Every finite dimensional unitary representation of a group on a complex Hilbert space has the
form `U = ⨁_{k=1}^K 𝟙_{m_k} ⊗ U_k` with `U_k` pairwise inequivalent irreducible unitary
representations and `m_k ≥ 1`, through an isometric identification (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, p.28, the expression
`𝟙_{m_k} ⊗ U_k`, with Theorem 4, p.23).

**Formalization Note** The `U_k` are taken as unitary matrix representations on `ℂ^{d_k}`, matching the
"matrix representatives" of (31), p.29. Any unitary irrep is unitarily equivalent to one of these. -/
theorem exists_irrepDecomposition {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : Representation ℂ G H)
    (hU : IsUnitaryRep U) :
    ∃ (n : ℕ) (m d : Fin n → ℕ)
        (ρ : ∀ k, Representation ℂ G (EuclideanSpace ℂ (Fin (d k))))
        (Φ : H ≃ₗᵢ[ℂ] IrrepSum m fun k => EuclideanSpace ℂ (Fin (d k))),
        (∀ k, 1 ≤ m k) ∧ IsIrrepDecomposition U m (fun k => EuclideanSpace ℂ (Fin (d k))) ρ
          Φ.toLinearEquiv := by sorry

end RepGQML

