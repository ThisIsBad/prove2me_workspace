import Mathlib
import Definitions.Def_RepGQML_commutant
import Definitions.Def_RepGQML_groupAlgebra
import Definitions.Def_RepGQML_IsIrrepDecomposition

namespace RepGQML

/-- **Theorem 7, commutant structure** (Ragone et al., *Representation Theory for Geometric Quantum Machine Learning*, arXiv:2210.07980v2, p.28). Let `U` be a unitary representation of a group
`G` on a finite dimensional complex Hilbert space `H`. Then:

1. `U` has a decomposition `U = ⨁_{k=1}^K 𝟙_{m_k} ⊗ U_k` into pairwise inequivalent irreducible
   unitary representations with multiplicities `m_k ≥ 1`, through an isometry `Φ`;
2. for every decomposition `Φ`, an operator `T` lies in the commutant `C(U)` if and only if there are
   operators `B_k` on `ℂ^{m_k}` with `Φ T Φ⁻¹ = ⨁_k B_k ⊗ 𝟙_{dim U_k}`.

**Formalization Note** Compactness of `G` is not assumed: the statement holds for any group, and a
compact group with a continuous `U` is an instance. The field is `ℂ`: for `SO(2)` on `ℝ²` the
representation is irreducible and the commutant is `ℂ`, not `ℝ`. Finite dimension is the standing
restriction of §VII.C (p.27). Clause 2 takes `Φ` only linear, which covers the isometric `Φ` of clause 1.
Every linear operator on a finite dimensional space is bounded, so "bounded operators" needs no
analytic condition. -/
theorem commutant_structure {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : Representation ℂ G H)
    (hU : IsUnitaryRep U) :
    (∃ (n : ℕ) (m d : Fin n → ℕ)
        (ρ : ∀ k, Representation ℂ G (EuclideanSpace ℂ (Fin (d k))))
        (Φ : H ≃ₗᵢ[ℂ] IrrepSum m fun k => EuclideanSpace ℂ (Fin (d k))),
        (∀ k, 1 ≤ m k) ∧ IsIrrepDecomposition U m (fun k => EuclideanSpace ℂ (Fin (d k))) ρ
          Φ.toLinearEquiv) ∧
    ∀ {K : Type*} [Fintype K] (m : K → ℕ) (V : K → Type*) [∀ k, NormedAddCommGroup (V k)]
      [∀ k, InnerProductSpace ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)]
      (ρ : ∀ k, Representation ℂ G (V k)) (Φ : H ≃ₗ[ℂ] IrrepSum m V),
      IsIrrepDecomposition U m V ρ Φ →
      ∀ T : Module.End ℂ H, T ∈ commutant (groupAlgebra U) ↔
        ∃ B : ∀ k, Module.End ℂ (EuclideanSpace ℂ (Fin (m k))),
          ∀ (x : H) (k : K), Φ (T x) k = TensorProduct.map (B k) LinearMap.id (Φ x k) := by sorry

end RepGQML

