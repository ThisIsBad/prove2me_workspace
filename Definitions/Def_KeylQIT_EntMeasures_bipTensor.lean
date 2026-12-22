import Mathlib

namespace KeylQIT.EntMeasures

/-- **Tensor product of two bipartite operators, Alice's factors to the left** (Keyl,
*Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, pp. 62–63: "in `ρ ⊗ ρ`
we have to reshuffle tensor factors", "all Alice particles to the left and all Bob particles to
the right"). For `σ` on `H ⊗ K` and `ρ` on `H' ⊗ K'`, `σ ⊗ ρ` is regarded as an operator on
`(H ⊗ H') ⊗ (K ⊗ K')`:
`(σ ⊗ ρ)(((x, x'), (y, y')), ((u, u'), (v, v'))) = σ((x, y), (u, v)) · ρ((x', y'), (u', v'))`.

**Formalization Note** `H = ℂ^a`, `K = ℂ^b`, `H' = ℂ^{a'}`, `K' = ℂ^{b'}`; Alice holds `a × a'`
and Bob `b × b'`. -/
def bipTensor {a b a' b' : Type} (σ : Matrix (a × b) (a × b) ℂ)
    (ρ : Matrix (a' × b') (a' × b') ℂ) :
    Matrix ((a × a') × (b × b')) ((a × a') × (b × b')) ℂ :=
  Matrix.of fun z w => σ (z.1.1, z.2.1) (w.1.1, w.2.1) * ρ (z.1.2, z.2.2) (w.1.2, w.2.2)

end KeylQIT.EntMeasures
