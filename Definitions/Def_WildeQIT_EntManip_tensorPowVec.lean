import Mathlib

namespace WildeQIT.EntManip

/-- **Tensor power of a bipartite pure state across the `Aⁿ : Bⁿ` cut** (Wilde, *From Classical
to Quantum Shannon Theory*, arXiv:1106.1445v8, §19.3, p. 540): for `|ψ⟩_{AB} ∈ H_A ⊗ H_B`,
`(|ψ⟩_{AB})^{⊗n} ∈ H_A^{⊗n} ⊗ H_B^{⊗n} = H_{Aⁿ} ⊗ H_{Bⁿ}`, with amplitudes
`ψ^{⊗n}(xⁿ, yⁿ) = ∏_{i=1}^n ψ(x_i, y_i)`.

**Formalization Note** The `n` copies of `A` (Alice's systems) are grouped into the index type
`Fin n → a` and the `n` copies of `B` into `Fin n → b`, so that the result is a bipartite vector
on `(Fin n → a) × (Fin n → b)` across Alice's and Bob's laboratories. For `n = 0` both index
types have one element and the vector is the number `1`, the state of the trivial system. -/
def tensorPowVec {a b : Type} (ψ : a × b → ℂ) (n : ℕ) : (Fin n → a) × (Fin n → b) → ℂ :=
  fun z => ∏ i, ψ (z.1 i, z.2 i)

end WildeQIT.EntManip
