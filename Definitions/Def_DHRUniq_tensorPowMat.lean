import Mathlib

namespace DHRUniq

/-- **The `n`-fold tensor power `ϱ^{⊗n}` of a bipartite operator** (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2, (E4), p. 8: "the
`n`-fold tensor product of `ϱ` by itself which acts on the tensor product
`(H^A)^{⊗n} ⊗ (H^B)^{⊗n}`"), with entries
`ϱ^{⊗n}((x, y), (x', y')) = ∏_i ϱ((x_i, y_i), (x'_i, y'_i))`.

**Formalization Note** Alice's `n` copies are grouped into `Fin n → a` and Bob's into
`Fin n → b`, as in the published `WildeQIT.EntManip.tensorPowVec`; the published
`RainsSep.Distill.pairPower` has the same entries but only for `a = b`, which is why it is not
reused. -/
def tensorPowMat {a b : Type} (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  Matrix.of fun z w => ∏ i, ρ (z.1 i, z.2 i) (w.1 i, w.2 i)

end DHRUniq
