import Mathlib

namespace LoPopescuCC.Dilution

/-- **`(V_A ⊗ V_B) w`** (Lo, Popescu, arXiv:quant-ph/9902045v2, proof of the Lemma, p. 4: "up to
bi-local unitary transformations"): the vector obtained by applying the local map `V_A` on Alice's
side and `V_B` on Bob's side, with amplitude
`((V_A ⊗ V_B) w)(i, j) = Σ_{p,q} (V_A)_{ip} (V_B)_{jq} w(p, q)`.

**Formalization Note** The maps are rectangular matrices. The theorems assume `V_Aᴴ V_A = 1` and
`V_Bᴴ V_B = 1`, i.e. local isometries, which are local unitaries when the matrices are square. -/
noncomputable def bilocal {a b α β : Type} [Fintype α] [Fintype β] (VA : Matrix a α ℂ)
    (VB : Matrix b β ℂ) (w : EuclideanSpace ℂ (α × β)) : EuclideanSpace ℂ (a × b) :=
  WithLp.toLp 2 fun z => ∑ p, ∑ q, VA z.1 p * VB z.2 q * w (p, q)

end LoPopescuCC.Dilution
