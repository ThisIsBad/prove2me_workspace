import Mathlib

namespace DHRUniq

/-- **Orthonormal family** of vectors of `ℂ^a`, indexed by `ι`: `⟨u_i, u_j⟩ = δ_{ij}` (Donald, Horodecki, Rudolph, *The uniqueness theorem for entanglement measures*, arXiv:quant-ph/0105017v2,
Lemma 2, p. 3 and Theorem 7, p. 6, where such families are the Schmidt vectors).

**Formalization Note** The inner product is conjugate-linear in the first slot. -/
def IsOrthonormalFamily {ι a : Type} [DecidableEq ι] [Fintype a] (u : ι → a → ℂ) : Prop :=
  ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0

end DHRUniq
