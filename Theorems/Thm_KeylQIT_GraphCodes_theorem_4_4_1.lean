import Mathlib
import Definitions.Def_KeylQIT_GraphCodes_Detects
import Definitions.Def_KeylQIT_GraphCodes_graphCode

namespace KeylQIT.GraphCodes

open Matrix

/-- **Theorem 4.4.1** (Keyl, arXiv:quant-ph/0202122v1, p. 53): "The quantum code `V_Γ` defined in
Equation (4.29) detects the error configuration `Z ⊂ Y` if the system of equations
`Σ_{l ∈ X ∪ Z} Γ_kl g_l = 0, k ∈ Y \ E, g_l ∈ ℤ_d` (4.31) implies that
`g_l = 0, l ∈ X` and `Σ_{l ∈ Z} Γ_kl g_l = 0, k ∈ X` (4.32) holds."

Vertices are `Fin N ⊕ Fin M` (`Sum.inl n` the input vertex `n + 1 ∈ X`, `Sum.inr m` the output vertex
`N + m + 1 ∈ Y`), `Γ` is the adjacency matrix of the simple graph `G`, reduced into `ℤ_d = ZMod d`,
and `Z ⊂ Y` is a `Finset (Fin M)`. A label vector `g ∈ ℤ_d^{X ∪ Z}` is a function
`g : Fin N ⊕ Fin M → ZMod d` whose values off `X ∪ Z` are ignored. The hypothesis says: every such `g`
with `Σ_{l ∈ X ∪ Z} Γ_kl g_l = 0` for all `k ∈ Y \ Z` has `g_l = 0` for `l ∈ X` and
`Σ_{l ∈ Z} Γ_kl g_l = 0` for `k ∈ X`. The conclusion: the (normalized) graph code `V_Γ` detects `Z`.

**Formalization Note.** The printed index set `k ∈ Y \ E` of (4.31) is read as `k ∈ Y \ Z` (`E` is
undefined there; the condition of Schlingemann–Werner [137] ranges over the output vertices outside
the error configuration). `V_Γ` carries the normalization `d^{−M/2}`; detection is invariant under
rescaling `V`. `d ≥ 1`. -/
theorem theorem_4_4_1 (d N M : ℕ) (hd : 0 < d) (G : SimpleGraph (Fin N ⊕ Fin M))
    [DecidableRel G.Adj] (Z : Finset (Fin M))
    (h : ∀ g : Fin N ⊕ Fin M → ZMod d,
      (∀ k : Fin M, k ∉ Z →
        ∑ n : Fin N, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inl n) * g (Sum.inl n) +
          ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inr k) (Sum.inr m) * g (Sum.inr m) = 0) →
      (∀ n : Fin N, g (Sum.inl n) = 0) ∧
        ∀ k : Fin N, ∑ m ∈ Z, G.adjMatrix (ZMod d) (Sum.inl k) (Sum.inr m) * g (Sum.inr m) = 0) :
    Detects (graphCode d N M G) Z := by sorry

end KeylQIT.GraphCodes

