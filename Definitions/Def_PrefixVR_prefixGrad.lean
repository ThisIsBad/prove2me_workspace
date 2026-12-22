import Mathlib

namespace PrefixVR

/-- **The prefix gradient** `P_r(x) := (1/n) ∑_{i=1}^r ∇fᵢ(x)`, `P₀(x) := 0`.
Jiang, Wang, Yang, Li, Zhang (manuscript, sha256 ed33106a…), §3.1, p.5: "The normalization is
1/n, including when r < n." `P_n = ∇f`.

**Formalization Note.** Components are `Fin n`; the paper's index `i ∈ {1, …, r}` is the Lean
index `i.val < r`. The maps `g i` stand for `∇fᵢ`. For `r ≥ n` the sum is over all components. -/
noncomputable def prefixGrad {n d : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), g i x

end PrefixVR
