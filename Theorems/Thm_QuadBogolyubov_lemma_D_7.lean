import Mathlib
import Definitions.Def_QuadBogolyubov_IsRooted
import Definitions.Def_QuadBogolyubov_gowersU3

set_option autoImplicit false

open scoped BigOperators Pointwise

namespace QuadBogolyubov

/-- **Lemma D.7 (Characterising rooted Gowers cubes).** Let `W` be a quadratic variety as in (28)
with bilinear variety `B`. (a) For `x₁, x₂, x₃ ∈ G`: `x₁, x₂, x₃, x₁+x₂, x₁+x₃, x₂+x₃ ∈ W` if and
only if `x₁, x₂, x₃ ∈ W` and `(x₁, x₂), (x₁, x₃), (x₂, x₃) ∈ B`. (b) Consequently
`∏_{ε∈{0,1}³\{0}} 1_W(ε₁x₁ + ε₂x₂ + ε₃x₃) = ∏_{i∈[3]} 1_W(xᵢ) ∏_{i<j} 1_B(xᵢ, xⱼ)`. (c) If
`x₀, x₁, y₀, y₁, z₀, z₁ ∈ W` and `(xᵢ, yⱼ), (xᵢ, z_k), (yⱼ, z_k) ∈ B` for all `i, j, k ∈ {0,1}`, then
`xᵢ + yⱼ + z_k ∈ W` for all `i, j, k`.

Castro-Silva, Golovnev, Gur, Wolf, *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions*, STOC 2027 submission (held manuscript, sha256 9d91dee3…), Lemma D.7, pp.54–55: "Let W be a quadratic variety as in (28). For x1, x2, x3 ∈ G, the
following are equivalent. (1) x1, x2, x3, x1 + x2, x1 + x3, x2 + x3 ∈ W; (2) x1, x2, x3 ∈ W and
(x1, x2), (x1, x3), (x2, x3) ∈ B. Consequently, ∏_{ϵ∈{0,1}³\{(0,0,0)}} 1W(ϵ1x1 + ϵ2x2 + ϵ3x3) =
∏_{i∈[3]} 1W(xi) ∏_{i<j∈[3]} 1B(xi, xj). Moreover, if x0, x1, y0, y1, z0, z1 ∈ W and
(xi, yj), (xi, zk), (yj, zk) ∈ B for all i, j, k ∈ {0, 1}, then xi + yj + zk ∈ W for every
i, j, k ∈ {0, 1}."

**Formalization Note.** "as in (28)" is `IsRooted W`; `B` is `bilinVar W` of (29). The indicators
are real-valued. In (c) the pairs `(x₀, x₁)`, `(y₀, y₁)`, `(z₀, z₁)` are `x y z : Fin 2 → G`. All
three clauses are stated. -/
theorem lemma_D_7 {n : ℕ} (W : QuadVariety n) (hW : IsRooted W) :
    (∀ x₁ x₂ x₃ : Fin n → ZMod 2,
      (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          x₁ + x₂ ∈ W.carrier ∧ x₁ + x₃ ∈ W.carrier ∧ x₂ + x₃ ∈ W.carrier) ↔
        (x₁ ∈ W.carrier ∧ x₂ ∈ W.carrier ∧ x₃ ∈ W.carrier ∧
          (x₁, x₂) ∈ bilinVar W ∧ (x₁, x₃) ∈ bilinVar W ∧ (x₂, x₃) ∈ bilinVar W)) ∧
    (∀ x₁ x₂ x₃ : Fin n → ZMod 2,
      ∏ ε ∈ Finset.univ.filter (fun ε : Fin 3 → ZMod 2 => ε ≠ 0),
          (ind W.carrier (ε 0 • x₁ + ε 1 • x₂ + ε 2 • x₃) : ℝ) =
        ((ind W.carrier x₁ : ℝ) * ind W.carrier x₂ * ind W.carrier x₃) *
          ((ind (bilinVar W) (x₁, x₂) : ℝ) * ind (bilinVar W) (x₁, x₃) *
            ind (bilinVar W) (x₂, x₃))) ∧
    (∀ x y z : Fin 2 → (Fin n → ZMod 2),
      (∀ i, x i ∈ W.carrier) → (∀ j, y j ∈ W.carrier) → (∀ k, z k ∈ W.carrier) →
      (∀ i j, (x i, y j) ∈ bilinVar W) → (∀ i k, (x i, z k) ∈ bilinVar W) →
      (∀ j k, (y j, z k) ∈ bilinVar W) →
      ∀ i j k, x i + y j + z k ∈ W.carrier) := by sorry

end QuadBogolyubov

