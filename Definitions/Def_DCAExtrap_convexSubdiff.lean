import Mathlib

open scoped InnerProductSpace

namespace DCAExtrap

/-- **Subdifferential in the sense of convex analysis** (Phan–Le Thi, arXiv:2106.04743v1, §2,
p.4): for `J : E → (−∞, +∞]` and `x* ∈ dom J`,
`∂J(x*) := {y : J(x) ≥ J(x*) + ⟨x − x*, y⟩, ∀ x ∈ E}`.

**Formalization Note.** `J` is `EReal`-valued. The condition `J x ≠ ⊤` encodes the paper's
standing requirement `x* ∈ dom J` (the subdifferential is empty outside the domain). A real-valued
function `h` is used through its coercion `fun x => (h x : EReal)`, for which this condition is
automatic. -/
def convexSubdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E → EReal) (x : E) : Set E :=
  {v | J x ≠ ⊤ ∧ ∀ y : E, J x + ((⟪v, y - x⟫_ℝ : ℝ) : EReal) ≤ J y}

end DCAExtrap
