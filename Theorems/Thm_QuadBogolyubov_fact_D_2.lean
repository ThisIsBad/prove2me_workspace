import Mathlib
import Definitions.Def_QuadBogolyubov_HasRankAtLeast

set_option autoImplicit false

open scoped BigOperators Pointwise

namespace QuadBogolyubov

/-- **Fact D.2 (Quadratic exponential sums of high rank are small).** Let `q : G → 𝔽₂` be
quadratic, `ℓ : G → 𝔽₂` linear, and suppose `β_q` has rank `r`. Then
`|𝔼_{x∈G}(−1)^{q(x)+ℓ(x)}| ≤ 2^{−r/2}`.

Castro-Silva, Golovnev, Gur, Wolf, *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions*, STOC 2027 submission (held manuscript, sha256 9d91dee3…), Fact D.2, p.53: "Let q : G → F2 be quadratic, let ℓ : G → F2 be linear, and suppose that βq
has rank r. Then |E_{x∈G}(−1)^{q(x)+ℓ(x)}| ≤ 2^{−r/2}."

**Formalization Note.** `G = 𝔽₂ⁿ`; `β_q` is `bilin q` and its rank is `bilinRank` (the rank of
`h ↦ β_q(h, ·)`, p.52). `ℓ` is a linear functional (`Module.Dual`). -/
theorem fact_D_2 {n : ℕ} (q : (Fin n → ZMod 2) → ZMod 2) (hq : IsQuadraticPoly q)
    (ℓ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) (r : ℕ) (hr : bilinRank (bilin q) = r) :
    |𝔼 x : Fin n → ZMod 2, (-1 : ℝ) ^ (q x + ℓ x).val| ≤ (2 : ℝ) ^ (-((r : ℝ) / 2)) := by sorry

end QuadBogolyubov

