import Mathlib
import Definitions.Def_ImplicitParityWL_Counter

namespace ImplicitParityWL

/-- **Lemma 4.14** (Curticapean, Liu, Neuen, Seppelt, *Lower Bounds for the Weisfeiler–Leman Algorithm via Implicit Parity Systems*, manuscript of November 3, 2026, p.23): the counter `ℐ_ctr^{k,ℓ}` has first conflict round `τ(ℐ_ctr^{k,ℓ}) = 3 · 2^{m-1}`,
where `m = (k - 1)ℓ`.

**Formalization Note** The subtractions are in `ℕ`, and `k ≥ 3`, `ℓ ≥ 1` give `m ≥ 2`. -/
theorem lemma_4_14 (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    (counter k ℓ).toParity.τ = ((3 * 2 ^ ((k - 1) * ℓ - 1) : ℕ) : ℕ∞) := by sorry

end ImplicitParityWL

