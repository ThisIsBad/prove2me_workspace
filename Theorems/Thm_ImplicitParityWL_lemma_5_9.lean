import Mathlib
import Definitions.Def_ImplicitParityWL_Exposure

namespace ImplicitParityWL

/-- **Lemma 5.9** (Exposure; Curticapean, Liu, Neuen, Seppelt, *Lower Bounds for the Weisfeiler–Leman Algorithm via Implicit Parity Systems*, manuscript of November 3, 2026, p.30): let `A` be a set of colors. (i) If `|A| ≤ k + 1`, then `Var(A)` contains at most
one variable per location, `|Var(A)| ≤ 4` and `|Eqs(A)| ≤ 1`. (ii) If `|A| ≤ k`, then `|h ∩ Var(A)| ≤ 1` for every equation
`h` newly exposed by adding one color `A₀` to `A`, i.e., for `h ∉ Eqs(A)` with `h ∈ Eqs(A ∪ {A₀})`. -/
theorem lemma_5_9 (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) {W E : Type} [Fintype W] [Fintype E]
    [DecidableEq (CColor k ℓ W E)] (I : ImplicitSystem k ℓ W E) (A : Finset (CColor k ℓ W E)) :
    (A.card ≤ k + 1 →
      (∀ (v : W) (a a' : Address k ℓ), (v, a) ∈ I.Var A → (v, a') ∈ I.Var A → a = a') ∧
      (I.Var A).encard ≤ 4 ∧ (I.Eqs A).encard ≤ 1) ∧
    (A.card ≤ k → ∀ (A₀ : CColor k ℓ W E) (h : Finset (W × Address k ℓ)),
      h ∉ I.Eqs A → h ∈ I.Eqs (insert A₀ A) → ((h : Set (W × Address k ℓ)) ∩ I.Var A).encard ≤ 1) := by sorry

end ImplicitParityWL

