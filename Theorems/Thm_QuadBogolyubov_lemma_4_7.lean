import Mathlib
import Definitions.Def_QuadBogolyubov_gowersU3

set_option autoImplicit false

open scoped BigOperators Pointwise

namespace QuadBogolyubov

/-- **Lemma 4.7 (Density increment).** Let `A, W ⊆ 𝔽₂ⁿ` with `W ≠ ∅`, `q : 𝔽₂ⁿ → 𝔽₂`, and real
`δ, γ` with `|A ∩ W| ≥ δ|W|` and `|𝔼_{x∈W}(1_A(x) − δ)(−1)^{q(x)}| ≥ γ`. Then there is `b ∈ 𝔽₂`
such that `W_b := {x ∈ W : q(x) = b}` is non-empty and
`|A ∩ W_b| / |W_b| ≥ δ + (γ/4) · |W| / |W_b|`.

Castro-Silva, Golovnev, Gur, Wolf, *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions*, STOC 2027 submission (held manuscript, sha256 9d91dee3…), Lemma 4.7, p.12: "Suppose A, W ⊆ F₂ⁿ are sets satisfying |A ∩ W| ≥ δ|W| and
|E_{x∈W}(1A(x) − δ)(−1)^{q(x)}| ≥ γ. Then, there exists b ∈ F2 such that the set
Wb := {x ∈ W : q(x) = b} satisfies |A ∩ Wb| / |Wb| ≥ δ + (γ/4) · |W|/|Wb|."

**Formalization Note.** `W ≠ ∅` is assumed because `𝔼_{x∈W}` is an average over `W`. The
conclusion adds `W_b ≠ ∅`, since the ratio `|A ∩ W_b|/|W_b|` is meant for a non-empty `W_b`.
`q` is an arbitrary function (the lemma does not use that it is quadratic). -/
theorem lemma_4_7 {n : ℕ} (A W : Finset (Fin n → ZMod 2)) (q : (Fin n → ZMod 2) → ZMod 2)
    (δ γ : ℝ) (hW : W.Nonempty)
    (hdens : δ * (W.card : ℝ) ≤ ((A ∩ W).card : ℝ))
    (hcorr : γ ≤ |𝔼 x ∈ W, ((ind A x : ℝ) - δ) * (-1 : ℝ) ^ (q x).val|) :
    ∃ b : ZMod 2, (W.filter (fun x => q x = b)).Nonempty ∧
      δ + (γ / 4) * ((W.card : ℝ) / ((W.filter (fun x => q x = b)).card : ℝ)) ≤
        ((A ∩ W.filter (fun x => q x = b)).card : ℝ) /
          ((W.filter (fun x => q x = b)).card : ℝ) := by sorry

end QuadBogolyubov

