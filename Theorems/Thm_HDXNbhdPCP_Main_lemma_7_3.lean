import Mathlib
import Definitions.Def_HDXNbhdPCP_Main_Complex

namespace HDXNbhdPCP.Main

/-- Lemma 7.3 (constraint sampling), for every 4-partite complex `X` (colours `0, 1, 2, 3` for the
paper's `1, 2, 3, 4`) whose graph `X[1, {2, 3}]` is a `K₀ q^{-1/2}`-expander (Theorem 6.1, item 2)
and whose middle edge `(x₂, x₃)` is uniform on `E = X[2, 3]` (p. 49). `μ_L` is the law of `x₁`
and `Q_s` the law of the middle edge given `x₁ = s`. -/
theorem lemma_7_3 :
    ∀ K₀ : ℝ, 0 < K₀ → ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ q : ℝ, 0 < q →
    ∀ (V : Fin 4 → Type) (X : ColoredComplex (Fin 4) V), FinDist.IsProb X →
      (X.setPairGraph {0} {1, 2}).IsExpander (K₀ * q ^ (-(1 / 2 : ℝ))) →
      FinDist.Same (X.pairGraph 1 2) (FinDist.uniform (X.pairGraph 1 2).supp) →
      ∀ F : Finset (V 1 × V 2), F ⊆ (X.pairGraph 1 2).supp → 0 < F.card →
        (FinDist.map X (fun x => x 0)).prob (fun s =>
            (FinDist.cond X (fun x => x 0 = s)).prob (fun x => (x 1, x 2) ∈ F) <
              ((F.card : ℝ) / (X.pairGraph 1 2).supp.card) / 2) ≤
          K₁ / (q * ((F.card : ℝ) / (X.pairGraph 1 2).supp.card)) := by sorry

end HDXNbhdPCP.Main

