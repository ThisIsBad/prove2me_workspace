import Mathlib
import Definitions.Def_PrefixMixLearn_Proper_Laws

namespace PrefixMixLearn.Proper

/-- Lemma D.1 (signed product profiles on a common path): for a full-support product `Q = Q_μ` on
`{0,1}^d` and a finite signed measure `F` with `D = Σ_x |F(x) − Q(x)| ≤ 1/256`, there is an event
`G` with `Q(G) ≥ 31/32` on which every prefix mass `F[x_{≤t}]` is positive,
`max_t |F[x_{≤t}]/Q[x_{≤t}] − 1| ≤ 64D` and
`‖(F[x_{<i}1]/F[x_{<i}] − μ_i)_i‖₂ ≤ (256√e/3) D`. -/
theorem lemma_d_1 (d : ℕ) (μ : Fin d → ℝ) (hμ : ∀ i, 0 < μ i ∧ μ i < 1) (F : Cube d → ℝ)
    (hD : ∑ x, |F x - prodLaw μ x| ≤ 1 / 256) :
    ∃ G : Set (Cube d), 31 / 32 ≤ massOf (prodLaw μ) G ∧
      ∀ x ∈ G,
        (∀ t : ℕ, t ≤ d → 0 < prefMass F x t) ∧
        (∀ t : ℕ, t ≤ d →
          |prefMass F x t / prefMass (prodLaw μ) x t - 1| ≤ 64 * ∑ y, |F y - prodLaw μ y|) ∧
        l2 (fun i => condOne F x i - μ i) ≤
          256 * Real.sqrt (Real.exp 1) / 3 * ∑ y, |F y - prodLaw μ y| := by sorry

end PrefixMixLearn.Proper

