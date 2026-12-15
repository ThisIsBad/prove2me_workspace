import Mathlib
import Definitions.Def_ApproxNashSet_Model
import Definitions.Def_ApproxNashSet_Algorithm

open scoped Pointwise

namespace ApproxNashSet

/-- **Lemma 4.11 (corrected) — the computed set `𝒳ᵢ` sandwiches the Pareto set.**
Feinstein–Hey–Rudloff, arXiv:2310.04176v4, Lemma 4.11, p.11 (proof p.12): "Let Assumptions 4.1 and
4.2 be satisfied. Let ǫ = ε1 + 2Lε2. For any i = 1, ..., N it holds
argMin{(x−i, −x−i, fi(x)) | x ∈ X} ⊆ Xi ⊆ ǫ argMin{(x−i, −x−i, fi(x)) | x ∈ X}."

Hypotheses: Assumption 4.2 (`X = conv V`, `V` nonempty and finite), Assumption 4.1.2 (every `fᵢ`
convex), a common L1-Lipschitz constant `L ≥ 0` of the `fᵢ` on `X` (p.5), `ε₁, ε₂ > 0`, and a run
`R` of Algorithm 4.8 with per-player output `𝒳ᵢ = ⋃ⱼ (conv X̂ʲᵢ + B_{ε₂}) ∩ X`. Conclusion:

1. `argMin{gᵢ | X} ⊆ 𝒳ᵢ` (as printed);
2. for every `κ ≥ 0` that is a slice modulus of `X` for player `i`,
   `𝒳ᵢ ⊆ (ε₁ + (2 + κ) L ε₂) argMin{gᵢ | X}`.

**Formalization Note.** The printed right inclusion with `ε₁ + 2Lε₂` is false for non-product
polytopes (the proof applies ε₁-Pareto optimality of `x*` at `(xᵢ, x*₋ᵢ)`, which need not lie in
`X`). Counterexample: `X = conv{(0,0), (0,1/10), (1,1/10)}`, `f₁ = −x₁`, `f₂ = 0`, `L = 1`,
`ε₁ = ε₂ = 1/100`, `i = 1`, and `x̄ = (0, 1/100)`. At `κ = 0` (`(xᵢ, z₋ᵢ) ∈ X` for all `x, z ∈ X`,
e.g. boxes) the corrected constant is the printed one. -/
theorem lemma_4_11 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (f : ι → Joint n → ℝ) (X : Set (Joint n)) (V : Finset (Joint n))
    (hV : V.Nonempty) (hX : X = convexHull ℝ (↑V : Set (Joint n)))
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (L : ℝ) (hL : 0 ≤ L) (hLip : IsL1Lipschitz f X L)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (R : Run n f X V ε₁ ε₂) (i : ι) :
    argMin (g n f i) X ⊆ R.calXi i ∧
      ∀ κ : ℝ, 0 ≤ κ → IsSliceModulusAt X κ i →
        R.calXi i ⊆ epsArgMin (g n f i) X (cbar n i) (ε₁ + (2 + κ) * L * ε₂) := by sorry

end ApproxNashSet

