import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_Assumption3
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PrefixVR.Supplement

open PrefixVR

/-- **Theorem 2.** Jiang, Wang, Yang, Li, Zhang, *Memory-efficient Finite-sum Optimization without
Full Gradient Refreshes* (manuscript, sha256 ed33106a…), §4, Theorem 2, Eqs. (11)–(12), p.7:
"Under Assumptions 2 and 3, let K := L_f + √2nδ, η = 1/(2K). For Algorithm 1, we can ensure
𝔼‖∇f(x_τ)‖² ≤ 4KΔ_f/T. Consequently, an expected squared gradient norm of at most ε² requires
T = max{1, ⌈4KΔ_f/ε²⌉} and N_grad = O(n + (L_f + √nδ)Δ_f/ε²)." Proof: App. C, p.16.

For every `n ≥ 1`, `d`, components `fᵢ` with gradient maps `gf i = ∇fᵢ` satisfying Assumption 3
with constants `L_f, δ`, `f = (1/n) ∑ fᵢ` bounded below, and every `x₁`, Algorithm 1 with
`K = L_f + √(2n) δ` and `η = 1/(2K)` satisfies:
1. for every `T ≥ 1`, `𝔼‖∇f(x_τ)‖² ≤ 4K(f(x₁) − f_*)/T` (11);
2. for every `ε > 0` and `T = max{1, ⌈4KΔ_f/ε²⌉}`, `𝔼‖∇f(x_τ)‖² ≤ ε²` and, on every outcome,
   the number of component-gradient queries is at most `n + 5T` (the explicit form of (12),
   App. C, "Query and memory counts", p.16).

**Formalization Note.** Assumption 3 is the published `PrefixVR.Assumption3 fi gf Lf δ`;
Assumption 2 is `BddBelow (Set.range f)` with `f_* = ⨅ x, f x`; `f = KatyushaNs.favg fi`; `∇f` is
Mathlib's `gradient`. Algorithm 1, its sample space, expectation, output `x_τ` and query log are
the published `PrefixVR.run` / `Sample` / `expect` / `output` / `queryLog`. "√2nδ" is `√(2n)·δ`. -/
theorem theorem_2 {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ)
    (hA3 : Assumption3 fi gf Lf δ)
    (hA2 : BddBelow (Set.range (KatyushaNs.favg fi)))
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    let K := Lf + Real.sqrt (2 * n) * δ
    let η := 1 / (2 * K)
    let Δf := KatyushaNs.favg fi x₁ - ⨅ x, KatyushaNs.favg fi x
    (∀ T : ℕ, 1 ≤ T →
      expect (fun ω : Sample n T => ‖gradient (KatyushaNs.favg fi) (output gf η x₁ ω)‖ ^ 2)
        ≤ 4 * K * Δf / T) ∧
    (∀ ε : ℝ, 0 < ε → ∀ T : ℕ, T = max 1 ⌈4 * K * Δf / ε ^ 2⌉₊ →
      expect (fun ω : Sample n T => ‖gradient (KatyushaNs.favg fi) (output gf η x₁ ω)‖ ^ 2)
          ≤ ε ^ 2 ∧
        ∀ ω : Sample n T, (queryLog gf η x₁ ω).length ≤ n + 5 * T) := by sorry

end PrefixVR.Supplement

