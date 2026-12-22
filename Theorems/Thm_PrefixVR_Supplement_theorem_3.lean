import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_Assumption3
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run
import Definitions.Def_PrefixVR_Supplement_Assumption4

namespace PrefixVR.Supplement

open PrefixVR

/-- **Theorem 3.** Jiang, Wang, Yang, Li, Zhang, *Memory-efficient Finite-sum Optimization without
Full Gradient Refreshes* (manuscript, sha256 ed33106a…), §5, Theorem 3, Eqs. (14)–(15), p.8:
"Under Assumptions 2, 3, and 4, run Algorithm 1 with η = 1/(2(L_f + √2nδ)), ρ = min{μη, 1/(4n)}.
The last iterate after T updates satisfies 𝔼[f(x_{T+1}) − f_*] ≤ (1 − ρ)^T Δ_f. For
0 < ε_f < Δ_f, to ensure expected function gap at most ε_f, we require
T = ⌈max{2(L_f + √2nδ)/μ, 4n} log(Δ_f/ε_f)⌉ and the sample complexity is
O(n + [n + (L_f + √nδ)/μ] log(Δ_f/ε_f)). The per-update query and memory bounds remain
unchanged." Proof: App. D, pp.17–19, (61), (63).

With `K = L_f + √(2n) δ`, `η = 1/(2K)`, `ρ = min{μη, 1/(4n)}`, Algorithm 1 satisfies:
1. for every `T ≥ 1`, `𝔼[f(x_{T+1}) − f_*] ≤ (1 − ρ)^T Δ_f` (14), at the last iterate;
2. for every `0 < ε_f < Δ_f` and `T = ⌈max{2K/μ, 4n} log(Δ_f/ε_f)⌉`,
   `𝔼[f(x_{T+1}) − f_*] ≤ ε_f` and, on every outcome, at most `n + 5T` component-gradient queries
   (the explicit form of (15), (63) p.19);
3. for every horizon `T`, outcome and update `1 ≤ t ≤ T`, the update makes at most five queries,
   each at `x_t` or `x_{t+1}` (the per-update query bound of §3.4, unchanged).

**Formalization Note.** Assumption 3 is the published `PrefixVR.Assumption3`, Assumption 2 is
`BddBelow (Set.range f)` with `f_* = ⨅ x, f x`, Assumption 4 is `Assumption4 f μ` (same `f_*`).
The last iterate `x_{T+1}` (Algorithm 1, line 22: "or x_{T+1} under the PL guarantee of
Theorem 3") is `xIter gf η x₁ ω (T + 1)` on the horizon-`T` sample space, whose output-index
coordinate is drawn and unused. `log` is `Real.log`, `⌈·⌉` is `Nat.ceil`. The memory bound is
read structurally, as in Theorem 1: Algorithm 1 is unchanged (the iteration of `step` on the
four-vector record `State d`). -/
theorem theorem_3 {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ μ : ℝ)
    (hA3 : Assumption3 fi gf Lf δ)
    (hA2 : BddBelow (Set.range (KatyushaNs.favg fi)))
    (hA4 : Assumption4 (KatyushaNs.favg fi) μ)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    let K := Lf + Real.sqrt (2 * n) * δ
    let η := 1 / (2 * K)
    let ρ := min (μ * η) (1 / (4 * (n : ℝ)))
    let fstar := ⨅ x, KatyushaNs.favg fi x
    let Δf := KatyushaNs.favg fi x₁ - fstar
    (∀ T : ℕ, 1 ≤ T →
      expect (fun ω : Sample n T => KatyushaNs.favg fi (xIter gf η x₁ ω (T + 1)) - fstar)
        ≤ (1 - ρ) ^ T * Δf) ∧
    (∀ εf : ℝ, 0 < εf → εf < Δf →
      ∀ T : ℕ, T = ⌈max (2 * K / μ) (4 * (n : ℝ)) * Real.log (Δf / εf)⌉₊ →
      expect (fun ω : Sample n T => KatyushaNs.favg fi (xIter gf η x₁ ω (T + 1)) - fstar)
          ≤ εf ∧
        ∀ ω : Sample n T, (queryLog gf η x₁ ω).length ≤ n + 5 * T) ∧
    (∀ T : ℕ, ∀ ω : Sample n T, ∀ t : ℕ, 1 ≤ t → t ≤ T →
      (updateLog gf η x₁ ω t).length ≤ 5 ∧
      ∀ q ∈ updateLog gf η x₁ ω t, q.2 = xIter gf η x₁ ω t ∨ q.2 = xIter gf η x₁ ω (t + 1)) := by sorry

end PrefixVR.Supplement

