import Mathlib
import Definitions.Def_ConvexOptAlg_SmoothGD_Defs
import Definitions.Def_KatyushaNs_favg
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_Assumption3
import Definitions.Def_PrefixVR_step
import Definitions.Def_ThreeOpSplitting_ConvexRates_Problem
import Definitions.Def_NesterovFB_Rates_Algorithm
import Definitions.Def_DCAExtrap_convexSubdiff
import Definitions.Def_PrefixVR_Supplement_compositeObj
import Definitions.Def_PrefixVR_Supplement_step2
import Definitions.Def_PrefixVR_Supplement_Sample2
import Definitions.Def_PrefixVR_Supplement_run2

namespace PrefixVR.Supplement

open PrefixVR

/-- **Theorem 4.** Jiang, Wang, Yang, Li, Zhang, *Memory-efficient Finite-sum Optimization without
Full Gradient Refreshes* (manuscript, sha256 ed33106a…), §6, Theorem 4, Eq. (21), p.10: "Under the
conditions of this section, let K_b := L_f + δ√(q/b), η = 1/(4K_b). Algorithm 2 satisfies
𝔼‖G_η(x_{τ+1})‖² ≤ 𝔼 dist²(0, ∂F(x_{τ+1})) ≤ 228K_bΔ_F/(5T). It makes at most n + 5bT
component-gradient queries and exactly T proximal evaluations. The gradient estimator uses O(d)
working memory." The conditions of §6, p.9: `g : ℝᵈ → ℝ ∪ {+∞}` proper, closed, convex; `f`
satisfies Assumption 3; `F_* := inf_x F(x) > −∞`; `x₁ ∈ dom g`; `Δ_F := F(x₁) − F_*`; the exact
proximal map; `1 ≤ b ≤ ⌊√n⌋`, `q = ⌈n/b⌉` (18). Proof: App. E–F, pp.20–25.

For every `n ≥ 1`, components `fᵢ` with gradient maps `gf i = ∇fᵢ` satisfying Assumption 3 with
`L_f, δ`, proper closed convex `g` with `F_* > −∞`, `x₁ ∈ dom g`, `1 ≤ b ≤ ⌊√n⌋`,
`η = 1/(4K_b)`, the exact proximal map `P = prox_{ηg}`, and `T ≥ 1`, Algorithm 2 satisfies:
1. on every outcome, `∂F(x_{τ+1})` is nonempty (so `dist(0, ∂F(x_{τ+1}))` is a finite infimum);
2. `𝔼‖G_η(x_{τ+1})‖² ≤ 𝔼 dist²(0, ∂F(x_{τ+1}))`;
3. `𝔼 dist²(0, ∂F(x_{τ+1})) ≤ 228 K_b Δ_F / (5T)`;
4. on every outcome, at most `n + 5bT` component-gradient queries and exactly `T` proximal
   evaluations.

**Formalization Note.** `ℝᵈ` is `EuclideanSpace ℝ (Fin d)`, `f = KatyushaNs.favg fi`, `∇f` is
Mathlib's `gradient`. "Proper, closed, convex" is the published
`ThreeOpSplitting.ConvexRates.IsProperClosedConvex` (never `−∞`, finite somewhere, lower
semicontinuous, convex epigraph). The exact proximal map is a function `P` with the published
`ThreeOpSplitting.ConvexRates.IsProx η g P` (`P z` minimizes `g y + ‖y − z‖²/(2η)` for every
`z`); for proper closed convex `g` and `η > 0` this minimizer exists and is unique, so `P` is
`prox_{ηg}`. `G_η` is the published `NesterovFB.Rates.gradMap (f) P η`
(`(1/η)(x − P(x − η∇f(x)))`). `∂F(x) = ∇f(x) + ∂g(x)` (`subdiffF`) with the published convex
subdifferential `DCAExtrap.convexSubdiff`. `dist(0, S)` is `Metric.infDist 0 S`, which equals
the paper's `inf_{z∈S}‖z‖` on nonempty `S`; clause 1 rules out the empty case (where the paper's
value is `+∞` and Mathlib's is `0`). `F_* > −∞` is `compositeStar fi g ≠ ⊥`; `x₁ ∈ dom g` is
`g x₁ ≠ ⊤`; `Δ_F` is the real number `(F(x₁) − F_*).toReal` (both terms finite). `⌊√n⌋` is
`Nat.sqrt n`, `q` is `numBlocks n b = ⌈n/b⌉₊`. The counts are the lengths of the logs written by
the gradient and proximal oracles. The memory clause is read structurally: Algorithm 2 is the
iteration of `step2` on the four-vector record `PrefixVR.State d`, with every batch sum streamed
through one running vector; the proximal oracle's internal workspace is excluded (p.4). -/
theorem theorem_4 {n d : ℕ} [NeZero n] (fi : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Lf δ : ℝ)
    (hA3 : Assumption3 fi gf Lf δ)
    (g : EuclideanSpace ℝ (Fin d) → EReal)
    (hg : ThreeOpSplitting.ConvexRates.IsProperClosedConvex g)
    (hFstar : compositeStar fi g ≠ ⊥)
    (x₁ : EuclideanSpace ℝ (Fin d)) (hx₁ : g x₁ ≠ ⊤)
    (b : ℕ) (hb1 : 1 ≤ b) (hbn : b ≤ Nat.sqrt n)
    (η : ℝ) (hη : η = 1 / (4 * (Lf + δ * Real.sqrt ((numBlocks n b : ℝ) / b))))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hP : ThreeOpSplitting.ConvexRates.IsProx η g P)
    (T : ℕ) (hT : 1 ≤ T) :
    (∀ ω : Sample2 n b T, (subdiffF fi g (output2 gf P η b x₁ ω)).Nonempty) ∧
    expect2 (fun ω : Sample2 n b T =>
        ‖NesterovFB.Rates.gradMap (KatyushaNs.favg fi) P η (output2 gf P η b x₁ ω)‖ ^ 2)
      ≤ expect2 (fun ω : Sample2 n b T =>
        Metric.infDist 0 (subdiffF fi g (output2 gf P η b x₁ ω)) ^ 2) ∧
    expect2 (fun ω : Sample2 n b T =>
        Metric.infDist 0 (subdiffF fi g (output2 gf P η b x₁ ω)) ^ 2)
      ≤ 228 * (Lf + δ * Real.sqrt ((numBlocks n b : ℝ) / b))
          * (compositeObj fi g x₁ - compositeStar fi g).toReal / (5 * T) ∧
    ∀ ω : Sample2 n b T,
      (gradLog2 gf P η b x₁ ω).length ≤ n + 5 * b * T ∧
      (proxLog2 gf P η b x₁ ω).length = T := by sorry

end PrefixVR.Supplement

