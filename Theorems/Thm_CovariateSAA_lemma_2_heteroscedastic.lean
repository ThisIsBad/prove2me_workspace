import Mathlib
import Definitions.Def_CovariateSAA_Setting

namespace CovariateSAA

/-- **Lemma 2, part 2** (Kannan, Bayraksan & Luedtke, *Data-Driven Sample Average
Approximation with Covariate Information*, arXiv:2207.13554v1, inequality (10), p.9). In the
heteroscedastic setting,
`(1/n) Σ ‖ε̃ⁱ_n(x)‖ ≤ ‖f̂_n(x) − f*(x)‖ + ‖Q̂_n(x) − Q*(x)‖ ((1/n) Σ ‖εⁱ‖)
  + ‖Q̂_n(x)‖ ((1/n) Σ ‖[Q̂_n(xⁱ)]⁻¹ − [Q*(xⁱ)]⁻¹‖²)^{1/2} ((1/n) Σ ‖Q*(xⁱ)‖⁴)^{1/4} ((1/n) Σ ‖εⁱ‖⁴)^{1/4}
  + ‖Q̂_n(x)‖ ((1/n) Σ ‖[Q̂_n(xⁱ)]⁻¹‖²)^{1/2} ((1/n) Σ ‖f*(xⁱ) − f̂_n(xⁱ)‖²)^{1/2}`.

Deterministic: for every `n`, `ω`, `x`, given that `Q*(xⁱ)` is invertible for the data used
(the paper assumes `Q*(x̄) ≻ 0` on the support of `X`).

**Formalization Note** Norms of `Q*`, `Q̂_n` and their inverses are operator norms; `[·]⁻¹` is
`Ring.inverse`. No nonsingularity of `Q̂_n` is assumed (the paper's preamble
`[Q̂_n(x̄)]⁻¹ ≻ 0`): the inequality holds for `Ring.inverse` of any operator. -/
theorem lemma_2_heteroscedastic {dx dy : ℕ} {Ω : Type*} (D : Data dx dy Ω) (x : Vec dx) (n : ℕ)
    (ω : Ω) (hQ : ∀ i : Fin n, IsUnit (D.Qstar (D.xs i ω))) :
    empMean n (fun i => ‖epsTilde D x n ω i‖) ≤
      ‖D.fhat n ω x - D.fstar x‖ +
      ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i =>
          ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4) ^ ((1 : ℝ) / 4) *
        empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1 : ℝ) / 4) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) := by sorry

end CovariateSAA

