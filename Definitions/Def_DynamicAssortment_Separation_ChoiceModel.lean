import Mathlib

namespace DynamicAssortment.Separation

open MeasureTheory

/-- The idiosyncratic shocks have a density `f`: it is integrable, positive everywhere and
integrates to one (Sauré–Zeevi 2013, §4.1, p. 392: `F` is absolutely continuous with a density
that is positive everywhere). -/
structure IsNoiseDensity (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  pos : ∀ x, 0 < f x
  integral_eq_one : ∫ x, f x = 1

/-- The distribution function `F x = ∫_{-∞}^x f`. -/
noncomputable def noiseCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, f y

/-- Choice probability (p. 391, §3.2): for `i ∈ S`,
`p_i(S, μ) = ∫ ∏_{j ∈ S ∪ {0} \ {i}} F(x - μ_j) dF(x - μ_i)`, with `μ_0 = 0` (the factor
`F x` is the no-purchase alternative) and `dF(x - μ_i) = f(x - μ_i) dx`; `p_i(S, μ) = 0` for
`i ∉ S`. -/
noncomputable def choiceProb {N : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ) (S : Finset (Fin N))
    (i : Fin N) : ℝ :=
  if i ∈ S then
    ∫ x, (∏ j ∈ S.erase i, noiseCDF f (x - μ j)) * noiseCDF f x * f (x - μ i)
  else 0

/-- No-purchase probability `p_0(S, μ) = ∫ ∏_{j ∈ S} F(x - μ_j) dF(x)`: the no-purchase
alternative (mean utility `μ_0 = 0`) has the highest utility. -/
noncomputable def noPurchaseProb {N : ℕ} (f : ℝ → ℝ) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  ∫ x, (∏ j ∈ S, noiseCDF f (x - μ j)) * f x

/-- Expected single-sale profit `r(S, μ) = ∑_{i ∈ S} w_i p_i(S, μ)` (p. 391). -/
noncomputable def profit {N : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (μ : Fin N → ℝ)
    (S : Finset (Fin N)) : ℝ :=
  ∑ i ∈ S, w i * choiceProb f μ S i

/-- The feasible assortments `𝒮 = {S ⊆ 𝒩 : |S| ≤ C}` (p. 391). -/
def assortments (N C : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card ≤ C)

/-- `opt` is a selection from the argmax (1) at every mean-utility vector:
`opt ν ∈ 𝒮` and `r(S, ν) ≤ r(opt ν, ν)` for all `S ∈ 𝒮`. -/
structure IsOptimalSelection {N : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (C : ℕ)
    (opt : (Fin N → ℝ) → Finset (Fin N)) : Prop where
  mem : ∀ ν, opt ν ∈ assortments N C
  le_opt : ∀ ν, ∀ S ∈ assortments N C, profit f w ν S ≤ profit f w ν (opt ν)

/-- The single-sale problem (1) at `μ` has a unique solution, namely `Sstar`. -/
def UniqueOptimum {N : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (C : ℕ) (μ : Fin N → ℝ)
    (Sstar : Finset (Fin N)) : Prop :=
  ∀ S ∈ assortments N C, profit f w μ S = profit f w μ Sstar → S = Sstar

/-- The max-norm on the coordinates in `A`: `‖ν‖_A = max {|ν_i| : i ∈ A}` (`0` for `A = ∅`).
(App. A, p. 402, prints `max {ν_i : i ∈ A}`; every use is on a difference.) -/
noncomputable def normOn {N : ℕ} (A : Finset (Fin N)) (ν : Fin N → ℝ) : ℝ :=
  ((A.sup fun i => ‖ν i‖₊ : NNReal) : ℝ)

/-- Minimum relative optimality gap
`δ(μ) = min {(r(S*, μ) - r(S, μ)) / r(S*, μ) : S ∈ 𝒮, S ≠ S*}` (defined locally; the paper's
definition, (13), is in its online companion). Value `0` if no feasible `S ≠ S*` exists. -/
noncomputable def optimalityGap {N : ℕ} (f : ℝ → ℝ) (w : Fin N → ℝ) (C : ℕ)
    (μ : Fin N → ℝ) (Sstar : Finset (Fin N)) : ℝ :=
  if h : ((assortments N C).erase Sstar).Nonempty then
    ((assortments N C).erase Sstar).inf' h
      (fun S => (profit f w μ Sstar - profit f w μ S) / profit f w μ Sstar)
  else 0

end DynamicAssortment.Separation
