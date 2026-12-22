import Mathlib
import Definitions.Def_DelegatedContracting_Procurement

namespace DelegatedContracting

open MeasureTheory Filter Topology

/-- **Proposition 2** (Thereze and Vaidya, Delegated Contracting, arXiv:2508.19326v2,
Proposition 2, p. 16 (PDF 17)). Suppose the density of the agent's type, `g`, is increasing. Then,
delegating `𝒞^b̂` is outcome-equivalent to delegating `𝒞*`. That is, for each `b ∈ [0,1]`, the
`b`-delegate's preferred menu from `𝒞*` belongs to `𝒞^b̂`.

**Formalization Note.**
* Setting (p. 15): Section 3.1's standing assumptions; agent types `s ∈ [s̲, 1]`, `s̲ ∈ (0,1)`,
  with law `µ` of density `g > 0`; `c(s, q) = s·k(q)` with `k` strictly increasing and strictly
  convex, `lim_{q→0⁺} k'(q) = 0`, `lim_{q→∞} k'(q) = ∞` (`k` read on `[0,∞)`, the Inada limit
  being at infinity); `𝒞^b̂ = (C_b)_{b ∈ [0,b̂]}` is the optimal delegation of Proposition 1 for the
  chosen solutions `sol` of (1) (`PrincipalOptimalRights`, `b̂ ∈ [0,1)`).
* The `b`-delegate's value of a menu is read through the taxation principle: his expected payoff
  from the agent's choices, an agent-IC/IR direct mechanism with outcomes in the menu. Since `𝒞*`
  contains every menu of `X* ∪ {(0,0)}` containing `(0,0)`, "the preferred menu from `𝒞*` belongs to
  `𝒞^b̂`" is stated as: `C_{min(b, b̂)} ∪ {(0,0)} ∈ 𝒞*`, and every agent-IC/IR mechanism with outcomes
  in `X* ∪ {(0,0)}` gives the `b`-delegate at most the payoff of the solution `sol (min(b, b̂))`
  (the agent's choice from `C_{min(b,b̂)}`). Adding `(0,0)` to `C_b` changes no agent choice
  (`(0,0)` is the default).
-/
theorem proposition_2 (sLow : ℝ) (hsLow : sLow ∈ Set.Ioo (0 : ℝ) 1)
    (νb : MeasureTheory.Measure unitInterval) [IsProbabilityMeasure νb] (f : ℝ → ℝ)
    (μ : MeasureTheory.Measure (Set.Icc sLow 1)) [IsProbabilityMeasure μ] (g : ℝ → ℝ)
    (hg : ∀ a ∈ Set.Icc sLow 1,
      (μ {s : Set.Icc sLow 1 | (s : ℝ) ≤ a}).toReal = ∫ t in sLow..a, g t)
    (hgpos : ∀ s ∈ Set.Icc sLow 1, 0 < g s) (hginc : MonotoneOn g (Set.Icc sLow 1))
    (k : ℝ → ℝ) (hkinc : StrictMonoOn k (Set.Ici 0)) (hkconv : StrictConvexOn ℝ (Set.Ici 0) k)
    (hkdiff : DifferentiableOn ℝ k (Set.Ioi 0))
    (hk0 : Tendsto (deriv k) (𝓝[>] 0) (𝓝 0)) (hkinf : Tendsto (deriv k) atTop atTop)
    (v : ℝ → ℝ)
    (hA : ProcurementAssumptions νb f μ (fun s q => (s : ℝ) * k q) v)
    (sol : ℝ → Set.Icc sLow 1 → ℝ × ℝ)
    (hsol : ∀ b ∈ Set.Icc (0 : ℝ) 1, IsScreeningSolution μ (fun s q => (s : ℝ) * k q) b (sol b))
    (bHat : ℝ) (hbHat : bHat ∈ Set.Ico (0 : ℝ) 1)
    (hopt : PrincipalOptimalRights νb μ (fun s q => (s : ℝ) * k q) v
      (intervalDelegation sol bHat)) :
    ∀ b ∈ Set.Icc (0 : ℝ) 1,
      Menu.ofSet (insert (0, 0) (Set.range (sol (min b bHat)))) ∈ frontierRights sol bHat ∧
      ∀ m : Set.Icc sLow 1 → ℝ × ℝ, IsAgentICMechanism μ (fun s q => (s : ℝ) * k q) m →
        (∀ s, m s ∈ insert (0, 0) (belowFrontier sol bHat)) →
        ∫ s, (b * (m s).1 - (m s).2) ∂μ ≤
          ∫ s, (b * (sol (min b bHat) s).1 - (sol (min b bHat) s).2) ∂μ := by sorry

end DelegatedContracting

