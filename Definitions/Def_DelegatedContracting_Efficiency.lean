import Mathlib
import Definitions.Def_DelegatedContracting_Model
import Definitions.Def_DelegatedContracting_Distributions

namespace DelegatedContracting

/-!
# Efficiency through delegation (Section 3.2)

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Section 3.2 (pp. 17–21,
PDF 18–22).

Two players with values `θᵢ ∈ [0,1]`, independent, CDFs `Fᵢ` with densities and full support.
Outcomes `(q_d, q_a, t_d, t_a)`: shares of the good and transfers paid, written in the coordinates
of the player who is the delegate (`d`) and the agent (`a`). Payoffs `θᵢ qᵢ − tᵢ`. Player `i` owns
a share `rᵢ ≥ 0` (`r₁ + r₂ ≤ 1`); his outside option `rᵢ θᵢ` is the payoff of the default outcome
`o = (r_d, r_a, 0, 0)`. The efficient allocation gives the good to the higher value (ties
arbitrary).

**Formalization Note.**
* The outcome space is `ℝ × ℝ × ℝ × ℝ = (q_d, q_a, t_d, t_a)`; feasibility (`qᵢ ≥ 0`,
  `q_d + q_a ≤ 1`, and budget balance `t_d + t_a = 0` in Proposition 3) is imposed on the menus
  through `ImplementableWithin`.
* The game with player `d` as delegate is `delegationEnv ν_d ν_a r_d r_a`: the conditional law of
  the agent's type given the delegate's is `ν_a` (independent types). The menu σ-algebra is the
  discrete one (`⊤`), as in the "if" direction of Theorem 1.
* Implementation is required at every type profile; with full-support laws this is the paper's
  `supp μo = [0,1]²`.
* The principal's subsidy at outcome `x` is `−(t_d + t_a)` (p. 20, "budget balance relaxed").
  The minimal expected subsidy (p. 20) is the infimum over efficient social choice functions
  implementable through delegation with feasible menus whose expected subsidy exists. The set is
  non-empty (Theorem 1 with a large lump-sum subsidy) and bounded below by individual
  rationality, so the infimum is the paper's minimum.
* Player 1 is the optimal delegate if its minimal subsidy as delegate is at most player 2's
  (weak inequality); `player1OptimalDelegate`/`player2OptimalDelegate`.
-/

open MeasureTheory ProbabilityTheory

/-- The delegate's share `q_d` of an outcome `(q_d, q_a, t_d, t_a)`. -/
def qD (x : ℝ × ℝ × ℝ × ℝ) : ℝ := x.1
/-- The agent's share `q_a`. -/
def qA (x : ℝ × ℝ × ℝ × ℝ) : ℝ := x.2.1
/-- The transfer `t_d` paid by the delegate. -/
def tD (x : ℝ × ℝ × ℝ × ℝ) : ℝ := x.2.2.1
/-- The transfer `t_a` paid by the agent. -/
def tA (x : ℝ × ℝ × ℝ × ℝ) : ℝ := x.2.2.2

/-- Feasible allocations: `q_d, q_a ≥ 0` and `q_d + q_a ≤ 1` (p. 17); transfers unrestricted. -/
def feasibleAllocation : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 ≤ qD x ∧ 0 ≤ qA x ∧ qD x + qA x ≤ 1}

/-- Feasible and budget-balanced outcomes: also `t_d + t_a = 0` (p. 17). -/
def budgetBalanced : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x ∈ feasibleAllocation ∧ tD x + tA x = 0}

/-- The game with the agent's type law `νa` (the conditional law of the agent's type given the
delegate's, types being independent) and ownership shares `rd`, `ra`: payoffs `θ q − t`, default
`(rd, ra, 0, 0)`. -/
noncomputable def delegationEnv (νa : Measure unitInterval) (rd ra : ℝ) :
    Environment unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) :=
  Environment.privateValues (Kernel.const unitInterval νa)
    (fun x θ => (θ : ℝ) * qD x - tD x) (fun x θ => (θ : ℝ) * qA x - tA x) (rd, ra, 0, 0)

/-- An efficient social choice function (p. 17): the good goes to the player with the higher
value; at a tie it is fully allocated in any split. Types are `(θ_d, θ_a)`. -/
def IsEfficientSCF (Y : unitInterval × unitInterval → ℝ × ℝ × ℝ × ℝ) : Prop :=
  ∀ θ : unitInterval × unitInterval,
    ((θ.2 : ℝ) < θ.1 → qD (Y θ) = 1 ∧ qA (Y θ) = 0) ∧
    ((θ.1 : ℝ) < θ.2 → qD (Y θ) = 0 ∧ qA (Y θ) = 1) ∧
    ((θ.1 : ℝ) = θ.2 → qD (Y θ) + qA (Y θ) = 1)

/-- The efficient allocation is implementable through delegation (with budget-balanced or other
transfers as `F` requires): some measurable efficient social choice function is implementable
through delegation at every type profile, with agent type law `νa`, ownership `(rd, ra)` and
menus in `F` (Section 3.2, discrete menu σ-algebra). -/
def EfficientlyImplementable (νa : Measure unitInterval) (rd ra : ℝ)
    (F : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∃ Y : unitInterval × unitInterval → ℝ × ℝ × ℝ × ℝ, Measurable Y ∧ IsEfficientSCF Y ∧
    @ImplementableWithin unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
      (delegationEnv νa rd ra) F Y Set.univ

/-- The principal's subsidy at an outcome: `−(t_d + t_a)`. -/
def subsidy (x : ℝ × ℝ × ℝ × ℝ) : ℝ := -(tD x + tA x)

/-- The minimal expected subsidy needed to implement the efficient allocation through delegation
when the delegate has type law `νd` and share `rd` and the agent `νa`, `ra` (pp. 20–21). -/
noncomputable def minExpectedSubsidy (νd νa : Measure unitInterval) (rd ra : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ Y : unitInterval × unitInterval → ℝ × ℝ × ℝ × ℝ, Measurable Y ∧
    IsEfficientSCF Y ∧
    @ImplementableWithin unitInterval unitInterval (ℝ × ℝ × ℝ × ℝ) _ _ _ ⊤
      (delegationEnv νa rd ra) feasibleAllocation Y Set.univ ∧
    Integrable (fun θ => subsidy (Y θ)) (νd.prod νa) ∧
    s = ∫ θ, subsidy (Y θ) ∂(νd.prod νa)}

/-- Player 1 (law `ν₁`, share `r₁`) is an optimal delegate: making him the delegate needs no more
expected subsidy than making player 2 the delegate (p. 20). -/
def player1OptimalDelegate (ν₁ ν₂ : Measure unitInterval) (r₁ r₂ : ℝ) : Prop :=
  minExpectedSubsidy ν₁ ν₂ r₁ r₂ ≤ minExpectedSubsidy ν₂ ν₁ r₂ r₁

/-- Player 2 is an optimal delegate. -/
def player2OptimalDelegate (ν₁ ν₂ : Measure unitInterval) (r₁ r₂ : ℝ) : Prop :=
  minExpectedSubsidy ν₂ ν₁ r₂ r₁ ≤ minExpectedSubsidy ν₁ ν₂ r₁ r₂

end DelegatedContracting
