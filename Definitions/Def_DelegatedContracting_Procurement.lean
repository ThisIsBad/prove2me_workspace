import Mathlib
import Definitions.Def_DelegatedContracting_Model
import Definitions.Def_DelegatedContracting_Distributions

namespace DelegatedContracting

/-!
# Delegated procurement (Section 3.1)

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Section 3.1 (pp. 10–16,
PDF 11–17) and the proofs of Propositions 1–2 (pp. 29–35, PDF 30–36).

Contracts `(q, t) ∈ X = [0,1] × ℝ`; the delegate's benefit `b ∈ [0,1]` has CDF `F` with a positive
differentiable density; the agent's cost type `s` lies in a measurable space `S` with law `µ`,
independent of `b`; cost `c(s, q)`. Payoffs: principal `v(b)q − t`, delegate `bq − t`, agent
`t − c(s, q)`.

**Formalization Note.**
* Outcomes are `ℝ × ℝ = (q, t)`; menus must lie in `[0,1] × ℝ` (`feasibleProcurement`).
* The default outcome is `o = (0,0)` and `c(s, 0) = 0`: (1)'s participation constraint
  `t(s) − c(s, q(s)) ≥ 0` (p. 12) is the agent's comparison with opting out.
* The screening problem (1) (p. 12): a direct mechanism `m : S → ℝ × ℝ` is feasible if it is
  measurable, `q ∈ [0,1]`, agent DSIC and EPIR hold for all `s, s'`, and its transfers are
  integrable; a solution maximizes `E_µ[b q(s) − t(s)]` among feasible mechanisms.
* The `b`-optimal menu is `C_b = ∪_s {(q*_b(s), t*_b(s))}` for a chosen solution `sol b` of (1).
* The principal's payoff is the expected value of `v(b)q − t` under the outcome law of a
  perfect Bayesian equilibrium and the prior `ν_b ⊗ µ` (menu σ-algebra discrete). Delegating `𝒞`
  is optimal if some equilibrium of `𝒞` has well-defined expected principal payoff at least that
  of every equilibrium (with well-defined expected payoff) of every contracting rights with
  feasible menus.
* The price-quantity frontier `τ(q) = sup{t | (q', t) ∈ C, q' ≤ q, C ∈ 𝒞^b̂}` (p. 15) is computed
  in `EReal` (`⊥` if no contract has `q' ≤ q`), `X* = {(q,t) : t ≤ τ(q)}` with `q ∈ [0,1]`, and
  `𝒞* = {C ⊆ X* ∪ {(0,0)} | (0,0) ∈ C}` (the paper's `{C ⊆ X* | (0,0) ∈ C}`, which presumes
  `(0,0) ∈ X*`).
-/

open MeasureTheory ProbabilityTheory

/-- Feasible procurement contracts: `q ∈ [0,1]`, `t ∈ ℝ` (p. 11). -/
def feasibleProcurement : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ

/-- The procurement game (p. 11): delegate payoff `b q − t`, agent payoff `t − c(s, q)`, agent
type law `µ` (independent of `b`), default `(0,0)`. -/
noncomputable def procurementEnv {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (c : S → ℝ → ℝ) : Environment unitInterval S (ℝ × ℝ) :=
  Environment.privateValues (Kernel.const unitInterval μ)
    (fun x b => (b : ℝ) * x.1 - x.2) (fun x s => x.2 - c s x.1) (0, 0)

/-- The principal's payoff `v(b) q − t` (p. 11). -/
def principalPayoff {S : Type*} (v : ℝ → ℝ) (x : ℝ × ℝ) (θ : unitInterval × S) : ℝ :=
  v θ.1 * x.1 - x.2

/-- A feasible mechanism of the delegate's screening problem (1) (p. 12): measurable,
quantities in `[0,1]`, agent DSIC and EPIR for all types, integrable transfers. -/
def IsScreeningMechanism {S : Type*} [MeasurableSpace S] (μ : Measure S) (c : S → ℝ → ℝ)
    (m : S → ℝ × ℝ) : Prop :=
  Measurable m ∧ (∀ s, (m s).1 ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s s', (m s').2 - c s (m s').1 ≤ (m s).2 - c s (m s).1) ∧
    (∀ s, 0 ≤ (m s).2 - c s (m s).1) ∧ Integrable (fun s => (m s).2) μ

/-- A solution of the type-`b` delegate's screening problem (1) (p. 12). -/
def IsScreeningSolution {S : Type*} [MeasurableSpace S] (μ : Measure S) (c : S → ℝ → ℝ) (b : ℝ)
    (m : S → ℝ × ℝ) : Prop :=
  IsScreeningMechanism μ c m ∧ ∀ m', IsScreeningMechanism μ c m' →
    ∫ s, (b * (m' s).1 - (m' s).2) ∂μ ≤ ∫ s, (b * (m s).1 - (m s).2) ∂μ

/-- For each `b ∈ [0,1]`, problem (1) has a solution that is bounded, and it is unique up to
`µ`-null sets (the standing assumption of Section 3.1, p. 11). -/
def ScreeningUniqueBounded {S : Type*} [MeasurableSpace S] (μ : Measure S) (c : S → ℝ → ℝ) :
    Prop :=
  ∀ b ∈ Set.Icc (0 : ℝ) 1,
    (∃ m, IsScreeningSolution μ c b m ∧ ∃ M : ℝ, ∀ s, |(m s).2| ≤ M) ∧
    ∀ m m', IsScreeningSolution μ c b m → IsScreeningSolution μ c b m' → m =ᵐ[μ] m'

/-- The `b`-optimal menu `C_b = ∪_s {(q*_b(s), t*_b(s))}` of the chosen solution `sol b` (p. 12). -/
def bOptimalMenu {S : Type*} (sol : ℝ → S → ℝ × ℝ) (b : ℝ) : Menu (ℝ × ℝ) :=
  Menu.ofSet (Set.range (sol b))

/-- Delegating the interval of `b`-optimal menus `(C_b)_{b ∈ [0, b̂]}` (Proposition 1). -/
def intervalDelegation {S : Type*} (sol : ℝ → S → ℝ × ℝ) (bHat : ℝ) : Set (Menu (ℝ × ℝ)) :=
  {C | ∃ b ∈ Set.Icc (0 : ℝ) bHat, C = bOptimalMenu sol b}

/-- The standing assumptions of Section 3.1 (p. 11): `F` (the CDF of `νb`) has a density `f > 0`
on `[0,1]`, differentiable there; `v` is differentiable, `0 ≤ v(b) ≤ b` for all `b`, with strict
inequality `v(b) < b` for some `b`, and `b − v(b)` non-decreasing; `c(s, 0) = 0`; problem (1) has a
unique bounded solution for each `b`. -/
def ProcurementAssumptions {S : Type*} [MeasurableSpace S] (νb : Measure unitInterval)
    (f : ℝ → ℝ) (μ : Measure S) (c : S → ℝ → ℝ) (v : ℝ → ℝ) : Prop :=
  HasDensity νb f ∧ (∀ b ∈ Set.Icc (0 : ℝ) 1, 0 < f b) ∧ DifferentiableOn ℝ f (Set.Icc 0 1) ∧
    DifferentiableOn ℝ v (Set.Icc 0 1) ∧ (∀ b ∈ Set.Icc (0 : ℝ) 1, 0 ≤ v b ∧ v b ≤ b) ∧
    (∃ b ∈ Set.Icc (0 : ℝ) 1, v b < b) ∧ MonotoneOn (fun b => b - v b) (Set.Icc 0 1) ∧
    (∀ s, c s 0 = 0) ∧ ScreeningUniqueBounded μ c

/-- Delegating the contracting rights `𝒞` maximizes the principal's payoff: some perfect Bayesian
equilibrium of `𝒞` has a well-defined expected principal payoff at least that of every
perfect Bayesian equilibrium of every contracting rights with feasible menus (pp. 12–13). -/
def PrincipalOptimalRights {S : Type*} [MeasurableSpace S] (νb : Measure unitInterval)
    (μ : Measure S) (c : S → ℝ → ℝ) (v : ℝ → ℝ) (𝒞 : Set (Menu (ℝ × ℝ))) : Prop :=
  ∃ P : @Profile unitInterval S (ℝ × ℝ) _ _ _ ⊤,
    @IsPBE unitInterval S (ℝ × ℝ) _ _ _ ⊤ (procurementEnv μ c) 𝒞 P ∧
    @ExpectedPayoffWellDefined unitInterval S (ℝ × ℝ) _ _ _ ⊤ (νb.prod μ) P
      (principalPayoff v) ∧
    ∀ (𝒞' : Set (Menu (ℝ × ℝ))) (P' : @Profile unitInterval S (ℝ × ℝ) _ _ _ ⊤),
      IsContractingRights 𝒞' → (∀ C ∈ 𝒞', Menu.toSet C ⊆ feasibleProcurement) →
      @IsPBE unitInterval S (ℝ × ℝ) _ _ _ ⊤ (procurementEnv μ c) 𝒞' P' →
      @ExpectedPayoffWellDefined unitInterval S (ℝ × ℝ) _ _ _ ⊤ (νb.prod μ) P'
        (principalPayoff v) →
      @expectedPayoff unitInterval S (ℝ × ℝ) _ _ _ ⊤ (νb.prod μ) P' (principalPayoff v) ≤
        @expectedPayoff unitInterval S (ℝ × ℝ) _ _ _ ⊤ (νb.prod μ) P (principalPayoff v)

/-- The price-quantity frontier `τ(q) = sup{t | (q', t) ∈ C_b, q' ≤ q, b ∈ [0, b̂]}` (p. 15),
in `EReal`. -/
noncomputable def frontier {S : Type*} (sol : ℝ → S → ℝ × ℝ) (bHat : ℝ) (q : ℝ) : EReal :=
  ⨆ (b : ℝ) (_ : b ∈ Set.Icc (0 : ℝ) bHat) (s : S) (_ : (sol b s).1 ≤ q), ((sol b s).2 : EReal)

/-- The contracts below the frontier: `X* = {(q, t) : t ≤ τ(q)}`, `q ∈ [0,1]` (p. 15). -/
def belowFrontier {S : Type*} (sol : ℝ → S → ℝ × ℝ) (bHat : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ((x.2 : ℝ) : EReal) ≤ frontier sol bHat x.1}

/-- The price-quantity frontier rights `𝒞* = {C ⊆ X* | (0,0) ∈ C}` (p. 15), read as menus of
`X* ∪ {(0,0)}` containing `(0,0)`: when no `b`-optimal contract has `q' = 0`, `τ(0) = −∞` and the
printed `𝒞*` would be empty. -/
def frontierRights {S : Type*} (sol : ℝ → S → ℝ × ℝ) (bHat : ℝ) : Set (Menu (ℝ × ℝ)) :=
  {C | Menu.toSet C ⊆ insert (0, 0) (belowFrontier sol bHat) ∧
    ((0, 0) : ℝ × ℝ) ∈ Menu.toSet C}

/-- An agent-incentive-compatible direct mechanism (the agent's best choices from a menu, by the
taxation principle): measurable, agent DSIC and EPIR (against `o = (0,0)`), integrable transfers.
Its outcomes all lie in the menu offered. -/
def IsAgentICMechanism {S : Type*} [MeasurableSpace S] (μ : Measure S) (c : S → ℝ → ℝ)
    (m : S → ℝ × ℝ) : Prop :=
  Measurable m ∧ (∀ s s', (m s').2 - c s (m s').1 ≤ (m s).2 - c s (m s).1) ∧
    (∀ s, 0 ≤ (m s).2 - c s (m s).1) ∧ Integrable (fun s => (m s).2) μ

end DelegatedContracting
