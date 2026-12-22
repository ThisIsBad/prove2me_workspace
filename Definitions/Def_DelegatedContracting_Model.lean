import Mathlib

namespace DelegatedContracting

/-!
# The two-player delegated contracting game

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Section 2 (pp. 5–7, PDF 6–8),
footnotes 2–3 (p. 6, PDF 7), Section 2.1 (p. 7, PDF 8).

A principal fixes contracting rights `𝒞`, a family of non-empty menus `C ⊆ X`; the delegate
(player 1) observes `θ₁` and offers a menu of `𝒞` or opts out (the menu `{o}`); the agent
(player 2) observes `θ₂` and picks a contract of the menu or opts out (outcome `o`).

**Formalization Note.**
* `Menu X` is a type synonym of `Set X`, so that the paper's σ-algebra `Σ` on `2^X` is a free
  instance argument `[MeasurableSpace (Menu X)]` (Mathlib's own instance on `Set X` is not used).
  Footnote 2's requirement that `Σ` contain all singletons is `[MeasurableSingletonClass (Menu X)]`
  wherever it is assumed.
* Payoffs are written in interdependent form `u x θ₁ θ₂` so that the same game serves Theorem 1
  (private values: `u₁` ignores `θ₂`, `u₂` ignores `θ₁`) and Theorem 2 (Appendix B).
* The conditional law of `θ₂` given `θ₁` is carried as an explicit kernel `κ` (a disintegration
  of the prior, `μo.fst ⊗ₘ κ = μo`, assumed in the theorems): the paper's `E[· | θ₁]` and the
  delegate's optimality "for every θ₁" are both read with this one kernel.
* Strategies. `σ₁ θ₁` is a probability measure on `(Menu X, Σ)` (the paper's `Θ₁ → Δ2^X`;
  no measurability in `θ₁` is required, the paper states none). The agent's strategies
  `σ₂^C : Θ₂ → ΔX` for all menus are one Markov kernel `σ₂ : Menu X × Θ₂ → X`, measurable jointly
  in `(C, θ₂)` (the paper integrates over `C` and `θ₂` jointly, PDF 28). Beliefs
  `μ^C : Θ₂ → ΔΘ₁` are probability measures.
* "Almost surely selects a menu in `𝒞 ∪ {{o}}`" (footnote 3, inner measure one) is
  `∀ᵐ C ∂σ₁ θ₁, C ∈ 𝒞 ∪ {{o}}`: for a probability measure the inner measure of a set is `1` iff the
  outer measure of its complement is `0`, which is what `∀ᵐ` says for non-measurable sets too.
  The agent's "almost surely selects an outcome in `C ∪ {o}`" is read the same way.
* Perfect Bayesian equilibrium is defined in the paper only by name. Sequential rationality is
  required at every information set: the agent best-responds at every admissible menu and every
  `θ₂` against his belief; the delegate's lottery is concentrated on menus maximizing his expected
  payoff for every `θ₁`. Expected payoffs must be well defined (integrable) for every admissible
  menu, otherwise the Bochner integral would silently be `0`. Bayes' rule on beliefs is not
  imposed here (see `IsPBE`).
-/

open MeasureTheory ProbabilityTheory

/-- A menu of contracts: a set of outcomes. Type synonym of `Set X`, so that the σ-algebra `Σ`
on menus (footnote 2, p. 6) is a free instance argument. -/
def Menu (X : Type*) : Type _ := Set X

/-- The set of contracts of a menu. -/
def Menu.toSet {X : Type*} (C : Menu X) : Set X := C

/-- The menu with the given set of contracts. -/
def Menu.ofSet {X : Type*} (S : Set X) : Menu X := S

/-- The delegate's opt-out menu `{o}` (p. 6: opting out yields the default outcome `o`). -/
def optOutMenu {X : Type*} (o : X) : Menu X := Menu.ofSet {o}

/-- The menus the delegate may select: `𝒞 ∪ {{o}}` (p. 6 and footnote 3). -/
def admissible {X : Type*} (𝒞 : Set (Menu X)) (o : X) : Set (Menu X) :=
  insert (optOutMenu o) 𝒞

/-- Contracting rights: a family of non-empty menus (p. 6, "a menu is a non-empty set of
contracts"). -/
def IsContractingRights {X : Type*} (𝒞 : Set (Menu X)) : Prop :=
  ∀ C ∈ 𝒞, (Menu.toSet C).Nonempty

/-- A two-player delegated contracting environment (Section 2, pp. 5–6): the conditional law
`κ θ₁` of the agent's type given the delegate's, payoffs `u₁ x θ₁ θ₂` (delegate) and
`u₂ x θ₁ θ₂` (agent), and the default outcome `o`. -/
structure Environment (Θ₁ Θ₂ X : Type*) [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] where
  /-- conditional law of `θ₂` given `θ₁` (a disintegration of the prior) -/
  κ : Kernel Θ₁ Θ₂
  /-- the delegate's payoff -/
  u₁ : X → Θ₁ → Θ₂ → ℝ
  /-- the agent's payoff -/
  u₂ : X → Θ₁ → Θ₂ → ℝ
  /-- the default outcome when no agreement is reached -/
  o : X

/-- The private-values environment of Section 2 (p. 5): the delegate's payoff `u₁ x θ₁` and the
agent's payoff `u₂ x θ₂` depend only on the player's own type. -/
def Environment.privateValues {Θ₁ Θ₂ X : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    (κ : Kernel Θ₁ Θ₂) (u₁ : X → Θ₁ → ℝ) (u₂ : X → Θ₂ → ℝ) (o : X) : Environment Θ₁ Θ₂ X :=
  ⟨κ, fun x θ₁ _ => u₁ x θ₁, fun x _ θ₂ => u₂ x θ₂, o⟩

/-- A strategy profile with beliefs `(σ₁, {σ₂^C, μ^C}_C)` (p. 6). -/
structure Profile (Θ₁ Θ₂ X : Type*) [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    [MeasurableSpace X] [MeasurableSpace (Menu X)] where
  /-- the delegate's lottery over menus, for each type -/
  σ₁ : Θ₁ → Measure (Menu X)
  /-- the agent's lottery over contracts, for each menu and type -/
  σ₂ : Kernel (Menu X × Θ₂) X
  /-- the agent's belief about the delegate's type after observing a menu -/
  μ : Menu X → Θ₂ → Measure Θ₁

variable {Θ₁ Θ₂ X : Type*} [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace X]
  [MeasurableSpace (Menu X)]

/-- The contracts available to the agent facing menu `C`: `C ∪ {o}`. -/
def available (o : X) (C : Menu X) : Set X := insert o (Menu.toSet C)

/-- The agent's expected payoff from contract `x` at menu `C` and type `θ₂`, given his belief
`μ^C(θ₂)` about the delegate's type. -/
noncomputable def agentValue (E : Environment Θ₁ Θ₂ X) (P : Profile Θ₁ Θ₂ X) (C : Menu X)
    (θ₂ : Θ₂) (x : X) : ℝ :=
  ∫ θ₁', E.u₂ x θ₁' θ₂ ∂(P.μ C θ₂)

/-- The delegate of type `θ₁`'s expected payoff from offering menu `C`:
`∫ ∫ u₁(x, θ₁, θ₂) σ₂^C(θ₂)(dx) κ(θ₁)(dθ₂)`. -/
noncomputable def delegateValue (E : Environment Θ₁ Θ₂ X) (P : Profile Θ₁ Θ₂ X) (θ₁ : Θ₁)
    (C : Menu X) : ℝ :=
  ∫ θ₂, (∫ x, E.u₁ x θ₁ θ₂ ∂(P.σ₂ (C, θ₂))) ∂(E.κ θ₁)

/-- The delegate's expected payoff from menu `C` is well defined: the inner integrals exist for
almost every `θ₂` and the outer one exists. -/
def DelegateValueWellDefined (E : Environment Θ₁ Θ₂ X) (P : Profile Θ₁ Θ₂ X) (θ₁ : Θ₁)
    (C : Menu X) : Prop :=
  (∀ᵐ θ₂ ∂(E.κ θ₁), Integrable (fun x => E.u₁ x θ₁ θ₂) (P.σ₂ (C, θ₂))) ∧
    Integrable (fun θ₂ => ∫ x, E.u₁ x θ₁ θ₂ ∂(P.σ₂ (C, θ₂))) (E.κ θ₁)

/-- The agent's sequential rationality (p. 7, "perfect Bayesian equilibrium"): at every
admissible menu `C` and every type `θ₂`, his expected payoffs are well defined on `C ∪ {o}` and
`σ₂^C(θ₂)` is concentrated on `C ∪ {o}` and on best responses there. -/
def AgentOptimal (E : Environment Θ₁ Θ₂ X) (𝒞 : Set (Menu X)) (P : Profile Θ₁ Θ₂ X) : Prop :=
  ∀ C ∈ admissible 𝒞 E.o, ∀ θ₂ : Θ₂,
    (∀ x ∈ available E.o C, Integrable (fun θ₁' => E.u₂ x θ₁' θ₂) (P.μ C θ₂)) ∧
    ∀ᵐ x ∂(P.σ₂ (C, θ₂)), x ∈ available E.o C ∧
      ∀ x' ∈ available E.o C, agentValue E P C θ₂ x' ≤ agentValue E P C θ₂ x

/-- The delegate's sequential rationality: for every type `θ₁` his expected payoff is well
defined for every admissible menu, and `σ₁(θ₁)` almost surely selects an admissible menu that
maximizes it over `𝒞 ∪ {{o}}`. -/
def DelegateOptimal (E : Environment Θ₁ Θ₂ X) (𝒞 : Set (Menu X)) (P : Profile Θ₁ Θ₂ X) : Prop :=
  ∀ θ₁ : Θ₁, (∀ C ∈ admissible 𝒞 E.o, DelegateValueWellDefined E P θ₁ C) ∧
    ∀ᵐ C ∂(P.σ₁ θ₁), C ∈ admissible 𝒞 E.o ∧
      ∀ C' ∈ admissible 𝒞 E.o, delegateValue E P θ₁ C' ≤ delegateValue E P θ₁ C

/-- A perfect Bayesian equilibrium `(σ₁, {σ₂^C, μ^C}_{C})` of the subgame with contracting rights
`𝒞` (p. 7): lotteries and beliefs are probability measures, `σ₂` is a Markov kernel, and both
players are sequentially rational.

Bayes' rule on the beliefs is not imposed: in Theorem 1 the agent's payoff does not depend on
`θ₁`, so beliefs are payoff-irrelevant (`agentValue` does not depend on them) and the equilibrium
constructed in the proof is separating, with point-mass (Bayes-consistent) beliefs. Theorem 2
adds the restriction its information structure needs (`BeliefsKnowNI`). -/
def IsPBE (E : Environment Θ₁ Θ₂ X) (𝒞 : Set (Menu X)) (P : Profile Θ₁ Θ₂ X) : Prop :=
  (∀ θ₁, IsProbabilityMeasure (P.σ₁ θ₁)) ∧ IsMarkovKernel P.σ₂ ∧
    (∀ C θ₂, IsProbabilityMeasure (P.μ C θ₂)) ∧
    AgentOptimal E 𝒞 P ∧ DelegateOptimal E 𝒞 P

/-- The profile induces outcome `Y θ` almost surely at every type profile of `S` (p. 7):
for `σ₁(θ₁)`-almost every menu `C`, `σ₂^C(θ₂)({Y(θ₁,θ₂)}) = 1`. This is the paper's
`∫ σ₂^C(θ₂)(Y(θ₁,θ₂)) σ₁(θ₁)(dC) = 1`. -/
def ImplementsOn (P : Profile Θ₁ Θ₂ X) (Y : Θ₁ × Θ₂ → X) (S : Set (Θ₁ × Θ₂)) : Prop :=
  ∀ θ ∈ S, ∀ᵐ C ∂(P.σ₁ θ.1), P.σ₂ (C, θ.2) {Y θ} = 1

/-- `Y` is implementable through delegation on the type profiles `S`, using menus of contracts
from the feasible set `F` (p. 7): some contracting rights `𝒞` with menus in `F` and some
perfect Bayesian equilibrium of the induced game induce `Y` almost surely on `S`.
The paper's notion is `S = supp μo` and `F = X`. -/
def ImplementableWithin (E : Environment Θ₁ Θ₂ X) (F : Set X) (Y : Θ₁ × Θ₂ → X)
    (S : Set (Θ₁ × Θ₂)) : Prop :=
  ∃ (𝒞 : Set (Menu X)) (P : Profile Θ₁ Θ₂ X),
    IsContractingRights 𝒞 ∧ (∀ C ∈ 𝒞, Menu.toSet C ⊆ F) ∧ IsPBE E 𝒞 P ∧ ImplementsOn P Y S

/-- `Y` is implementable through delegation on `S` (p. 7), with unrestricted menus. -/
def ImplementableThroughDelegation (E : Environment Θ₁ Θ₂ X) (Y : Θ₁ × Θ₂ → X)
    (S : Set (Θ₁ × Θ₂)) : Prop :=
  ImplementableWithin E Set.univ Y S

/-- Bayesian incentive compatibility and interim individual rationality for the delegate (p. 7):
for all `θ₁, θ₁'`, `E[u₁(Y(θ₁,θ₂),θ₁,θ₂) | θ₁] ≥ max{E[u₁(Y(θ₁',θ₂),θ₁,θ₂) | θ₁], E[u₁(o,θ₁,θ₂) | θ₁]}`,
the conditional expectations being taken under `κ θ₁` and required to exist. -/
def DelegateBICIIR (κ : Kernel Θ₁ Θ₂) (u₁ : X → Θ₁ → Θ₂ → ℝ) (Y : Θ₁ × Θ₂ → X) (o : X) :
    Prop :=
  ∀ θ₁ θ₁' : Θ₁,
    Integrable (fun θ₂ => u₁ (Y (θ₁', θ₂)) θ₁ θ₂) (κ θ₁) ∧
    Integrable (fun θ₂ => u₁ o θ₁ θ₂) (κ θ₁) ∧
    ∫ θ₂, u₁ (Y (θ₁', θ₂)) θ₁ θ₂ ∂(κ θ₁) ≤ ∫ θ₂, u₁ (Y (θ₁, θ₂)) θ₁ θ₂ ∂(κ θ₁) ∧
    ∫ θ₂, u₁ o θ₁ θ₂ ∂(κ θ₁) ≤ ∫ θ₂, u₁ (Y (θ₁, θ₂)) θ₁ θ₂ ∂(κ θ₁)

/-- Dominant-strategy incentive compatibility and ex-post individual rationality for the agent
(p. 7): for all `θ₁, θ₂, θ₂'`, `u₂(Y(θ₁,θ₂)) ≥ max{u₂(Y(θ₁,θ₂')), u₂(o)}` at `(θ₁, θ₂)`. -/
def AgentDSICEPIR (u₂ : X → Θ₁ → Θ₂ → ℝ) (Y : Θ₁ × Θ₂ → X) (o : X) : Prop :=
  ∀ (θ₁ : Θ₁) (θ₂ θ₂' : Θ₂),
    u₂ (Y (θ₁, θ₂')) θ₁ θ₂ ≤ u₂ (Y (θ₁, θ₂)) θ₁ θ₂ ∧ u₂ o θ₁ θ₂ ≤ u₂ (Y (θ₁, θ₂)) θ₁ θ₂

/-- Menu separation (premise added to the "if" direction of Theorems 1 and 2, see their
statements). Each delegate type `θ₁` has a non-empty menu `M θ₁` such that, at every agent type
`θ₂`, the outcome `Y(θ₁,θ₂)` is available (`Y(θ₁,θ₂) ∈ M θ₁ ∪ {o}`) and no contract of `M θ₁` is
strictly better for the agent than `Y(θ₁,θ₂)`; and a `Σ`-measurable map `t` from menus back to
delegate types recovers the agent behaviour each menu must induce:
`Y(t(M θ₁), θ₂) = Y(θ₁, θ₂)`. In particular two types offering the same menu need the same agent
behaviour. With the discrete `Σ` every `t` is measurable, and the condition says only that the
types can be given pure menus told apart by the agent; tags strictly worse than `o` for every agent
type (a transfer from the agent in Section 3) always provide such menus. -/
def MenusSeparable (u₂ : X → Θ₁ → Θ₂ → ℝ) (Y : Θ₁ × Θ₂ → X) (o : X) : Prop :=
  ∃ (M : Θ₁ → Menu X) (t : Menu X → Θ₁), Measurable t ∧
    ∀ θ₁ : Θ₁, (Menu.toSet (M θ₁)).Nonempty ∧
      ∀ θ₂ : Θ₂, Y (θ₁, θ₂) ∈ available o (M θ₁) ∧
        (∀ z ∈ Menu.toSet (M θ₁), u₂ z θ₁ θ₂ ≤ u₂ (Y (θ₁, θ₂)) θ₁ θ₂) ∧
        Y (t (M θ₁), θ₂) = Y (θ₁, θ₂)

/-- The outcome law at type profile `θ`: the mixture over the delegate's lottery of menus of the
agent's lottery over contracts, `∫ σ₂^C(θ₂) σ₁(θ₁)(dC)`. -/
noncomputable def outcomeLaw (P : Profile Θ₁ Θ₂ X) (θ : Θ₁ × Θ₂) : Measure X :=
  (P.σ₁ θ.1).bind (fun C => P.σ₂ (C, θ.2))

/-- The expected value of `g(x, θ)` under the outcome law of `P` and the prior `μo`. -/
noncomputable def expectedPayoff (μo : Measure (Θ₁ × Θ₂)) (P : Profile Θ₁ Θ₂ X)
    (g : X → Θ₁ × Θ₂ → ℝ) : ℝ :=
  ∫ θ, (∫ x, g x θ ∂(outcomeLaw P θ)) ∂μo

/-- The expected value of `g` under `P` and `μo` is well defined (both integrals exist). -/
def ExpectedPayoffWellDefined (μo : Measure (Θ₁ × Θ₂)) (P : Profile Θ₁ Θ₂ X)
    (g : X → Θ₁ × Θ₂ → ℝ) : Prop :=
  (∀ᵐ θ ∂μo, Integrable (fun x => g x θ) (outcomeLaw P θ)) ∧
    Integrable (fun θ => ∫ x, g x θ ∂(outcomeLaw P θ)) μo

end DelegatedContracting
