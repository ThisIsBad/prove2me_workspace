import Mathlib

namespace DelegatedContracting

/-!
# Delegated contracting with several agents

Thereze and Vaidya, *Delegated Contracting*, arXiv:2508.19326v2, Appendix B, "Multiple Agents"
(p. 47, PDF 48).

Player 1 is the delegate, the agents are indexed by a finite type `ι` (the paper's players
`2, …, N+1`). A menu is a transparent mechanism `(A^C, C)`: an action set `A^C_i` for every agent
and an outcome map `C : ×ᵢ A^C_i → X`; a contract space is a family of menus.

**Formalization Note.**
* Action sets are subsets `A^C_i ⊆ Act i` of ambient measurable action types; an agent's move is
  an action `Sum.inl a` or opting out `Sum.inr ()`. Opting out by any agent yields the default
  `o` (the paper's proof: "the agent can always choose o", PDF 50). The delegate's opt-out is the
  menu with empty action sets and constant outcome `o`.
* The ambient action types, their σ-algebras and the σ-algebra on menus (with singletons) are not
  specified by the paper for this extension; `ImplementableMulti` lets the contract space choose
  them. Menus in a contract space have measurable outcome maps (so expected payoffs exist).
* `κ₁ θ₁` is the conditional law of the agents' type profile given `θ₁`; `κ i θᵢ` is the
  conditional law of the agents' type profile given `θᵢ`. Under (AKM) it is also the conditional
  law given `(θᵢ, θ₁)` (assumed in Theorem 3), so the paper's `μo(dθ̂₋ᵢ | θᵢ, θ₁)` is `κ i θᵢ` and
  an agent's expected payoff does not depend on his belief about `θ₁`; beliefs are therefore not
  carried. A profile `θ̂` drawn from `κ i θᵢ` is used through `Function.update θ̂ i θᵢ`, i.e. only its
  other coordinates `θ̂₋ᵢ` matter.
* Agents' strategies are Markov kernels measurable jointly in `(C, θᵢ)`; their move profile at a
  menu is the product law `Measure.pi`.
-/

open MeasureTheory ProbabilityTheory

/-- A menu for several agents (p. 47): action sets `A^C_i ⊆ Act i` and an outcome map. -/
structure MechMenu (ι : Type*) (Act : ι → Type*) (X : Type*) where
  /-- the action set `A^C_i` of each agent -/
  actions : (i : ι) → Set (Act i)
  /-- the outcome selection `C : ×ᵢ A^C_i → X` -/
  outcome : ((i : ι) → Act i) → X

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The outcome of a move profile at menu `C`: `C(a)` if every agent takes an action, the default
`o` if some agent opts out. -/
noncomputable def MechMenu.play {Act : ι → Type*} {X : Type*} (C : MechMenu ι Act X) (o : X)
    (b : (i : ι) → Act i ⊕ Unit) : X :=
  if h : ∀ i, (b i).isLeft then C.outcome (fun i => (b i).getLeft (h i)) else o

/-- The delegate's opt-out menu: no actions, outcome `o`. -/
def optOutMech {Act : ι → Type*} {X : Type*} (o : X) : MechMenu ι Act X :=
  ⟨fun _ => ∅, fun _ => o⟩

/-- The menus the delegate may select: the contract space and the opt-out menu. -/
def admissibleMech {Act : ι → Type*} {X : Type*} (𝒞 : Set (MechMenu ι Act X)) (o : X) :
    Set (MechMenu ι Act X) :=
  insert (optOutMech o) 𝒞

/-- The moves available to agent `i` at menu `C`: an action of `A^C_i` or opting out. -/
def allowedMoves {Act : ι → Type*} {X : Type*} (C : MechMenu ι Act X) (i : ι) :
    Set (Act i ⊕ Unit) :=
  Sum.inl '' C.actions i ∪ {Sum.inr ()}

/-- The multi-agent environment (p. 47): conditional laws `κ₁` (agents' profile given `θ₁`) and
`κ i` (agents' profile given `θᵢ`), private-value payoffs, default `o`. -/
structure MultiEnvironment (ι : Type*) (Θ₁ : Type*) (Θ : ι → Type*) (X : Type*)
    [MeasurableSpace Θ₁] [∀ i, MeasurableSpace (Θ i)] where
  /-- conditional law of the agents' type profile given the delegate's type -/
  κ₁ : Kernel Θ₁ ((i : ι) → Θ i)
  /-- conditional law of the agents' type profile given agent `i`'s type -/
  κ : (i : ι) → Kernel (Θ i) ((j : ι) → Θ j)
  /-- the delegate's payoff -/
  u₁ : X → Θ₁ → ℝ
  /-- agent `i`'s payoff -/
  u : (i : ι) → X → Θ i → ℝ
  /-- the default outcome -/
  o : X

/-- A strategy profile: the delegate's lottery over menus and each agent's move kernel. -/
structure MultiProfile (ι : Type*) (Θ₁ : Type*) (Θ : ι → Type*) (Act : ι → Type*) (X : Type*)
    [MeasurableSpace Θ₁] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Act i)]
    [MeasurableSpace (MechMenu ι Act X)] where
  /-- the delegate's lottery over menus -/
  σ₁ : Θ₁ → Measure (MechMenu ι Act X)
  /-- agent `i`'s lottery over moves, for each menu and type -/
  σ : (i : ι) → Kernel (MechMenu ι Act X × Θ i) (Act i ⊕ Unit)

variable {Θ₁ : Type*} {Θ : ι → Type*} {Act : ι → Type*} {X : Type*}
  [MeasurableSpace Θ₁] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Act i)]
  [MeasurableSpace X] [MeasurableSpace (MechMenu ι Act X)]

/-- The law of the agents' move profile at menu `C` when their types are `θ`. -/
noncomputable def moveLaw (P : MultiProfile ι Θ₁ Θ Act X) (C : MechMenu ι Act X)
    (θ : (i : ι) → Θ i) : Measure ((i : ι) → Act i ⊕ Unit) :=
  Measure.pi (fun j => P.σ j (C, θ j))

/-- Agent `i`'s expected payoff from move `b` at menu `C` and type `θᵢ`, the other agents
following `P` and their types drawn from `κ i θᵢ`. -/
noncomputable def agentValueMulti (E : MultiEnvironment ι Θ₁ Θ X) (P : MultiProfile ι Θ₁ Θ Act X)
    (C : MechMenu ι Act X) (i : ι) (θi : Θ i) (b : Act i ⊕ Unit) : ℝ :=
  ∫ θ', (∫ a, E.u i (C.play E.o (Function.update a i b)) θi ∂(moveLaw P C θ')) ∂(E.κ i θi)

/-- Agent `i`'s expected payoff from `b` is well defined. -/
def AgentValueMultiWellDefined (E : MultiEnvironment ι Θ₁ Θ X) (P : MultiProfile ι Θ₁ Θ Act X)
    (C : MechMenu ι Act X) (i : ι) (θi : Θ i) (b : Act i ⊕ Unit) : Prop :=
  (∀ᵐ θ' ∂(E.κ i θi),
      Integrable (fun a => E.u i (C.play E.o (Function.update a i b)) θi) (moveLaw P C θ')) ∧
    Integrable (fun θ' => ∫ a, E.u i (C.play E.o (Function.update a i b)) θi ∂(moveLaw P C θ'))
      (E.κ i θi)

/-- The delegate of type `θ₁`'s expected payoff from offering menu `C`. -/
noncomputable def delegateValueMulti (E : MultiEnvironment ι Θ₁ Θ X)
    (P : MultiProfile ι Θ₁ Θ Act X) (θ₁ : Θ₁) (C : MechMenu ι Act X) : ℝ :=
  ∫ θ', (∫ a, E.u₁ (C.play E.o a) θ₁ ∂(moveLaw P C θ')) ∂(E.κ₁ θ₁)

/-- The delegate's expected payoff from `C` is well defined. -/
def DelegateValueMultiWellDefined (E : MultiEnvironment ι Θ₁ Θ X)
    (P : MultiProfile ι Θ₁ Θ Act X) (θ₁ : Θ₁) (C : MechMenu ι Act X) : Prop :=
  (∀ᵐ θ' ∂(E.κ₁ θ₁), Integrable (fun a => E.u₁ (C.play E.o a) θ₁) (moveLaw P C θ')) ∧
    Integrable (fun θ' => ∫ a, E.u₁ (C.play E.o a) θ₁ ∂(moveLaw P C θ')) (E.κ₁ θ₁)

/-- A perfect Bayesian equilibrium of the multi-agent game with contract space `𝒞` (pp. 47–48):
lotteries are probability measures and Markov kernels; every agent best-responds at every
admissible menu and type (expected payoffs well defined on his available moves); every delegate
type almost surely selects an admissible menu maximizing his expected payoff. -/
def IsPBEMulti (E : MultiEnvironment ι Θ₁ Θ X) (𝒞 : Set (MechMenu ι Act X))
    (P : MultiProfile ι Θ₁ Θ Act X) : Prop :=
  (∀ θ₁, IsProbabilityMeasure (P.σ₁ θ₁)) ∧ (∀ i, IsMarkovKernel (P.σ i)) ∧
    (∀ C ∈ admissibleMech 𝒞 E.o, ∀ (i : ι) (θi : Θ i),
      (∀ b ∈ allowedMoves C i, AgentValueMultiWellDefined E P C i θi b) ∧
      ∀ᵐ b ∂(P.σ i (C, θi)), b ∈ allowedMoves C i ∧
        ∀ b' ∈ allowedMoves C i, agentValueMulti E P C i θi b' ≤ agentValueMulti E P C i θi b) ∧
    ∀ θ₁ : Θ₁, (∀ C ∈ admissibleMech 𝒞 E.o, DelegateValueMultiWellDefined E P θ₁ C) ∧
      ∀ᵐ C ∂(P.σ₁ θ₁), C ∈ admissibleMech 𝒞 E.o ∧
        ∀ C' ∈ admissibleMech 𝒞 E.o, delegateValueMulti E P θ₁ C' ≤ delegateValueMulti E P θ₁ C

/-- The profile induces `Y θ` almost surely at every type profile of `S`. -/
def ImplementsMultiOn (E : MultiEnvironment ι Θ₁ Θ X) (P : MultiProfile ι Θ₁ Θ Act X)
    (Y : Θ₁ × ((i : ι) → Θ i) → X) (S : Set (Θ₁ × ((i : ι) → Θ i))) : Prop :=
  ∀ θ ∈ S, ∀ᵐ C ∂(P.σ₁ θ.1), ∀ᵐ a ∂(moveLaw P C θ.2), C.play E.o a = Y θ

/-- `Y` is implementable through delegation on `S` with menus that are transparent mechanisms
(p. 47): for some ambient action types, σ-algebras (the one on menus containing singletons), contract
space of menus with measurable outcome maps, and perfect Bayesian equilibrium, `Y` is induced almost
surely on `S`. -/
def ImplementableMulti.{u} {Θ₁ : Type u} {Θ : ι → Type u} {X : Type u} [MeasurableSpace Θ₁]
    [∀ i, MeasurableSpace (Θ i)] [MeasurableSpace X] (E : MultiEnvironment ι Θ₁ Θ X)
    (Y : Θ₁ × ((i : ι) → Θ i) → X) (S : Set (Θ₁ × ((i : ι) → Θ i))) : Prop :=
  ∃ (Act : ι → Type u) (_ : ∀ i, MeasurableSpace (Act i))
    (_ : MeasurableSpace (MechMenu ι Act X)),
    MeasurableSingletonClass (MechMenu ι Act X) ∧
    ∃ (𝒞 : Set (MechMenu ι Act X)) (P : MultiProfile ι Θ₁ Θ Act X),
      (∀ C ∈ 𝒞, Measurable C.outcome) ∧ IsPBEMulti E 𝒞 P ∧ ImplementsMultiOn E P Y S

/-- BIC and IIR for the delegate (pp. 7, 47): for all `θ₁, θ₁'`,
`∫ u₁(Y(θ₁,θ̂),θ₁) κ₁(θ₁)(dθ̂) ≥ max{∫ u₁(Y(θ₁',θ̂),θ₁) κ₁(θ₁)(dθ̂), u₁(o,θ₁)}`, integrals existing. -/
def DelegateBICIIRMulti (κ₁ : Kernel Θ₁ ((i : ι) → Θ i)) (u₁ : X → Θ₁ → ℝ)
    (Y : Θ₁ × ((i : ι) → Θ i) → X) (o : X) : Prop :=
  ∀ θ₁ θ₁' : Θ₁,
    Integrable (fun θ' => u₁ (Y (θ₁', θ')) θ₁) (κ₁ θ₁) ∧
    ∫ θ', u₁ (Y (θ₁', θ')) θ₁ ∂(κ₁ θ₁) ≤ ∫ θ', u₁ (Y (θ₁, θ')) θ₁ ∂(κ₁ θ₁) ∧
    u₁ o θ₁ ≤ ∫ θ', u₁ (Y (θ₁, θ')) θ₁ ∂(κ₁ θ₁)

/-- DSIC-D and EPIR-D for every agent (p. 47): for all agents `i`, `θ₁` and `θᵢ, θᵢ'`,
`∫ uᵢ(Y(θ₁,θᵢ,θ̂₋ᵢ),θᵢ) μo(dθ̂₋ᵢ|θᵢ,θ₁) ≥ ∫ uᵢ(Y(θ₁,θᵢ',θ̂₋ᵢ),θᵢ) μo(dθ̂₋ᵢ|θᵢ,θ₁)` and `≥ uᵢ(o,θᵢ)`,
with `μo(·|θᵢ,θ₁) = κ i θᵢ` under (AKM) and the integrals existing. -/
def AgentsDSICDEPIRD (κ : (i : ι) → Kernel (Θ i) ((j : ι) → Θ j)) (u : (i : ι) → X → Θ i → ℝ)
    (Y : Θ₁ × ((i : ι) → Θ i) → X) (o : X) : Prop :=
  ∀ (i : ι) (θ₁ : Θ₁) (θi θi' : Θ i),
    Integrable (fun θ' => u i (Y (θ₁, Function.update θ' i θi')) θi) (κ i θi) ∧
    ∫ θ', u i (Y (θ₁, Function.update θ' i θi')) θi ∂(κ i θi) ≤
      ∫ θ', u i (Y (θ₁, Function.update θ' i θi)) θi ∂(κ i θi) ∧
    u i o θi ≤ ∫ θ', u i (Y (θ₁, Function.update θ' i θi)) θi ∂(κ i θi)

end DelegatedContracting
