import Mathlib

namespace PGLandscape.Closure

open MeasureTheory ProbabilityTheory

/-- The Markov decision process `(S, (A_s)_{s∈S}, g, P, γ, ρ)` of §2 (pp. 5–8) of Bhandari and Russo,
arXiv:1906.01786v3: feasible action sets `A_s ⊆ A` whose graph `K` is measurable, a measurable cost `g`
bounded on `S × A`, a stochastic kernel `P(· | s, a)`, a discount factor `γ ∈ (0, 1)` and an initial
probability distribution `ρ`. Cost and kernel are given on all of `S × A`; only their values on `K`
enter `Π`, `T` and `J*`. -/
structure MDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  /-- the feasible action set `A_s` -/
  As : S → Set A
  As_nonempty : ∀ s, (As s).Nonempty
  /-- `K = {(s, a) : s ∈ S, a ∈ A_s}` is measurable (Assumption 2) -/
  K_measurable : MeasurableSet {p : S × A | p.2 ∈ As p.1}
  /-- the instantaneous expected cost `g(s, a)` -/
  g : S × A → ℝ
  g_measurable : Measurable g
  /-- per-period costs are uniformly bounded -/
  g_bounded : ∃ C : ℝ, ∀ p, |g p| ≤ C
  /-- the transition kernel `P(· | s, a)` -/
  P : Kernel (S × A) S
  P_markov : IsMarkovKernel P
  /-- the discount factor `γ ∈ (0, 1)` -/
  γ : ℝ
  γ_pos : 0 < γ
  γ_lt_one : γ < 1
  /-- the initial distribution `ρ` -/
  ρ : Measure S
  ρ_prob : IsProbabilityMeasure ρ

attribute [instance] MDP.P_markov MDP.ρ_prob

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- A measurable stationary decision rule `π : S → A` (p. 5). -/
def MPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] : Type _ :=
  {π : S → A // Measurable π}

/-- `π ∈ Π`: the measurable stationary policy `π` is feasible, `π(s) ∈ A_s` for every `s` (p. 5). -/
def IsFeasible (M : MDP S A) (π : MPolicy S A) : Prop :=
  ∀ s, π.1 s ∈ M.As s

/-- The one-step state kernel `P(· | s, π(s))` of the chain driven by `π`. -/
noncomputable def stepKernel (M : MDP S A) (π : MPolicy S A) : Kernel S S :=
  M.P.comap (fun s => (s, π.1 s)) (measurable_id.prodMk π.2)

/-- The `t`-step kernel `s ↦ P^π_s(s_t ∈ ·)`. -/
noncomputable def iterKernel (M : MDP S A) (π : MPolicy S A) : ℕ → Kernel S S
  | 0 => Kernel.id
  | t + 1 => stepKernel M π ∘ₖ iterKernel M π t

/-- The cost-to-go `J_π(s) = E^π_s[∑_{t≥0} γ^t g_π(s_t)]` (p. 6). -/
noncomputable def costToGo (M : MDP S A) (π : MPolicy S A) (s : S) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)

/-- The discounted state-occupancy measure `η_π(·) = (1−γ) ∑_{t≥0} γ^t P^π_ρ(s_t ∈ ·)`, (2) p. 6. -/
noncomputable def occupancy (M : MDP S A) (π : MPolicy S A) : Measure S :=
  Measure.sum (fun t : ℕ => ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) • M.ρ.bind (iterKernel M π t))

/-- The discounted average cost `ℓ(π) = (1−γ) ∫ J_π dρ`, (1) p. 6. -/
noncomputable def loss (M : MDP S A) (π : MPolicy S A) : ℝ :=
  (1 - M.γ) * ∫ s, costToGo M π s ∂M.ρ

/-- The Bellman operator `(T_π J)(s) = g(s, π(s)) + γ ∫ J(s') P(ds' | s, π(s))`, (3) p. 7, with the
factor `γ` of (6), (7) and Assumption 2. -/
noncomputable def bellmanPi (M : MDP S A) (π : S → A) (J : S → ℝ) (s : S) : ℝ :=
  M.g (s, π s) + M.γ * ∫ s', J s' ∂(M.P (s, π s))

/-- The Bellman optimality operator `(TJ)(s) = min_{a ∈ A_s} [g(s, a) + γ ∫ J(s') P(ds' | s, a)]`,
(4) p. 7, with the factor `γ`. The minimum is an infimum over the nonempty set `A_s`; it is the
page's value whenever `J` is bounded (then the family is bounded below). -/
noncomputable def bellmanOpt (M : MDP S A) (J : S → ℝ) (s : S) : ℝ :=
  ⨅ a : M.As s, M.g (s, a.1) + M.γ * ∫ s', J s' ∂(M.P (s, a.1))

/-- The state-action cost-to-go `Q_π(s, a) = g(s, a) + γ ∫ J_π(s') P(ds' | s, a)`, (6) p. 7. -/
noncomputable def qFun (M : MDP S A) (π : MPolicy S A) (s : S) (a : A) : ℝ :=
  M.g (s, a) + M.γ * ∫ s', costToGo M π s' ∂(M.P (s, a))

/-- The weighted policy iteration ("Bellman") objective `B(π̄ | η, J) = ∫ (T_π̄ J)(s) η(ds)`,
(11) p. 11 and §5.1 p. 12. -/
noncomputable def bellmanObj (M : MDP S A) (πbar : S → A) (η : Measure S) (J : S → ℝ) : ℝ :=
  ∫ s, bellmanPi M πbar J s ∂η

/-- `π*` is an optimal policy: `π* ∈ Π` and `J_{π*}(s) ≤ J_π(s)` for every `π ∈ Π` and every `s`,
i.e. `J_{π*} = J* = inf_{π∈Π} J_π` (p. 6). -/
def IsOptimal (M : MDP S A) (πstar : MPolicy S A) : Prop :=
  IsFeasible M πstar ∧
    ∀ π : MPolicy S A, IsFeasible M π → ∀ s, costToGo M πstar s ≤ costToGo M π s

/-- Assumption 1 (p. 7): `η_{π*}` is absolutely continuous with respect to `ρ`. -/
def Assumption1 (M : MDP S A) (πstar : MPolicy S A) : Prop :=
  occupancy M πstar ≪ M.ρ

/-- Assumption 2 (pp. 7–8), measurable selection: for each bounded measurable `J` there is `π ∈ Π`
attaining the minimum of `g(s, a) + γ ∫ J dP(· | s, a)` over `a ∈ A_s` at every state `s`. -/
def Assumption2 (M : MDP S A) : Prop :=
  ∀ J : S → ℝ, Measurable J → (∃ C : ℝ, ∀ s, |J s| ≤ C) →
    ∃ π : MPolicy S A, IsFeasible M π ∧
      ∀ s, ∀ a ∈ M.As s, bellmanPi M π.1 J s ≤ M.g (s, a) + M.γ * ∫ s', J s' ∂(M.P (s, a))

end PGLandscape.Closure
