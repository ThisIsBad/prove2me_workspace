import Mathlib
import Definitions.Def_WildeQIT_FinDist
import Definitions.Def_pd_finite_lp

noncomputable section
open scoped BigOperators

namespace MatchingWhileLearning.DEEM
attribute [local instance] Classical.propDecidable

/-- Primitive continuum market, §§3.1–3.4. The capacity at κ is unused. -/
structure Model (I J : Type) [Fintype I] [Fintype J] where
  rho : WildeQIT.FinDist I
  rho_pos : ∀ i, 0 < rho.prob i
  kappa : J
  capacity : J → ℝ
  capacity_pos : ∀ j, j ≠ kappa → 0 < capacity j
  reward : I → J → ℝ
  reward_range : ∀ i j, reward i j ∈ Set.Icc 0 1
  empty_reward : ∀ i, reward i kappa = 0
  distinct_rows : Function.Injective reward

variable {I J : Type} [Fintype I] [Fintype J]

abbrev History (J : Type) := List (J × Bool)
abbrev Policy (J : Type) [Fintype J] := History J → WildeQIT.FinDist J
abbrev Routing (I J : Type) [Fintype J] := I → WildeQIT.FinDist J

def Imbalance (M : Model I J) : Prop :=
  ∀ (s : Finset I) (t : Finset J), s.Nonempty → M.kappa ∉ t →
    (∑ i ∈ s, M.rho.prob i) ≠ ∑ j ∈ t, M.capacity j

/-- Histories are stored newest observation first. -/
def histories [DecidableEq J] : ℕ → Finset (History J)
  | 0 => {[]}
  | k + 1 => (Finset.univ : Finset (J × Bool)).biUnion
      (fun a => (histories k).image (List.cons a))

def outcome (M : Model I J) (i : I) (a : J × Bool) : ℝ :=
  if a.2 then M.reward i a.1 else 1 - M.reward i a.1

def pathProb (M : Model I J) (pi : Policy J) (i : I) : History J → ℝ
  | [] => 1
  | a :: h => pathProb M pi i h * (pi h).prob a.1 * outcome M i a

def nu (M : Model I J) (N : ℕ) (pi : Policy J) (h : History J) (i : I) : ℝ :=
  M.rho.prob i / N * pathProb M pi i h

/-- Exact transient recursion (4)–(7), empty before time zero. -/
def transient (M : Model I J) (N : ℕ) (pi : Policy J) : ℕ → History J → I → ℝ
  | _, [], i => M.rho.prob i / N
  | 0, _ :: _, _ => 0
  | t + 1, a :: h, i => transient M N pi t h i * (pi h).prob a.1 * outcome M i a

def routing [DecidableEq J] (M : Model I J) (N : ℕ) (pi : Policy J) (i : I) (j : J) : ℝ :=
  (∑ k ∈ Finset.range N, ∑ h ∈ histories k, nu M N pi h i * (pi h).prob j) / M.rho.prob i

def payoff (M : Model I J) (x : I → J → ℝ) : ℝ :=
  ∑ i, M.rho.prob i * ∑ j, x i j * M.reward i j

def load (M : Model I J) (x : I → J → ℝ) (j : J) : ℝ := ∑ i, M.rho.prob i * x i j

def CapacityFeasible (M : Model I J) (x : I → J → ℝ) : Prop :=
  ∀ j, j ≠ M.kappa → load M x j ≤ M.capacity j

def Feasible [DecidableEq J] (M : Model I J) (N : ℕ) (pi : Policy J) : Prop :=
  CapacityFeasible M (routing M N pi)

def W [DecidableEq J] (M : Model I J) (N : ℕ) (pi : Policy J) : ℝ :=
  payoff M (routing M N pi)

def achievable [DecidableEq J] (M : Model I J) (N : ℕ) : Set (I → J → ℝ) :=
  Set.range (routing M N)

def optimalW [DecidableEq J] (M : Model I J) (N : ℕ) : ℝ :=
  sSup {v | ∃ pi : Policy J, Feasible M N pi ∧ v = W M N pi}

def pointMass [DecidableEq J] (j : J) : WildeQIT.FinDist J where
  prob k := if k = j then 1 else 0
  nonneg k := by split <;> norm_num
  sum_eq_one := by simp

def chooseOr {α : Type*} (fallback : α) (p : α → Prop) : α :=
  if h : ∃ a, p a then Classical.choose h else fallback

def OptimalRouting (M : Model I J) (x : Routing I J) : Prop :=
  CapacityFeasible M (fun i => (x i).prob) ∧
  ∀ y : Routing I J, CapacityFeasible M (fun i => (y i).prob) →
    payoff M (fun i => (y i).prob) ≤ payoff M (fun i => (x i).prob)

def xStar [DecidableEq J] (M : Model I J) : Routing I J :=
  chooseOr (fun _ => pointMass M.kappa) (OptimalRouting M)

def VStar [DecidableEq J] (M : Model I J) : ℝ :=
  payoff M (fun i => (xStar M i).prob)

/-- The benchmark dual (63)–(64) as a general finite LP: variables are job
prices and worker values; each constraint is one worker/job pair. -/
def benchmarkDual [DecidableEq I] [DecidableEq J] (M : Model I J) :
    PrimalDual.FinitePrimalDual (J ⊕ I) (I × J) where
  coeff z ij := match z with
    | .inl j => if j = ij.2 then 1 else 0
    | .inr i => if i = ij.1 then 1 else 0
  rhs ij := M.reward ij.1 ij.2
  cost z := match z with
    | .inl j => if j = M.kappa then 0 else M.capacity j
    | .inr i => M.rho.prob i

def DualFeasible [DecidableEq I] [DecidableEq J] (M : Model I J) (z : J ⊕ I → ℝ) : Prop :=
  (benchmarkDual M).PrimalFeasible z ∧ z (.inl M.kappa) = 0

def OptimalDual [DecidableEq I] [DecidableEq J] (M : Model I J) (z : J ⊕ I → ℝ) : Prop :=
  DualFeasible M z ∧ ∀ w, DualFeasible M w →
    (benchmarkDual M).primalObjective z ≤ (benchmarkDual M).primalObjective w

def dualStar [DecidableEq I] [DecidableEq J] (M : Model I J) : J ⊕ I → ℝ :=
  chooseOr (fun _ => 0) (OptimalDual M)

def price [DecidableEq I] [DecidableEq J] (M : Model I J) (j : J) : ℝ := dualStar M (.inl j)

def U [DecidableEq I] [DecidableEq J] (M : Model I J) (i : I) : ℝ :=
  sSup (Set.range (fun j => M.reward i j - price M j))

def bestJobs [DecidableEq I] [DecidableEq J] (M : Model I J) (i : I) : Set J :=
  {j | M.reward i j - price M j = U M i}

def strong [DecidableEq I] [DecidableEq J] (M : Model I J) (i : I) : Set I :=
  {i' | ∃ j, j ∈ bestJobs M i ∧ j ∉ bestJobs M i'}

def Difficult [DecidableEq I] [DecidableEq J] (M : Model I J) (i i' : I) : Prop :=
  i ≠ i' ∧ (∀ j ∈ bestJobs M i, M.reward i j = M.reward i' j) ∧ i' ∈ strong M i

end MatchingWhileLearning.DEEM
