import Mathlib
import Definitions.Def_BSSSampleRobust_Asymptotic_Policy
import Definitions.Def_BSSSampleRobust_Asymptotic_Transport

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

open scoped ENNReal Classical

namespace BSSSampleRobust.Asymptotic

/-- A Borel law and a known convex superset of its topological support. -/
structure Sampling (p : ℝ≥0∞) [Fact (1 ≤ p)] (ι : Type) [Fintype ι] where
  law : Measure (Vec p ι)
  probability : IsProbabilityMeasure law
  known : Set (Vec p ι)
  convex_known : Convex ℝ known
  support_subset : law.support ⊆ known
  full_known : law known = 1

attribute [instance] Sampling.probability

def sampleLaw {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]
    (S : Sampling p ι) : Measure (ℕ → Vec p ι) :=
  Measure.infinitePi (fun _ : ℕ => S.law)

def sampleBall {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]
    (S : Sampling p ι) (ω : ℕ → Vec p ι) (ε : ℕ → ℝ) (N j : ℕ) : Set (Vec p ι) :=
  {z | z ∈ S.known ∧ ‖z - ω j‖ ≤ ε N}

def sampleUnion {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]
    (S : Sampling p ι) (ω : ℕ → Vec p ι) (ε : ℕ → ℝ) (N : ℕ) : Set (Vec p ι) :=
  ⋃ j : Fin N, sampleBall S ω ε N j.val

def lightTail {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type} [Fintype ι]
    (P : Measure (Vec p ι)) : Prop :=
  ∃ a : ℝ, 1 < a ∧ expectation P (fun z => (Real.exp (‖z‖ ^ a) : EReal)) < ⊤

def radiusRate (d : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, 1 ≤ N →
    ε N = κ * (N : ℝ) ^ (-(1 : ℝ) / (max 3 (d + 1) : ℕ))

def empiricalRate (d : ℕ) (κ : ℝ) (N : ℕ) : ℝ :=
  if d = 1 then κ * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.log N
  else κ * (N : ℝ) ^ (-(1 : ℝ) / d) * (Real.log N) ^ 2

def uniformError (d N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 : ℝ) / ((d + 1) * (d + 2) : ℕ)) * Real.log N

def coverageScale (d N : ℕ) : ℝ :=
  (N : ℝ) ^ ((1 : ℝ) / (d + 1 : ℕ)) / (Real.log N) ^ (d + 1)

end BSSSampleRobust.Asymptotic
