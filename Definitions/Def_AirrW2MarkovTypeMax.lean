/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-5M83FN6Y0E9VBRPV)
  Markov Type Controls Maximal Displacement (Sharp Constant √(88e/3) for p >= 2)
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AirrW2MarkovTypeMax

open Finset

/-- A finite reversible Markov chain on `Fin m` with stationary distribution `π` and
    transition matrix `P`. -/
structure RevChain (m : ℕ) where
  P : Fin m → Fin m → ℝ
  π : Fin m → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  P_row_sum : ∀ i, ∑ j : Fin m, P i j = 1
  π_nonneg : ∀ i, 0 ≤ π i
  π_sum : ∑ i : Fin m, π i = 1
  reversible : ∀ i j, π i * P i j = π j * P j i

/-- Exact probability weight of a length-`t` trajectory `γ : Fin (t + 1) → Fin m` started at `π`. -/
noncomputable def pathProb {m t : ℕ} (C : RevChain m) (γ : Fin (t + 1) → Fin m) : ℝ :=
  C.π (γ 0) * ∏ k : Fin t, C.P (γ k.castSucc) (γ k.succ)

/-- Expected `p`-th power of the `t`-step endpoint displacement `𝔼[d(f(X_t), f(X_0))^p]`. -/
noncomputable def endpointDisp {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ γ : Fin (t + 1) → Fin m, pathProb C γ * (dist (f (γ (Fin.last t))) (f (γ 0))) ^ p

/-- Maximum distance along a trajectory `γ` from its starting point `f(γ 0)`. -/
noncomputable def pathMaxDist {m t : ℕ} {X : Type} [MetricSpace X]
    (f : Fin m → X) (γ : Fin (t + 1) → Fin m) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (t + 1) => dist (f (γ k)) (f (γ 0)))

/-- Expected `p`-th power of the maximal displacement `𝔼[(max_{0 ≤ k ≤ t} d(f(X_k), f(X_0)))^p]`. -/
noncomputable def maxDisp {m : ℕ} {X : Type} [MetricSpace X]
    (C : RevChain m) (f : Fin m → X) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ γ : Fin (t + 1) → Fin m, pathProb C γ * (pathMaxDist f γ) ^ p

/-- A metric space `X` has `p`-Markov type with constant `M >= 0`. -/
def HasMarkovType (X : Type) [MetricSpace X] (p M : ℝ) : Prop :=
  0 ≤ M ∧
  ∀ (m t : ℕ) (C : RevChain m) (f : Fin m → X),
    endpointDisp C f p t ≤ M ^ p * (t : ℝ) * endpointDisp C f p 1

/-- A metric space `X` has maximal `p`-Markov type with constant `K >= 0`. -/
def HasMaxMarkovType (X : Type) [MetricSpace X] (p K : ℝ) : Prop :=
  0 ≤ K ∧
  ∀ (m t : ℕ) (C : RevChain m) (f : Fin m → X),
    maxDisp C f p t ≤ K ^ p * (t : ℝ) * endpointDisp C f p 1

end AirrW2MarkovTypeMax
