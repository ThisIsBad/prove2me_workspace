import Mathlib
import Definitions.Def_DupacovaWets_Consistency_ExtendedFunctions

open Filter Topology
open scoped InnerProductSpace

namespace Subamenable.EpiDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Local notation for the published effective-domain definition. -/
abbrev dom {n : ℕ} (phi : E n → EReal) : Set (E n) :=
  DupacovaWets.Consistency.effDom phi

/-- Bouligand tangent directions, equation (2.1). -/
def tangentCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Omega : Set X) (xbar : X) : Set X :=
  {w | ∃ (t : ℕ → ℝ) (u : ℕ → X),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto u atTop (𝓝 w) ∧ ∀ k, xbar + t k • u k ∈ Omega}

/-- The second-order tangent set, equation (2.17). -/
def secondTangentSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Omega : Set X) (xbar w : X) : Set X :=
  {z | ∃ (t : ℕ → ℝ) (u : ℕ → X),
    (∀ k, 0 < t k) ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto u atTop (𝓝 z) ∧
    ∀ k, xbar + t k • w + (t k ^ 2 / 2) • u k ∈ Omega}

/-- The first subderivative, equation (2.11), at a finite base value. -/
noncomputable def subderiv {n : ℕ} (phi : E n → EReal) (xbar w : E n) : EReal :=
  Filter.liminf
    (fun p : ℝ × E n =>
      (phi (xbar + p.1 • p.2) - (((phi xbar).toReal : ℝ) : EReal)) *
        ((p.1⁻¹ : ℝ) : EReal))
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w)

/-- The second-order difference quotient from (2.15). -/
noncomputable def delta2 {n : ℕ} (phi : E n → EReal) (xbar vbar w : E n)
    (t : ℝ) : EReal :=
  (phi (xbar + t • w) -
    (((phi xbar).toReal + t * ⟪vbar, w⟫_ℝ : ℝ) : EReal)) *
      ((2 / t ^ 2 : ℝ) : EReal)

/-- The second subderivative, equation (2.15). -/
noncomputable def secondSubderiv {n : ℕ} (phi : E n → EReal)
    (xbar vbar w : E n) : EReal :=
  Filter.liminf (fun p : ℝ × E n => delta2 phi xbar vbar p.2 p.1)
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w)

/-- Proper twice epi-differentiability, through the equivalent sequential test (2.16). -/
def IsProperlyTwiceEpiDiff {n : ℕ} (phi : E n → EReal) (xbar vbar : E n) : Prop :=
  (∀ w : E n, ∀ t : ℕ → ℝ,
      (∀ k, 0 < t k) → Tendsto t atTop (𝓝 0) →
      ∃ u : ℕ → E n, Tendsto u atTop (𝓝 w) ∧
        Tendsto (fun k => delta2 phi xbar vbar (u k) (t k)) atTop
          (𝓝 (secondSubderiv phi xbar vbar w))) ∧
    (∀ w : E n, secondSubderiv phi xbar vbar w ≠ ⊥) ∧
    ∃ w : E n, secondSubderiv phi xbar vbar w ≠ ⊤

/-- The proximal subdifferential of (4.1). -/
def proxSubdiff {n : ℕ} (phi : E n → EReal) (xbar : E n) : Set (E n) :=
  {vbar | phi xbar ≠ ⊤ ∧ ∃ gamma r : ℝ, 0 < gamma ∧ 0 < r ∧
    ∀ x : E n, ‖x - xbar‖ ≤ gamma →
      (((phi xbar).toReal + ⟪vbar, x - xbar⟫_ℝ -
        r / 2 * ‖x - xbar‖ ^ 2 : ℝ) : EReal) ≤ phi x}

/-- The critical cone of (4.4). -/
def criticalCone {n : ℕ} (phi : E n → EReal) (xbar vbar : E n) : Set (E n) :=
  {w | subderiv phi xbar w = ((⟪vbar, w⟫_ℝ : ℝ) : EReal)}

/-- Parabolic subderivative of (4.11); the base and first subderivative are finite
in every use of this definition. -/
noncomputable def parabolicSubderiv {n : ℕ} (phi : E n → EReal)
    (xbar w z : E n) : EReal :=
  Filter.liminf
    (fun p : ℝ × E n =>
      (phi (xbar + p.1 • w + (p.1 ^ 2 / 2) • p.2) -
        (((phi xbar).toReal + p.1 * (subderiv phi xbar w).toReal : ℝ) : EReal)) *
          ((2 / p.1 ^ 2 : ℝ) : EReal))
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 z)

end Subamenable.EpiDiff
