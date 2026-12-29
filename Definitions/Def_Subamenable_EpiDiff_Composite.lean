import Mathlib
import Definitions.Def_Subamenable_EpiDiff_PWLQ
import Definitions.Def_NonconvexSplitting_Shared_LimitingSubdiff

open Filter Topology
open scoped InnerProductSpace

namespace Subamenable.EpiDiff

/-- The distance estimate (3.5), with the same nonnegative modulus as Definition 3.2. -/
noncomputable def MSQC {n m : ℕ} (theta : E m → EReal) (f : E n → E m)
    (xbar : E n) (kappa : ℝ) : Prop :=
  0 ≤ kappa ∧ ∃ U ∈ 𝓝 xbar,
    ∀ x ∈ U, Metric.infDist x (f ⁻¹' dom theta) ≤
      kappa * Metric.infDist (f x) (dom theta)

/-- Rockafellar–Wets twice differentiability at a point, as used by Definition 4.2. -/
def TwiceDiffAt {n m : ℕ} (f : E n → E m) (xbar : E n) : Prop :=
  (∀ᶠ x in 𝓝 xbar, DifferentiableAt ℝ f x) ∧
    DifferentiableAt ℝ (fderiv ℝ f) xbar

/-- An explicit local representation of a fully subamenable function, Definition 4.2. -/
def IsFullySubamenableRep {n m : ℕ} (phi : E n → EReal) (theta : E m → EReal)
    (f : E n → E m) (xbar : E n) : Prop :=
  xbar ∈ dom phi ∧ (∀ x, phi x ≠ ⊥) ∧
    (∃ U ∈ 𝓝 xbar, ∀ x ∈ U, phi x = theta (f x)) ∧
    TwiceDiffAt f xbar ∧ IsConvexPWLQ theta ∧
    ∃ kappa : ℝ, MSQC theta f xbar kappa

/-- The multiplier set (4.6) at `xbar`. -/
noncomputable def Lam {n m : ℕ} (theta : E m → EReal) (f : E n → E m)
    (xbar vbar : E n) : Set (E m) :=
  {lam | (fderiv ℝ f xbar).adjoint lam = vbar ∧
    lam ∈ NonconvexSplitting.Shared.LimitingSubdiff theta (f xbar)}

/-- The expression maximized in (4.7) and (5.3). -/
noncomputable def multiplierValue {n m : ℕ} (theta : E m → EReal)
    (f : E n → E m) (xbar w : E n) (lam : E m) : EReal :=
  secondSubderiv theta (f xbar) lam (fderiv ℝ f xbar w) +
    ((⟪lam, fderiv ℝ (fderiv ℝ f) xbar w w⟫_ℝ : ℝ) : EReal)

end Subamenable.EpiDiff
