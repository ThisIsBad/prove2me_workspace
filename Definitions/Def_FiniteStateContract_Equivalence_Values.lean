import Definitions.Def_FiniteStateContract_Equivalence_BSDE

open MeasureTheory
open scoped ENNReal NNReal

namespace FiniteStateContract.Equivalence
noncomputable section

open ExtFSMFG.Existence (Omega filt)
variable {m l : ℕ} {T : ℝ≥0}

/-- Equation (11): the two actual infima, with partial costs checked at every
eligible index. Best responses evaluate all competing controls for that contract and flow. -/
def OriginalValue (D : Data m l T) (κ : ℝ) (v : EReal) : Prop :=
  InfimumValue (AdmissibleContract D)
    (fun K w => InfimumValue
      (fun x : Proc m T (Action l) × Flow m =>
        Nash D K x.1 x.2 ∧ ∃ c, AgentCost D K x.1 x.2 c ∧ c ≤ (κ : EReal))
      (fun x c => PrincipalCost D K x.1 x.2 c) w) v

/-- Terminal inverse in (34), required almost surely and unique at each value.
No integrability of the recovered payment is added to the forward control class. -/
def ForwardCost (D : Data m l T) (r : Proc m T ℝ) (Y : Proc m T ℝ)
    (p : Flow m) (Q : Measure (Omega m T)) (v : EReal) : Prop :=
  ∃ ξ : Omega m T → ℝ,
    (∀ᵐ ω ∂Q, InverseValue D.U (-Y T ω) (ξ ω)) ∧
    RunningCostValue Q (fun t ω => D.c₀ t (p t) + r t ω)
      (fun ω => D.C₀ (p T) + ξ ω) v

/-- The source's phrase 'its solution' means there is a solution and all solutions
give the same defined objective. It does not introduce an infimum over solutions. -/
def ForwardControlValue (D : Data m l T) (a : Feedback m l)
    (Z : Proc m T (Vec m)) (r : Proc m T ℝ) (Y₀ : Omega m T → ℝ) (v : EReal) : Prop :=
  (∃ Y α p Q, Forward D a Z r Y₀ Y α p Q) ∧
    ∀ Y α p Q, Forward D a Z r Y₀ Y α p Q → ForwardCost D r Y p Q v

/-- The expectation constraint for the random F₀-measurable initial value. -/
def InitialEligible (D : Data m l T) (κ : ℝ) (Y₀ : Omega m T → ℝ) : Prop :=
  StronglyMeasurable[filt m T 0] Y₀ ∧
    ∃ c, IntegralValue D.P (fun ω => (Y₀ ω : EReal)) c ∧ c ≤ (κ : EReal)

/-- Equation (34), with both infima and every printed forward control retained.
If any control lacks a solution or a defined, selection-independent cost, this
value relation fails, making the missing definedness an asserted theorem obligation. -/
def ForwardValue (D : Data m l T) (a : Feedback m l) (κ : ℝ) (v : EReal) : Prop :=
  InfimumValue (InitialEligible D κ)
    (fun Y₀ w => InfimumValue
      (fun x : Proc m T (Vec m) × Proc m T ℝ =>
        ForwardZ D x.1 ∧ IsStronglyPredictable (filt m T) x.2)
      (fun x c => ForwardControlValue D a x.1 x.2 Y₀ c) w) v

end
end FiniteStateContract.Equivalence
