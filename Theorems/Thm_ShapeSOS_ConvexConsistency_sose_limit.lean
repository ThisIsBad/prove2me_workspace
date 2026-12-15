import Definitions.Def_ShapeSOS_ConvexConsistency_Estimators

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

namespace ShapeSOS.ConvexConsistency

theorem sose_limit (n : ℕ) (hn : 0 < n) (B : Box n) (m d r : ℕ)
    (xs : ℕ → Vec n) (ys : ℕ → ℝ) (hxs : ∀ i < m, xs i ∈ B.carrier)
    (hident : Identifiable m d xs) :
    (∀ gbar : Poly n, Minimizes (convexClass B d) (empiricalLoss m xs ys) gbar →
      ∀ gtilde : ℕ → Poly n,
        (∀ᶠ d' in atTop, Minimizes (convexSOSFeasible B d' r)
          (empiricalLoss m xs ys) (gtilde d')) →
        Tendsto (fun d' => uniformError B.carrier (value gbar) (value (gtilde d')))
          atTop (𝓝 0)) ∧
    (∀ (K : DerivativeBounds n) (f : Vec n → ℝ), K.oneSided →
      HasBoundedDerivatives B K f →
      ∀ hbar : Poly n, Minimizes (printedDerivativeClass B K f d)
        (empiricalLoss m xs ys) hbar →
      ∀ htilde : ℕ → Poly n,
        (∀ᶠ d' in atTop, Minimizes (derivativeSOSFeasible B K d' r)
          (empiricalLoss m xs ys) (htilde d')) →
        Tendsto (fun d' => uniformError B.carrier (value hbar) (value (htilde d')))
          atTop (𝓝 0)) := by sorry

end ShapeSOS.ConvexConsistency

