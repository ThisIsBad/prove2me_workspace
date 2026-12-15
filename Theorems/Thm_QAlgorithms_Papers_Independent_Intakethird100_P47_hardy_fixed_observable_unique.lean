import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

namespace QAlgorithms.Papers.Independent.Intakethird100.P47

open scoped ComplexConjugate

open scoped BigOperators

/-- II A, PDF pp.2–3: for fixed observables (3), the constructed Hardy state spans S-perp,
is a normalized entangled state satisfying (1), and is the unique density satisfying (1).
Density equality removes global phase; this does not identify states with different parameters. -/
theorem hardy_fixed_observable_unique (d : HardyParameters) :
    Module.finrank ℂ ((hardySpan d)ᗮ) = 1 ∧
    (∀ i : Fin 4, IsState (hardyGS d i)) ∧
    (∀ i : Fin 3, 0 < gsDenominatorSq
      ((List.ofFn (hardyGS d)).take (i.val + 1)) (hardyPhi d i.succ)) ∧
    IsDensityMatrix (pureDensity (psiH d)) ∧
    HardyConditions (hardyBehavior d (pureDensity (psiH d))) ∧
    (¬ ∃ u v : EuclideanSpace ℂ Bool, psiH d = tensorVec u v) ∧
    (∀ rho : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      IsDensityMatrix rho → HardyConditions (hardyBehavior d rho) →
        rho = pureDensity (psiH d)) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P47

