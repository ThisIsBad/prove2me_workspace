import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P21

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P21

open scoped Matrix ComplexConjugate

open Filter

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P03
  (PureEnsemble convexRoof pureConcurrence concurrence SchmidtData schmidtVector)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- PDF p.5, Section 2: nonnegative selective local-instrument monotonicity
on all finite positive local dimensions, and vanishing exactly on separable states.
Together with convexity below these inequalities iterate through adaptive LOCC. -/
theorem entanglement_monotones :
    Frontier30.P30.IsLOCCMonotone (fun _ _ rho => tangle rho) ∧
    Frontier30.P30.IsLOCCMonotone (fun _ _ rho => concurrence rho) ∧
    ∀ a b : ℕ, ∀ ha : 0 < a, ∀ hb : 0 < b,
      ∀ rho : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ, IsDensityMatrix rho →
        letI : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
        letI : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
        (tangle rho = 0 ↔ Entanglement.IsSeparableDensity rho) ∧
        (concurrence rho = 0 ↔ Entanglement.IsSeparableDensity rho) ∧
        ∀ U : Matrix.unitaryGroup (Fin a) ℂ, ∀ V : Matrix.unitaryGroup (Fin b) ℂ,
          let L := Matrix.kronecker (U : Matrix (Fin a) (Fin a) ℂ)
            (V : Matrix (Fin b) (Fin b) ℂ)
          tangle (L * rho * Lᴴ) = tangle rho ∧
          concurrence (L * rho * Lᴴ) = concurrence rho := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P21

end

