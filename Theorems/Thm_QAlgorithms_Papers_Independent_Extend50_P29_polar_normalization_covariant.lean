import Definitions.Def_QAlgorithms_Papers_Independent_Extend50_P29

noncomputable section

open MeasureTheory MeasureTheory.Measure

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

namespace QAlgorithms.Papers.Independent.Extend50.P29

open QAlgorithms.Papers.Independent.Information100.P32 (evolution)

open QAlgorithms.Papers.Independent.Next46.P39 (inverseSqrt rectAct)

open QAlgorithms.Papers.Independent.Support21.P09 (groupLeftRegular)

/-- PDF pp.8--9: pointwise polar normalization is a covariant isometry on
its full-rank domain. No almost-sure full-rank hypothesis is substituted for this domain. -/
theorem polar_normalization_covariant
    {G : Type} [Group G] [Fintype G] {n : ℕ} (hn : 1 ≤ n)
    (ψ : EuclideanSpace ℂ (Fin (n + 1) → G))
    (hstate : IsState ψ) (hinv : RegularInvariant ψ)
    (hfull : ((reshapedEncoder ψ)ᴴ * reshapedEncoder ψ).PosDef) :
    (polarEncoder ψ)ᴴ * polarEncoder ψ = 1 ∧
    (∀ g, localTensorMatrix (fun _ : Fin n => groupLeftRegular g) * reshapedEncoder ψ =
      reshapedEncoder ψ * groupLeftRegular g) ∧
    (∀ g, localTensorMatrix (fun _ : Fin n => groupLeftRegular g) * polarEncoder ψ =
      polarEncoder ψ * groupLeftRegular g) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P29

end

