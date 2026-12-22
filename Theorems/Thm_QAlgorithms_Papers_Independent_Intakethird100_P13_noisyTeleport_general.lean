import Definitions.Def_QAlgorithms_Papers_Independent_Intakethird100_P13

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Intakethird100.P13

attribute [local instance] Classical.propDecidable Classical.decEq

/-- arXiv:1706.05384v2 PDF p.5, Theorem 11 and Eqs.(37)--(39).
The physical Bell instrument is characterized; no affine-form hypothesis is assumed. -/
theorem noisyTeleport_general (tau : ResourceOp) (htau : IsDensityMatrix tau)
    (p : Fin 4 → Fin 4 → ℝ) (hp : ClassicalTeleportationLaw p) :
    IsChannel (noisyTeleport tau p) ∧ noisyTeleport tau p =
      QAlgorithms.QubitChannels.blochAffineMap
        (fun i => fCoordinate tau p i 0)
        (fun i j => fCoordinate tau p i j.succ) := by sorry

end QAlgorithms.Papers.Independent.Intakethird100.P13

end

