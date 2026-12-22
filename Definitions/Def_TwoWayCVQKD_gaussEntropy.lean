import Mathlib
import Definitions.Def_QAlgorithms_Papers_Independent_Information100_P49
import Definitions.Def_QAlgorithms_Papers_Independent_Claimed50_P19
import Definitions.Def_GaussianGLOCC_sympSpec
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)
open QAlgorithms.Papers.Independent.Information100.P49 (symplecticEntropy)
open GaussianGLOCC (sympSpec)

namespace TwoWayCVQKD

/-- Pirandola, Mancini, Lloyd, Braunstein, arXiv:quant-ph/0611167v3, Eq. (2), p.6: the entropy
`S(ρ) = ∑ₖ g(νₖ)` of a Gaussian state with covariance matrix `V`, a sum over the symplectic
eigenvalues with multiplicity.

**Formalization Note** `sympSpec` is the published ordered symplectic spectrum (each symplectic
eigenvalue listed once per mode), and `symplecticEntropy` is the published function
`g(ν) = ((ν+1)/2) log((ν+1)/2) - ((ν-1)/2) log((ν-1)/2)` of Eq. (3), with `g(1) = 0`, in nats.
That Eq. (2) is the von Neumann entropy of the Gaussian density operator is the paper's cited
result [35]; this mission works at the covariance-matrix level, as the paper does. -/
noncomputable def gaussEntropy {n : ℕ} (V : Cov n) : ℝ :=
  ∑ k, symplecticEntropy (sympSpec V k)

end TwoWayCVQKD
