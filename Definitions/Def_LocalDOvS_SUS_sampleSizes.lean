import Mathlib
import Definitions.Def_LocalDOvS_SUS_nLook
import Definitions.Def_LocalDOvS_SUS_nFin

open scoped NNReal

namespace LocalDOvS.SUS

/-- The sample sizes at which the corrected shrinking uniform sampling algorithm ever computes
an empirical mean (Zhang–Zheng–Lavaei, arXiv:2012.02427v2, Algorithm 2, pp.15–16, corrected):
`L := {n(M) : 3 ≤ M ≤ N} ∪ {n_fin}`. -/
noncomputable def sampleSizes (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) : Finset ℕ :=
  (Finset.Icc 3 N).image (nLook N σ ε δ) ∪ {nFin N σ ε δ}

end LocalDOvS.SUS
