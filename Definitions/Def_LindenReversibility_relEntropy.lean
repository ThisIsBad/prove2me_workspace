import Mathlib

open scoped ENNReal

namespace LindenReversibility

open Classical in
/-- Linden, Popescu, Schumacher, Westmoreland, *Reversibility of local transformations of
multiparticle entanglement*, arXiv:quant-ph/9912039v1, eq. (9), p.2: the (Umegaki) relative
entropy `S(ρ‖σ) = Tr ρ ln ρ − Tr ρ ln σ`.

**Formalization Note.** Natural logarithms, as printed ("ln"). The value lies in `ℝ≥0∞`: it is
`+∞` unless `supp ρ ⊆ supp σ`, written as `ker σ ≤ ker ρ`; this guard is what makes the junk
value `log 0 = 0` of `cfc Real.log σ` on `ker σ` harmless. `x ln x` is the continuous function
with value `0` at `0`. On density matrices the real number inside is `≥ 0` (Klein's inequality),
so `ENNReal.ofReal` loses nothing there; every statement of this mission applies it to density
matrices only. The body is that of the published `QAlgorithms.QuantumLoss.umegakiEntropy`
(`Def_QAlgorithms_Defs_ExtendedQuantumEntropy`) without its two density-proof arguments, which
cannot be supplied inside the infimum defining the relative entropy of entanglement. -/
noncomputable def relEntropy {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) : ℝ≥0∞ :=
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    ENNReal.ofReal (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re
  else ⊤

end LindenReversibility
