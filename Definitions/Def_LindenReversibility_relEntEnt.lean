import Mathlib
import Definitions.Def_QAlgorithms_Defs_BipartiteSeparability
import Definitions.Def_LindenReversibility_relEntropy

open scoped ENNReal

namespace LindenReversibility

/-- Linden, Popescu, Schumacher, Westmoreland, arXiv:quant-ph/9912039v1, eq. (11), p.3: the
relative entropy of entanglement of a state `ρ` of Bob and Claire's joint system,
`E_r(ρ) = min_{σ separable} S(ρ‖σ)`.

**Formalization Note.** Bob's and Claire's systems are arbitrary finite nonempty index types `B`,
`C` (each "including ancilla's", p.2). "Separable" is the published
`QAlgorithms.Entanglement.IsSeparableDensity`: a finite convex combination of products
`σ_B ⊗ σ_C` of density matrices (it is in particular a density matrix). The page's `min` is
written as an infimum; the minimum is attained (the separable set is compact and the relative
entropy is lower semicontinuous), so the value is the same. Natural logarithms, as in (9). -/
noncomputable def relEntEnt {B C : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype C] [DecidableEq C] [Nonempty C] (ρ : Matrix (B × C) (B × C) ℂ) : ℝ≥0∞ :=
  ⨅ (σ : Matrix (B × C) (B × C) ℂ) (_ : QAlgorithms.Entanglement.IsSeparableDensity σ),
    relEntropy ρ σ

end LindenReversibility
