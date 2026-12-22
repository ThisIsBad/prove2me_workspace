import Mathlib
import Definitions.Def_DuanEP_Pure_numberProj

open scoped ENNReal

namespace DuanEP.Pure

/-- The Born probability `‖(P_j ⊗ 1_B) ψ‖²` of outcome `j` of the QND measurement of the total
excitation number on the `A` side (Duan, Giedke, Cirac, Zoller, *Entanglement purification of Gaussian continuous variable quantum states*, arXiv:quant-ph/9912017v2, p. 2: "with probability `p_j`").

**Formalization Note** The sum is taken in `ℝ≥0∞`, so it has no junk value for a non-summable
family. It is the actual Born probability, not the paper's closed form (that identity is the
milestone `qnd_outcome_law`). -/
noncomputable def bornProb {m : ℕ} (ψ : (Fin m → ℕ) × (Fin m → ℕ) → ℂ) (j : ℕ) : ℝ≥0∞ :=
  ∑' p, (‖numberProj j ψ p‖₊ : ℝ≥0∞) ^ 2

end DuanEP.Pure
