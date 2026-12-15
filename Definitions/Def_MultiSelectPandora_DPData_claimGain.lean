import Mathlib
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_stFloor

namespace MultiSelectPandora

/-- **The marginal reward of a closed claim.** Beyhaghi–Han–Luqman manuscript, Table 1, p.7 (PDF p.8):
`g(α, a¹_i) = (E[v_i] − α_k)_+`; Definition 3.19, p.14 (PDF p.15). -/
noncomputable def DPData.claimGain {n : ℕ} {s : Fin n → ℕ} (J : DPData n s) {k : ℕ} (α : Fin k → ℝ) (i : Fin n) : ℝ :=
  max (J.b i - stFloor α) 0

end MultiSelectPandora
