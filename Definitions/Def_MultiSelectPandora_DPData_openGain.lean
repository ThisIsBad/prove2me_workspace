import Mathlib
import Definitions.Def_MultiSelectPandora_DPData
import Definitions.Def_MultiSelectPandora_stFloor

namespace MultiSelectPandora

/-- **The marginal reward of opening.** Beyhaghi–Han–Luqman manuscript, Table 1, p.7 (PDF p.8):
`g(α, a⁰_i) = max{α_k, v_i} − α_k − c_i`; Definition 3.19, p.14 (PDF p.15). -/
noncomputable def DPData.openGain {n : ℕ} {s : Fin n → ℕ} (J : DPData n s) {k : ℕ} (α : Fin k → ℝ) (i : Fin n)
    (j : Fin (s i)) : ℝ :=
  max (J.w i j - stFloor α) 0 - J.c i

end MultiSelectPandora
