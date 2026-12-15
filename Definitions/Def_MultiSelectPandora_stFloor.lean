import Mathlib

namespace MultiSelectPandora

/-- **The floor `α_k`**, the last entry of a state. Beyhaghi–Han–Luqman manuscript, §2.2, p.6 (PDF p.7).

**Formalization Note.** At `k = 0` there is no floor and the value is the junk `0`; every result that uses it assumes `1 ≤ k`. -/
noncomputable def stFloor {k : ℕ} (α : Fin k → ℝ) : ℝ := if h : 0 < k then α ⟨k - 1, by omega⟩ else 0

end MultiSelectPandora
