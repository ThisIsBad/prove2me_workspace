import Mathlib
import Definitions.Def_MultiSelectPandora_Inst
import Definitions.Def_MultiSelectPandora_capped

namespace MultiSelectPandora

/-- **The proxy `Φ(U, α)`, through the floor `a = α_k`.** Beyhaghi–Han–Luqman manuscript, Definition 3.12, p.10 (PDF p.11):
`Φ(U, α) := Σ_{i ∈ U} E[(κ_i − α_k)_+]`.

**Formalization Note.** `Phi` takes the floor, not the state, so Remark 3.13 holds by definition. -/
noncomputable def Phi (I : Inst) (U : Finset (Fin I.n)) (a : ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j, I.prob i j * max (capped I i j - a) 0

end MultiSelectPandora
