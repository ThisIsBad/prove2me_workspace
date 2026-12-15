import Mathlib
import Definitions.Def_MultiSelectPandora_DPAct

namespace MultiSelectPandora

/-- **A policy of the dynamic program**: the next action as a function of the history of (action, position).
Beyhaghi–Han–Luqman manuscript, §3.1, p.7 (PDF p.8): "A policy chooses each action as a function of the history so far".

**Formalization Note.** The position is the support position that came up on an opening and `0` otherwise. A policy may read
positions; `IsSDiscretized` is the class that reads only the values `w_i`. Policies are deterministic. -/
abbrev DPPolicy (n : ℕ) : Type := List (DPAct n × ℕ) → DPAct n

end MultiSelectPandora
