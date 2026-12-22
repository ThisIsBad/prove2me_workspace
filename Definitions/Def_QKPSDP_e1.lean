import Mathlib

namespace QKPSDP

/-- Tang & Toh, arXiv:2303.06599v1, p.3 (below (SQKELR)): "`e₁ ∈ ℝʳ` is such that its first entry
is 1 and all other entries are zero."

**Formalization Note** Indices of `ℝʳ` are `Fin r`, from 0, so the paper's first entry is index
`0`; `[NeZero r]` (i.e. `r ≥ 1`) is needed for that index to exist. Every theorem of the mission
assumes `r ≥ 3`, which implies it. -/
noncomputable def e1 (r : ℕ) [NeZero r] : Fin r → ℝ :=
  Pi.single 0 1

end QKPSDP
