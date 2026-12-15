import Mathlib
import Definitions.Def_OracleDistill_Channels
import Definitions.Def_OracleDistill_Entropy
import Definitions.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 26** (Expectation of high-weight `Z` strings under Construction 2; arXiv:2609.31596v1,
Lemma 26, p. 67). For every `e` with `|e| > 2r`, the seed state of Construction 2 satisfies
`⟨Θ_s|Z^e|Θ_s⟩ = M_{2r}^{−1}` (D18). -/
theorem lemma_26 (n r : ℕ) (e : Bits n) (he : 2 * r < weight e) :
    ip (c2Seed n r) (zStr e *ᵥ c2Seed n r) = ((Mr n (2 * r) : ℝ) : ℂ)⁻¹ := by sorry

end OracleDistill

