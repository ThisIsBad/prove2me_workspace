import Mathlib
import Definitions.Def_ColourCodeMWD_CrossingSubgadget

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-- Walters–Turner, arXiv:2603.04234v1, Lemma 4, p. 13. Every finite error-set `E` covering
the multi-colour crossing subgadget — i.e. whose syndrome agrees with the subgadget's
defects at every node of the syndrome box — has at least four errors meeting a node of the
syndrome box. -/
theorem lemma_4 (E : Finset Triangle)
    (hE : ∀ p ∈ syndromeBox, p ∈ syndromeOf E ↔ p ∈ crossingSubgadget) :
    4 ≤ (E.filter (fun t => (triangleVertices t ∩ syndromeBox).Nonempty)).card := by sorry

end ColourCodeMWD

