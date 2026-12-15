import Definitions.Def_WildeQIT_Degradable_isometricExtension
import Definitions.Def_WildeQIT_partialTrace

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, §13.5.1, p. 412 ("any quantum channel `N_{A′→B}` has a complementary channel
`N^c_{A′→E}`, realized by considering an isometric extension of the channel and tracing over
Bob's system"); Definition 5.2.2.
-/

open Matrix

namespace WildeQIT.Degradable

/-- **Complementary channel `N^c_{A′→E}`** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 412): the isometric extension followed by
the partial trace over Bob's system, `N^c(ρ) = Tr_B(U^N ρ U^N†)`.

**Formalization Note.** Uses the canonical isometric extension `isometricExtension N`, with
environment `N.ι`; the result has entries `N^c(ρ)_{ij} = Tr(Kᵢ ρ Kⱼ†)`. The partial trace over
the left factor `B` of `b × N.ι` is the published `WildeQIT.partialTraceLeft`. -/
def complementaryApply {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (N : QChannel a b)
    (ρ : Matrix a a ℂ) : Matrix N.ι N.ι ℂ :=
  partialTraceLeft (isometricExtension N * ρ * (isometricExtension N)ᴴ)

end WildeQIT.Degradable
