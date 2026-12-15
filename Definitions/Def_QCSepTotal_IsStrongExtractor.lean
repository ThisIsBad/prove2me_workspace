import Mathlib
import Definitions.Def_SSNonExt_TV
import Definitions.Def_QCSepTotal_tv

namespace QCSepTotal

/-- A **strong `(k, ε)`-seeded extractor** (F. Le Gall, *Improved Separations between Quantum and
Classical Communication Complexity of Total Functions*, arXiv:2609.16726, held version sha256
970e1476…, §2, p.4, eq. (3)): a map `E : F₂^d × F₂^c → F₂^m`, `(u, j) ↦ E(u, j)`, whose second
argument is the seed, such that for every source `Z` on `F₂^d` with min-entropy at least `k`,
a seed `J` uniform on `F₂^c` and independent of `Z` gives
`Δ((J, E_J(Z)), U_c ⊗ U_m) ≤ ε`.

**Formalization Note.** `F₂` is `ZMod 2`. The min-entropy is the published
`SSNonExt.minEntropy` (`−log₂ max_z Pr[Z = z]`). The joint law of `(J, E(Z, J))` is built from
the law of `Z` and an independent uniform seed; `U_c ⊗ U_m` is the uniform law on the product. -/
def IsStrongExtractor {d c m : ℕ}
    (E : (Fin d → ZMod 2) → (Fin c → ZMod 2) → (Fin m → ZMod 2)) (k ε : ℝ) : Prop :=
  ∀ Z : PMF (Fin d → ZMod 2), k ≤ SSNonExt.minEntropy Z →
    tv (Z.bind fun u => (PMF.uniformOfFintype (Fin c → ZMod 2)).map fun j => (j, E u j))
      (PMF.uniformOfFintype ((Fin c → ZMod 2) × (Fin m → ZMod 2))) ≤ ε

end QCSepTotal
