import Mathlib
import Definitions.Def_StochAutoreg_IsPlacement
import Definitions.Def_StochAutoreg_root
import Definitions.Def_StochAutoreg_isolate
import Definitions.Def_StochAutoreg_qE2E

namespace StochAutoreg

/-- **Lemma 6.1** (isolated roots). For `M ≥ 2` and `K ≥ 1` there are distinct strings `r₁, …, r_K` such that arbitrary
one-step laws may be prescribed at `r_j z` for `|z| < M`, while the final law at every prompt other than the `r_j` is
independent of these prescriptions. Doron-Arad–Mehalel–Mossel, *Stochastic Autoregressive Learning*, arXiv:2608.07224, Lemma 6.1, p.12.

**Formalization Note.** The statement has two parts: placements of size `K` exist, and every placement `b`, of any index
type, has the property with the explicit completion `isolate` of the paper's proof. -/
theorem lemma_6_1 (M K : ℕ) (hM : 2 ≤ M) (hK : 1 ≤ K) :
    (∃ b : Fin K → List Bool, IsPlacement b) ∧
    ∀ {ι : Type} (b : ι → List Bool), IsPlacement b →
      Function.Injective (root b) ∧
      (∀ (π : ι → List Bool → unitInterval) (j : ι) (z : List Bool), z.length < M →
        isolate M b π (root b j ++ z) = π j z) ∧
      ∀ (π π' : ι → List Bool → unitInterval) (x : List Bool), x ∉ Set.range (root b) →
        qE2E (isolate M b π) M x = qE2E (isolate M b π') M x := by sorry

end StochAutoreg

