import Mathlib
import Definitions.Def_ChvatalSankoff_Automaton

set_option autoImplicit false

namespace ChvatalSankoff

/-- **Lemma 3.1 (covering)** (Tomar, Certified upper bounds for the Chvátal–Sankoff constant, hexagon:2611.00467v1, p. 5). Let `h ≥ 2` and let `A, B ∈ Σ^n` have the canonical
decomposition `p_1, …, p_m`. Then the inputs `µ(p_1), …, µ(p_m)`, fed to `M_h` from `q_0`, are all
accepted.

**Formalization Note.** `run q ps` is `some q'` exactly when every pair of `ps` is accepted when it
is read, so `isSome` says that all inputs are accepted. The case `m = 0` is the empty run. -/
theorem lemma_3_1 (h : ℕ) (hh : 2 ≤ h) (n : ℕ) (A B : List Bool)
    (hA : A.length = n) (hB : B.length = n) :
    (run (startState h) ((canonicalDecomposition A B).map (truncate h))).isSome = true := by sorry

end ChvatalSankoff

