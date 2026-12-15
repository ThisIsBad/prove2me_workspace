import Mathlib
import Definitions.Def_ConstructiveMOE_Sanov

open Matrix

/-!
# The finite-dimensional operators `T_A`

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.1, p. 6, (3.6)–(3.7) (and (2.9), p. 5).

For a `k × k` matrix `A`, `T_A := Σ_{i ≠ j} A_ij U_i* U_j = Σ_{i ≠ j} A_ij λ_G(a_i^{−1} a_j)` (3.7),
a `d × d` matrix acting on `ℓ²(G)`, `G = SL₂(Z/MZ)`; `*` is the conjugate transpose. The normalized
trace `τ_d(T) = Tr(T)/d` (3.6) is `ConstructiveMOE.ntr` (module `Channel`).
-/

namespace ConstructiveMOE

noncomputable section

/-- `T_A := Σ_{i ≠ j} A_ij U_i* U_j` (3.7). -/
def TA (k m : ℕ) [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  ∑ i, ∑ j, if i = j then 0 else A i j • ((Ugen k m i)ᴴ * Ugen k m j)

end

end ConstructiveMOE
