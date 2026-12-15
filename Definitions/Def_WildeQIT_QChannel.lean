import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

/-!
Wilde, *Quantum Information Theory* (2nd ed.), §4.4.1, Definition 4.4.3 (Quantum Channel)
and Theorem 4.4.1 (Choi–Kraus).

Definition 4.4.3: "A quantum channel is a linear, completely positive, trace preserving map."

Theorem 4.4.1 (Choi–Kraus): a map `𝒩 : L(ℋ_A) → L(ℋ_B)` is linear, completely positive and
trace-preserving if and only if it has a Choi–Kraus decomposition
`𝒩(X_A) = ∑_l V_l X_A V_l†` with `V_l ∈ L(ℋ_A, ℋ_B)` and `∑_l V_l† V_l = I_A`.

We represent a quantum channel by such a Kraus decomposition.
-/

open Matrix

namespace WildeQIT

/-- **Quantum channel `𝒩 : L(ℋ_A) → L(ℋ_B)` in Choi–Kraus form** (Definition 4.4.3 via
Theorem 4.4.1): a finite family of Kraus operators `K i : Matrix b a ℂ` (maps `ℋ_A → ℋ_B`)
satisfying the completeness relation `∑ i, (K i)† (K i) = I_A`. -/
structure QChannel (a b : Type) [Fintype a] [Fintype b] [DecidableEq a] where
  /-- The index type of the Kraus family. -/
  ι : Type
  /-- The Kraus family is finite. -/
  [instFintype : Fintype ι]
  /-- The Kraus operators `V_l ∈ L(ℋ_A, ℋ_B)`. -/
  K : ι → Matrix b a ℂ
  /-- The completeness relation `∑_l V_l† V_l = I_A` (trace preservation). -/
  complete : ∑ i, (K i)ᴴ * K i = 1

attribute [instance] QChannel.instFintype

/-- **Action of the channel**: `𝒩(X) = ∑_l V_l X V_l†`. -/
def QChannel.apply {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (N : QChannel a b) (X : Matrix a a ℂ) : Matrix b b ℂ :=
  ∑ i, N.K i * X * (N.K i)ᴴ

end WildeQIT
