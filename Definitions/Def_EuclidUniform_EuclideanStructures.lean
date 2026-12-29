import Mathlib
import Definitions.Def_EuclidUniform_PartialStructure
import Definitions.Def_EuclidUniform_IntrinsicCalls

namespace EuclidUniform

/-!
# The structures N₀ = (ℕ, rem, eq₀) and N_ε = (ℕ, rem, eq₀, eq₁)

Davies, *The Euclidean algorithm is not optimal among uniform processes*, hexagon:2610.00604v1,
Section 5, p. 7.

**Formalization Note.**
* Both structures are instances of `remStructure C = (ℕ, rem, (eq_c)_{c ∈ C})`: `C = {0}` gives
  N₀ and `C = {0, 1}` gives N_ε. The constant `c` is part of the symbol `eq_c`, not an element
  supplied to the computation.
* The remainder is the partial operation of p. 7, undefined at second argument 0.
* The paper's N₀ is not the structure called N₀ in Moschovakis's book.
-/

/-- The symbols: the remainder, and a test `eq_c` for each `c ∈ C`. -/
inductive RemSymbol (C : Set ℕ) : Type
  | rem : RemSymbol C
  | eq (c : C) : RemSymbol C

/-- The vocabulary with a binary remainder and unary tests `eq_c`, `c ∈ C`. -/
def remVocabulary (C : Set ℕ) : Vocabulary where
  Symbol := RemSymbol C
  arity
    | .rem => 2
    | .eq _ => 1

/-- The structure `(ℕ, rem, (eq_c)_{c ∈ C})`: `rem(x, y)` is defined only for `y ≠ 0`, and
`eq_c(x)` is the truth value of `x = c`. -/
def remStructure (C : Set ℕ) : PartialStructure (remVocabulary C) ℕ where
  graph
    | .rem => fun (x : Fin 2 → ℕ) w => x 1 ≠ 0 ∧ w = Sum.inl (x 0 % x 1)
    | .eq c => fun (x : Fin 1 → ℕ) w => w = Sum.inr (decide (x 0 = (c : ℕ)))
  graph_unique := by
    rintro (_ | c) x v w hv hw
    · exact hv.2.trans hw.2.symm
    · exact Eq.trans hv (Eq.symm hw)

/-- `N₀ = (ℕ, rem, eq₀)` (p. 7). -/
def N0 : PartialStructure (remVocabulary {0}) ℕ := remStructure {0}

/-- `N_ε = (ℕ, rem, eq₀, eq₁)` (p. 7). -/
def Neps : PartialStructure (remVocabulary {0, 1}) ℕ := remStructure {0, 1}

/-- The greatest common divisor as a binary function on `ℕ`. -/
def gcdFn (x : Fin 2 → ℕ) : ℕ ⊕ Bool := Sum.inl (Nat.gcd (x 0) (x 1))

/-- Coprimeness (p. 7): `x ⊥⊥ y ↔ x, y ≥ 1 ∧ gcd(x, y) = 1`, as a truth-valued function. -/
def coprimeRel (x : Fin 2 → ℕ) : ℕ ⊕ Bool :=
  Sum.inr (decide (1 ≤ x 0 ∧ 1 ≤ x 1 ∧ Nat.gcd (x 0) (x 1) = 1))

/-- The intrinsic remainder-call complexity `calls_rem(𝓐, f, a, b)` (p. 7) for
`𝓐 = (ℕ, rem, (eq_c)_{c ∈ C})`; tests are not counted. -/
noncomputable def callsRem {C : Set ℕ} (𝓐 : PartialStructure (remVocabulary C) ℕ)
    (f : (Fin 2 → ℕ) → ℕ ⊕ Bool) (a b : ℕ) : ℕ∞ :=
  intrinsicCalls 𝓐 (RemSymbol.rem : RemSymbol C) f ![a, b]

end EuclidUniform
