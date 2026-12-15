import Mathlib
import Definitions.Def_OneOfManyCC_Protocol

namespace GrossmanInevitable.Intersection

open OneOfManyCC

/-- The **transcript** `π(a, b)` of a deterministic protocol (§2.1, printed p. 13 / PDF 15): "the
sequence of bits sent between the players". Each inner node on the path from the root to the leaf
reached on `(a, b)` contributes the bit its owner sends there (`false` = go to `p₀`, `true` = go
to `p₁`); a leaf contributes nothing. The output `val(π(a, b))` is `Protocol.eval π a b`, the
label of the leaf, which the transcript determines. -/
def transcript {A B O : Type} : Protocol A B O → A → B → List Bool
  | .leaf _, _, _ => []
  | .alice f p₀ p₁, a, b => f a :: (if f a = true then transcript p₁ a b else transcript p₀ a b)
  | .bob g p₀ p₁, a, b => g b :: (if g b = true then transcript p₁ a b else transcript p₀ a b)

/-- The **cost** `|π(a, b)|` of a deterministic protocol on the input `(a, b)`: the length of its
transcript, i.e. the number of bits sent (§2.1, printed p. 13 / PDF 15). -/
def cost {A B O : Type} (π : Protocol A B O) (a : A) (b : B) : ℕ :=
  (transcript π a b).length

/-- A set `S ⊆ A × B` is a **(combinatorial) rectangle** if `S = X × Y` for some `X ⊆ A`,
`Y ⊆ B` (§2.2, printed p. 14 / PDF 16). -/
def IsRectangle {A B : Type} (S : Set (A × B)) : Prop :=
  ∃ X : Set A, ∃ Y : Set B, S = X ×ˢ Y

/-- The set `R_τ = {(a, b) ∈ A × B : π(a, b) = π(a₀, b₀)}` of the input pairs that induce the
transcript `τ = π(a₀, b₀)` (§2.2, printed p. 14 / PDF 16). -/
def transcriptRect {A B O : Type} (π : Protocol A B O) (a₀ : A) (b₀ : B) : Set (A × B) :=
  {p | transcript π p.1 p.2 = transcript π a₀ b₀}

end GrossmanInevitable.Intersection
