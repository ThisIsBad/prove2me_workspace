import Mathlib

namespace OneOfManyCC

/-- **Deterministic two-party protocol tree.**
Chukhin, Kulikov, Mihajlin, Smal, *Solving One of Many Instances Is Almost as Hard as Solving One*, STOC 2027 submission (manuscript sha256 5d4d41dd…), §3.1, p.7:
"A deterministic protocol for R is a binary tree in which every inner node belongs to Alice or to
Bob and every leaf is labeled by an output o ∈ O. Each node of Alice is labeled by a function
A → {0, 1}, and each node of Bob by a function B → {0, 1}, which tells which child to go to."

**Formalization Note.** `{0, 1}` is `Bool`; value `false` selects the child `p₀`, value `true` the
child `p₁`. Leaves carry a fixed label, so the output depends on the leaf only. The sets are in
`Type`. -/
inductive Protocol (A B O : Type) : Type
  | leaf (o : O) : Protocol A B O
  | alice (f : A → Bool) (p₀ p₁ : Protocol A B O) : Protocol A B O
  | bob (g : B → Bool) (p₀ p₁ : Protocol A B O) : Protocol A B O

namespace Protocol

variable {A B O : Type}

/-- The depth of a protocol: "the maximum length of a path from the root to a leaf, that is, the
number of bits sent in the worst case" (§3.1, p.7). A leaf has depth `0`. -/
def depth : Protocol A B O → ℕ
  | leaf _ => 0
  | alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- The output of the protocol on inputs `x`, `y`: "the players start at the root and repeatedly go
to the child chosen by the owner of the current node on its own input, until they reach a leaf,
whose label is the output" (§3.1, p.7). -/
def eval : Protocol A B O → A → B → O
  | leaf o, _, _ => o
  | alice f p₀ p₁, x, y => if f x = true then p₁.eval x y else p₀.eval x y
  | bob g p₀ p₁, x, y => if g y = true then p₁.eval x y else p₀.eval x y

/-- `P.SolvesOn R A' B'`: the protocol solves `R` on `A' × B'` (§5, p.10): "whenever Alice receives
x ∈ A′ and Bob receives y ∈ B′, the output o at the leaf they reach satisfies (x, y, o) ∈ R".
With `A' = B' = univ` this is "the protocol solves R" of §3.1, p.7. -/
def SolvesOn (P : Protocol A B O) (R : A → B → O → Prop) (A' : Set A) (B' : Set B) : Prop :=
  ∀ x ∈ A', ∀ y ∈ B', R x y (P.eval x y)

end Protocol

end OneOfManyCC
