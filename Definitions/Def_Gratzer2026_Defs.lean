import Mathlib

/-!
# Definitions for Grätzer (2026), *Which finite lattice extensions preserve congruence density?*

Source: George Grätzer, arXiv:2612.07935v1 (2026).

For a lattice `α`, `numCon α` is the number of lattice congruences of `α` (Mathlib's `LatticeCon`:
equivalence relations compatible with `⊓` and `⊔`), and the congruence density is
`cd α = numCon α / 2 ^ (|α| - 1)`, the ratio to the `2 ^ (n - 1)` congruences of an `n`-element
chain. A sublattice `S : Sublattice L` is a lattice in its own right (`↥S`), so `cd S` is its
density. `CompatQuasiorder α` is the type of compatible quasiorders (reflexive, transitive
relations `ρ` with `x ρ y → u ρ v → (x ⊓ u) ρ (y ⊓ v)` and `(x ⊔ u) ρ (y ⊔ v)`), and the quasiorder
density is `qd α = numQuo α / 4 ^ (|α| - 1)`. An element is join-reducible if it is the join of two
strictly smaller elements, and meet-reducible dually.
-/

namespace Gratzer2026

variable (α : Type*) [Lattice α]

/-- The number of lattice congruences of `α` (`0` if there are infinitely many). -/
noncomputable def numCon : ℕ := Nat.card (LatticeCon α)

/-- Congruence density `cd(α) = |Con α| / 2 ^ (|α| - 1)`. -/
noncomputable def cd : ℚ := (numCon α : ℚ) / 2 ^ (Nat.card α - 1)

/-- A compatible quasiorder: a reflexive, transitive relation compatible with `⊓` and `⊔`. -/
structure CompatQuasiorder where
  /-- the relation -/
  rel : α → α → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  inf : ∀ {x y u v}, rel x y → rel u v → rel (x ⊓ u) (y ⊓ v)
  sup : ∀ {x y u v}, rel x y → rel u v → rel (x ⊔ u) (y ⊔ v)

/-- The number of compatible quasiorders of `α` (`0` if there are infinitely many). -/
noncomputable def numQuo : ℕ := Nat.card (CompatQuasiorder α)

/-- Quasiorder density `qd(α) = |Quo α| / 4 ^ (|α| - 1)`. -/
noncomputable def qd : ℚ := (numQuo α : ℚ) / 4 ^ (Nat.card α - 1)

variable {α}

/-- `c` is join-reducible: the join of two strictly smaller elements. -/
def JoinReducible (c : α) : Prop := ∃ u v, u < c ∧ v < c ∧ u ⊔ v = c

/-- `c` is meet-reducible: the meet of two strictly larger elements. -/
def MeetReducible (c : α) : Prop := ∃ u v, c < u ∧ c < v ∧ u ⊓ v = c

end Gratzer2026
