import Mathlib
import Definitions.Def_ImplicitParityWL_Address

namespace ImplicitParityWL

variable {k ℓ : ℕ}

/-- The check matrix `B ∈ 𝔽₂^{(k-1+ℓ)×𝔠}` of the code `C` (Curticapean, Liu, Neuen, Seppelt, *Lower
Bounds for the Weisfeiler–Leman Algorithm via Implicit Parity Systems*, manuscript of November 3,
2026, Fact 4.5, p.18): `k - 1` block-parity rows comparing blocks `1, …, k - 1` with block `k`,
followed by `ℓ` checksum rows, in the order fixed in §7.1, p.36.

**Formalization Note** The parity row `p : Fin (k - 1)` has a `1` exactly in the blocks `p` and the
last block (the index `k - 1`). Only the row space matters (Definition 4.7, p.20). -/
def checkMatrix (k ℓ : ℕ) : Matrix (Fin (k - 1) ⊕ Fin ℓ) (Coord k ℓ) (ZMod 2) := fun r c =>
  match r with
  | Sum.inl p => if c.1.val = p.val ∨ c.1.val + 1 = k then 1 else 0
  | Sum.inr j => c.2 j

/-- The restricted check matrix `B_e` of a coordinate domain `𝔠_e` (Definition 4.7, p.20): the
restriction of `B` to the columns in `𝔠_e`.

**Formalization Note** The page also deletes the zero rows, which changes neither the row space nor
the rank. -/
def restrictedCheck (dom : Finset (Coord k ℓ)) :
    Matrix (Fin (k - 1) ⊕ Fin ℓ) {c // c ∈ dom} (ZMod 2) :=
  (checkMatrix k ℓ).submatrix id Subtype.val

open scoped Classical in
/-- The masks of a coordinate domain `𝔠_e`: `rowspan(B_e)` (§4.4, p.21), extended by zero outside
`𝔠_e` so that masks of all schemas are vectors on `𝔠`. -/
noncomputable def maskSpace (dom : Finset (Coord k ℓ)) : Submodule (ZMod 2) (Word k ℓ) :=
  Submodule.span (ZMod 2) (Set.range fun (r : Fin (k - 1) ⊕ Fin ℓ) (c : Coord k ℓ) =>
    if c ∈ dom then checkMatrix k ℓ r c else 0)

end ImplicitParityWL
