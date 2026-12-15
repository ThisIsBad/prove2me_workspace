import Mathlib
import Definitions.Def_FixedPolyominoSquare_SquareCounting_BinaryModel

namespace FixedPolyominoSquare.SquareCounting

abbrev Cell := ℤ × ℤ
abbrev Region := Finset Cell

def gridAdjacent (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2 - b.2).natAbs = 1) ∨
    (a.2 = b.2 ∧ (a.1 - b.1).natAbs = 1)

/-- Connectivity of the induced unit-edge graph, including the nonempty condition. -/
def FourConnected (s : Region) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s,
    Relation.ReflTransGen (fun u v => u ∈ s ∧ v ∈ s ∧ gridAdjacent u v) a b

def IsPolyomino (s : Region) : Prop := FourConnected s

def rect (w h : ℕ) : Region :=
  ((Finset.range w).product (Finset.range h)).image
    (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

def square (n : ℕ) : Region := rect n n

def translate (s : Region) (v : Cell) : Region :=
  s.image (fun a => a + v)

/-- Indices remain distinct even when two prototile supports coincide. -/
structure TileFamily where
  size : ℕ
  shape : Fin size → Region

abbrev Placement (T : TileFamily) := Fin T.size × Cell

def support (T : TileFamily) (p : Placement T) : Region :=
  translate (T.shape p.1) p.2

/-- Every contained placement of a nonempty prototile occurs in this finite set:
choose a prototile cell `a` and its translated region cell `b`, so the anchor is `b-a`.
Containment and exact coverage are checked separately, without counting this witness. -/
def placementCandidates (T : TileFamily) (Ω : Region) : Finset (Placement T) :=
  Finset.univ.biUnion fun t =>
    Ω.biUnion fun b => (T.shape t).image fun a => (t, b - a)

def IsTiling (T : TileFamily) (Ω : Region) (pi : Finset (Placement T)) : Prop :=
  (∀ p ∈ pi, support T p ⊆ Ω) ∧
  (∀ p ∈ pi, ∀ q ∈ pi, p ≠ q → Disjoint (support T p) (support T q)) ∧
  pi.biUnion (support T) = Ω

noncomputable def tilings (T : TileFamily) (Ω : Region) : Finset (Finset (Placement T)) := by
  classical
  exact (placementCandidates T Ω).powerset.filter (IsTiling T Ω)

noncomputable def g (T : TileFamily) (n : ℕ) : ℕ := (tilings T (square n)).card

noncomputable def G (T : TileFamily) (z : Bits) : ℕ :=
  match decode z with
  | some n => g T n
  | none => 0

end FixedPolyominoSquare.SquareCounting
