import Mathlib
import Definitions.Def_FixedPolyominoSquare_SquareCounting_PolyominoModel

namespace FixedPolyominoSquare.SquareCounting

noncomputable section
attribute [local instance] Classical.propDecidable

def IsDiscreteRectangle (B : Region) : Prop :=
  ∃ (v : Cell) (w h : ℕ), 1 ≤ w ∧ 1 ≤ h ∧ B = translate (rect w h) v

def IsRectangularPartition (Ω : Region) (D : Finset Region) : Prop :=
  (∀ B ∈ D, IsDiscreteRectangle B) ∧
  (∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) ∧
  D.biUnion id = Ω

/-- Unordered partitions; there is no ordering factor for blocks. -/
def Part (n : ℕ) : Finset (Finset Region) :=
  (square n).powerset.powerset.filter (IsRectangularPartition (square n))

def cellBefore (a b : Cell) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def gridEdges (n : ℕ) : Finset (Cell × Cell) :=
  ((square n).product (square n)).filter fun e =>
    cellBefore e.1 e.2 ∧ gridAdjacent e.1 e.2

def seamPairs (n : ℕ) (D : Finset Region) : Finset (Cell × Cell) :=
  (gridEdges n).filter fun e => ∃ B ∈ D, e.1 ∈ B ∧ e.2 ∉ B

def I (n : ℕ) (D : Finset Region) : ℕ := (seamPairs n D).card

abbrev Segment := Cell × Cell

/-- The common physical unit side, with endpoints in increasing order. -/
def commonSide (e : Cell × Cell) : Segment :=
  if e.1.2 = e.2.2 then
    ((e.2.1, e.1.2), (e.2.1, e.1.2 + 1))
  else ((e.1.1, e.2.2), (e.1.1 + 1, e.2.2))

def seams (n : ℕ) (D : Finset Region) : Finset Segment :=
  (seamPairs n D).image commonSide

def shareEndpoint (e f : Segment) : Prop :=
  e ≠ f ∧ (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)

def seamComponent (n : ℕ) (D : Finset Region) (e : Segment) : Finset Segment :=
  (seams n D).filter fun f => Relation.ReflTransGen
    (fun u v => u ∈ seams n D ∧ v ∈ seams n D ∧ shareEndpoint u v) e f

def width (s : Region) : ℕ :=
  if s.Nonempty then 1 + (s.product s).sup (fun p => (p.1.1 - p.2.1).natAbs) else 0

def height (s : Region) : ℕ :=
  if s.Nonempty then 1 + (s.product s).sup (fun p => (p.1.2 - p.2.2).natAbs) else 0

end
end FixedPolyominoSquare.SquareCounting
