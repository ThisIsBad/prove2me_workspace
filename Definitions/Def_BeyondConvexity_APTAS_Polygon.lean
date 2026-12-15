import Mathlib

noncomputable section

namespace BeyondConvexity.APTAS

abbrev QPoint := ℚ × ℚ
abbrev Point := ℝ × ℝ

def QPoint.real (p : QPoint) : Point := (p.1, p.2)

/-- A boundary cycle, stored without a repeated closing vertex. -/
abbrev Cycle := List QPoint

def Cycle.vertex (c : Cycle) (i : ℕ) : Point :=
  (c.getD (i % c.length) (0, 0)).real

def Cycle.edge (c : Cycle) (i : ℕ) : Set Point :=
  segment ℝ (c.vertex i) (c.vertex (i + 1))

def Cycle.boundary (c : Cycle) : Set Point :=
  ⋃ i ∈ Finset.range c.length, c.edge i

/-- Simple closed polygonal boundary: distinct vertices and no extra edge intersections. -/
def Cycle.Simple (c : Cycle) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧
    ∀ i < c.length, ∀ j < c.length, i ≠ j →
      c.edge i ∩ c.edge j ⊆
        ({c.vertex i, c.vertex (i + 1)} ∩ {c.vertex j, c.vertex (j + 1)})

/-- Fill the bounded complementary component of a simple cycle, retaining its boundary.
This uses the actual polygonal curve, not its convex hull. -/
def Cycle.filled (c : Cycle) : Set Point :=
  c.boundary ∪ {x | x ∉ c.boundary ∧
    Bornology.IsBounded (connectedComponentIn c.boundaryᶜ x)}

/-- Raw finite rational polygonal boundary representation; holes have no fixed bound. -/
structure Polygon where
  outer : Cycle
  holes : List Cycle
  deriving Inhabited

def Polygon.region (P : Polygon) : Set Point :=
  P.outer.filled \ ⋃ c ∈ P.holes, interior c.filled

/-- Section 2's compact, connected, non-degenerate polygonal region with simple,
pairwise disjoint holes strictly inside its outer boundary. -/
def Polygon.Valid (P : Polygon) : Prop :=
  P.outer.Simple ∧ (∀ c ∈ P.holes, c.Simple) ∧
    P.holes.Pairwise (fun c d => Disjoint c.filled d.filled) ∧
    (∀ c ∈ P.holes, c.filled ⊆ interior P.outer.filled) ∧
    IsCompact P.region ∧ IsConnected P.region ∧
    (interior P.region).Nonempty ∧ closure (interior P.region) = P.region

def square (a : ℝ) : Set Point := Set.Icc 0 a ×ˢ Set.Icc 0 a

def translate (v : Point) (S : Set Point) : Set Point :=
  (fun x => x + v) '' S

def Polygon.Normalized (P : Polygon) : Prop :=
  P.region ⊆ {p | 0 ≤ p.1 ∧ 0 ≤ p.2} ∧
    (∃ p ∈ P.region, p.1 = 0) ∧ (∃ p ∈ P.region, p.2 = 0)

def Polygon.InputValid (P : Polygon) : Prop :=
  P.Valid ∧ P.Normalized ∧ P.region ⊆ square 1

def area (S : Set Point) : ℝ := (MeasureTheory.volume S).toReal

/-- Euclidean distance, explicitly distinct from the sup metric on the product type. -/
def euclideanDistance (p q : Point) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

def Polygon.diameter (P : Polygon) : ℝ :=
  sSup {d | ∃ p ∈ P.region, ∃ q ∈ P.region, d = euclideanDistance p q}

def Polygon.span (P : Polygon) : ℝ :=
  max (sSup (Prod.fst '' P.region) - sInf (Prod.fst '' P.region))
    (sSup (Prod.snd '' P.region) - sInf (Prod.snd '' P.region))

def Polygon.ContainsTranslate (P Q : Polygon) : Prop :=
  ∃ v : Point, translate v P.region ⊆ Q.region

end BeyondConvexity.APTAS
