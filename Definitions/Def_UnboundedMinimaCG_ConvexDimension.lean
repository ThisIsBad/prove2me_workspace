import Mathlib

set_option autoImplicit false

namespace UnboundedMinimaCG

/-!
# Initial segments, representation by linear orders, convex dimension

Miah, *Maximal Sublattices of Convex Geometries with Unbounded Complement Minima*,
hexagon:2610.00541v1, Section 1, p. 2, and Section 3.1, p. 2.
-/

variable {E : Type*}

/-- `I` is an *initial segment* of the linear order `o`: with an element it contains everything below it.
The empty set and all of `E` are initial segments (Section 2, p. 2). -/
def IsInitialSegment (o : LinearOrder E) (I : Set E) : Prop :=
  ∀ x ∈ I, ∀ y : E, o.le y x → y ∈ I

/-- The smallest initial segment of the order `o` containing `S`, written `P_i(S)` for the `i`-th order in
Section 3.1, p. 2.

**Formalization Note.** Defined as the intersection of all initial segments containing `S`;
`isLeast_leastSegment` proves that it is one of them, hence the smallest. -/
def leastSegment (o : LinearOrder E) (S : Set E) : Set E :=
  ⋂₀ {I : Set E | IsInitialSegment o I ∧ S ⊆ I}

theorem isLeast_leastSegment (o : LinearOrder E) (S : Set E) :
    IsLeast {I : Set E | IsInitialSegment o I ∧ S ⊆ I} (leastSegment o S) :=
  ⟨⟨fun x hx y hyx I hI => hI.1 x (hx I hI) y hyx, fun _ hx _ hI => hI.2 hx⟩,
    fun _ hI => Set.sInter_subset_of_mem hI⟩

/-- The family of all intersections of initial segments of the linear orders `o 0, …, o (k-1)`.

**Formalization Note.** One segment is taken from each order. Since `E` is an initial segment of every order
and the initial segments of one order are closed under intersection, these are all the intersections of
initial segments of the `k` orders. For `k = 0` the only member is the empty intersection `E`. -/
def segmentIntersections {k : ℕ} (o : Fin k → LinearOrder E) : Set (Set E) :=
  {X | ∃ I : Fin k → Set E, (∀ i, IsInitialSegment (o i) (I i)) ∧ X = ⋂ i, I i}

/-- The linear orders `o 0, …, o (k-1)` *represent* the closure operator `cl`: its closed sets are exactly the
intersections of initial segments of these orders. -/
def Represents {k : ℕ} (o : Fin k → LinearOrder E) (cl : ClosureOperator (Set E)) : Prop :=
  ∀ X : Set E, cl.IsClosed X ↔ X ∈ segmentIntersections o

/-- The lattice of closed sets of `cl` has *convex dimension* `k`: `k` is the least number of linear orders of
`E` whose initial segments generate the closed sets by intersections.

hexagon:2610.00541v1, Section 1, p. 2.

**Formalization Note.** A relation rather than a number, so that no default value enters when no family of
orders represents `cl`. -/
def HasConvexDimension (cl : ClosureOperator (Set E)) (k : ℕ) : Prop :=
  IsLeast {n : ℕ | ∃ o : Fin n → LinearOrder E, Represents o cl} k

end UnboundedMinimaCG
