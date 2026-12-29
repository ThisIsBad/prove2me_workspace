import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.Def_Moise_EuclideanComplex
import Definitions.Def_Moise_Ch0_Ch1_Extra

namespace Moise

/-- A function `φ : X → ℝ` is **strongly positive** (`φ ≫ 0`, Moise, Ch. 6 & 35–36) if every
point of `X` has an open neighborhood on which `φ` is bounded below by a positive constant. -/
def IsStronglyPositive {X : Type*} [TopologicalSpace X] (φ : X → ℝ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ U, c ≤ φ y

/-- A subset `L ⊆ |K|` is a **polyhedron in `K`** (Moise, Ch. 36) if it is the polyhedron of
a subcomplex of some subdivision `K'` of `K`. -/
def IsPolyhedronIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ (K' L_K : EuclideanComplex m),
    K'.IsSubdivision K ∧ L_K.simplices ⊆ K'.simplices ∧ L_K.polyhedron = Subtype.val '' L

/-- A subset `L ⊆ |K|` is **tame** in `|K|` (Moise, Ch. 36, p. 258) if there exists a
self-homeomorphism `h : |K| ≃ₜ |K|` such that `h '' L` is a polyhedron in `K`. -/
def IsTameInManifold {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ h : K.polyhedron ≃ₜ K.polyhedron, IsPolyhedronIn K (h '' L)

/-- A subset `L ⊆ |K|` is **semi-locally tame** in `|K|` (Moise, Ch. 36, p. 258) if there
exist an open set `U ⊆ |K|` containing `L` and an open embedding `g : U → |K|` such that
`g(L)` is a polyhedron in `K`. -/
def IsSemiLocallyTameIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∃ (U : Set K.polyhedron), IsOpen U ∧ L ⊆ U ∧
    ∃ (g : U → K.polyhedron),
      Topology.IsOpenEmbedding g ∧
      IsPolyhedronIn K (g '' {u : U | u.1 ∈ L})

/-- A subset `L ⊆ |K|` is **locally tame** in `|K|` (Moise, Ch. 36, p. 258) if every point
of `L` has a closed neighborhood in `L` that is semi-locally tame in `|K|`. -/
def IsLocallyTameIn {m : ℕ} (K : EuclideanComplex m) (L : Set K.polyhedron) : Prop :=
  ∀ p : L, ∃ N : Set L, IsClosed N ∧ N ∈ nhds p ∧
    IsSemiLocallyTameIn K (Subtype.val '' N)

end Moise
