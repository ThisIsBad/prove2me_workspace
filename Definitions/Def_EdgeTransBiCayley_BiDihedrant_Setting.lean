import Mathlib
open Pointwise

namespace EdgeTransBiCayley.BiDihedrant

/-- The data of `BiCay(H,R,L,S)` in §1, p. 1. -/
structure BiCayData (H : Type*) [Group H] [DecidableEq H] where
  R : Finset H
  L : Finset H
  S : Finset H
  inv_R : R⁻¹ = R
  inv_L : L⁻¹ = L
  one_notMem_R : (1 : H) ∉ R
  one_notMem_L : (1 : H) ∉ L
  card_R_eq_card_L : R.card = L.card

private theorem inv_mem_iff {H : Type*} [Group H] [DecidableEq H]
    (A : Finset H) (hA : A⁻¹ = A) (x : H) : x⁻¹ ∈ A ↔ x ∈ A := by
  calc
    x⁻¹ ∈ A ↔ x⁻¹ ∈ A⁻¹ := by rw [hA]
    _ ↔ x ∈ A := by simp

/-- The two copies of `H` have internal edges from `R,L` and cross edges from `S`. -/
def BiCayData.graph {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    SimpleGraph (H ⊕ H) where
  Adj
    | .inl h, .inl h' => h' * h⁻¹ ∈ D.R
    | .inr h, .inr h' => h' * h⁻¹ ∈ D.L
    | .inl h, .inr h' => h' * h⁻¹ ∈ D.S
    | .inr h, .inl h' => h * h'⁻¹ ∈ D.S
  symm := by
    constructor
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change a * b⁻¹ ∈ D.R
        change b * a⁻¹ ∈ D.R at hab
        rw [← inv_mem_iff D.R D.inv_R (b * a⁻¹)] at hab
        simpa only [mul_inv_rev, inv_inv] using hab
      | inr b => exact hab
    | inr a =>
      cases b with
      | inl b => exact hab
      | inr b =>
        change a * b⁻¹ ∈ D.L
        change b * a⁻¹ ∈ D.L at hab
        rw [← inv_mem_iff D.L D.inv_L (b * a⁻¹)] at hab
        simpa only [mul_inv_rev, inv_inv] using hab
  loopless := by
    constructor
    intro a haa
    cases a with
    | inl a =>
      change a * a⁻¹ ∈ D.R at haa
      exact D.one_notMem_R (by simpa using haa)
    | inr a =>
      change a * a⁻¹ ∈ D.L at haa
      exact D.one_notMem_L (by simpa using haa)

instance {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    DecidableRel D.graph.Adj := by
  intro a b
  cases a <;> cases b <;> dsimp [BiCayData.graph] <;> infer_instance

/-- Right multiplication by `g`, the paper's `R(g)`. -/
def rightMulPerm {H : Type*} [Group H] (g : H) : Equiv.Perm (H ⊕ H) where
  toFun := fun v => match v with
    | .inl h => .inl (h * g)
    | .inr h => .inr (h * g)
  invFun := fun v => match v with
    | .inl h => .inl (h * g⁻¹)
    | .inr h => .inr (h * g⁻¹)
  left_inv := by intro v; cases v <;> simp
  right_inv := by intro v; cases v <;> simp

/-- `R(g)` as an automorphism of the bi-Cayley graph. -/
def rightMul {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) (g : H) :
    D.graph ≃g D.graph where
  toEquiv := rightMulPerm g
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;>
      simp only [BiCayData.graph, rightMulPerm, Equiv.coe_fn_mk] <;>
      group

/-- The right regular subgroup `R(H)`. -/
def RH {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    Subgroup (D.graph ≃g D.graph) := Subgroup.closure (Set.range (rightMul D))

/-- The normaliser `N_{Aut(Γ)}(R(H))`. -/
def normRH {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H) :
    Subgroup (D.graph ≃g D.graph) := Subgroup.normalizer (RH D : Set (D.graph ≃g D.graph))

/-- The permutation `σ_{α,g}` from (2.1). -/
def sigmaPerm {H : Type*} [Group H] (α : MulAut H) (g : H) : Equiv.Perm (H ⊕ H) where
  toFun := fun v => match v with
    | .inl h => .inl (α h)
    | .inr h => .inr (g * α h)
  invFun := fun v => match v with
    | .inl h => .inl (α.symm h)
    | .inr h => .inr (α.symm (g⁻¹ * h))
  left_inv := by intro v; cases v <;> simp
  right_inv := by intro v; cases v <;> simp

/-- The permutation `δ_{α,x,y}` from (2.1). -/
def deltaPerm {H : Type*} [Group H] (α : MulAut H) (x y : H) : Equiv.Perm (H ⊕ H) where
  toFun := fun v => match v with
    | .inl h => .inr (x * α h)
    | .inr h => .inl (y * α h)
  invFun := fun v => match v with
    | .inl h => .inr (α.symm (y⁻¹ * h))
    | .inr h => .inl (α.symm (x⁻¹ * h))
  left_inv := by intro v; cases v <;> simp
  right_inv := by intro v; cases v <;> simp

/-- The condition defining membership in `F` in (2.2). -/
def IsF {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H)
    (α : MulAut H) (g : H) : Prop :=
  D.R.image α = D.R ∧
  D.L.image α = (g⁻¹ • D.L) * ({g} : Finset H) ∧
  D.S.image α = g⁻¹ • D.S

/-- The condition defining membership in `I` in (2.2). -/
def IsI {H : Type*} [Group H] [DecidableEq H] (D : BiCayData H)
    (α : MulAut H) (x y : H) : Prop :=
  D.R.image α = (x⁻¹ • D.L) * ({x} : Finset H) ∧
  D.L.image α = (y⁻¹ • D.R) * ({y} : Finset H) ∧
  D.S.image α = (y⁻¹ • D.S⁻¹) * ({x} : Finset H)

/-- A subgroup acts transitively on the vertices. -/
def IsVertexTransitiveOn {V : Type*} (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) : Prop :=
  ∀ u v : V, ∃ φ ∈ K, φ u = v

/-- A subgroup acts transitively on the undirected edges. -/
def IsEdgeTransitiveOn {V : Type*} (G : SimpleGraph V)
    (K : Subgroup (G ≃g G)) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, ∃ φ ∈ K, Sym2.map φ e = e'

/-- Vertex-transitivity of `G` (§2.1, p. 4): the full group `Aut(G)` is transitive on vertices. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  IsVertexTransitiveOn G ⊤

/-- Edge-transitivity of `G` (§2.1, p. 4): `Aut(G)` is transitive on the undirected edges. -/
def IsEdgeTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  IsEdgeTransitiveOn G ⊤

/-- `G` is semisymmetric (§2.1, p. 4): it has constant valency and is edge- but not
vertex-transitive. -/
def IsSemisymmetric {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∃ d : ℕ, ∀ v : V, G.degree v = d) ∧ IsEdgeTransitive G ∧ ¬ IsVertexTransitive G

end EdgeTransBiCayley.BiDihedrant
