import Mathlib
import Definitions.Def_ChvatalArtGallery_FanPartition_Triangulation
import Definitions.Def_AssocRealizations_TypesMeet_Setting

namespace AssocRealizations.SantosFan

open ChvatalArtGallery.FanPartition

/-!
Ceballos, Santos and Ziegler, *Many non-equivalent realizations of the associahedron*,
arXiv:1109.5544v2: normal fans (§2, p. 5), Santos' vectors (§5, p. 19), complete simplicial fans
(Theorem 5.1, p. 19), condition (2) of Lemma 5.4 (p. 22) and the weights of p. 23.

The convex `N`-gon (`N = n + 3`) has vertex set `Fin N`, read as positions in counterclockwise
boundary order (the convention of `ChvatalArtGallery.FanPartition`); chords are elements of
`Sym2 (Fin N)`. The ambient space of Santos' construction for a seed triangulation `T₀` is
`{d // d ∈ T₀} → ℝ`: coordinate `d` is the coefficient of the basis vector `α_d`.
-/

/-- The cone `ℝ≥0 T` of a set `T` of diagonals (of a triangulation, for the maximal cones). -/
def maxCone {N : ℕ} (T₀ T : Finset (Sym2 (Fin N))) : Set ({d // d ∈ T₀} → ℝ) :=
  (PointedCone.hull ℝ (AssocRealizations.TypesMeet.santosVec T₀ '' (↑T : Set (Sym2 (Fin N)))) : Set ({d // d ∈ T₀} → ℝ))

/-- The cones `ℝ≥0 T`, `T` a triangulation of the `N`-gon, form a complete simplicial fan:
the vectors of each triangulation are linearly independent (simplicial), every point of `V` lies
in some cone (complete), and two such cones meet in the cone of their common diagonals (fan). -/
def IsCompleteSimplicialFan {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Sym2 (Fin N) → V) : Prop :=
  (∀ T : Finset (Sym2 (Fin N)), IsTriangulation N T →
      LinearIndependent ℝ (fun e : {e // e ∈ T} => v e.1)) ∧
  (∀ x : V, ∃ T : Finset (Sym2 (Fin N)), IsTriangulation N T ∧
      x ∈ PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N))))) ∧
  (∀ T T' : Finset (Sym2 (Fin N)), IsTriangulation N T → IsTriangulation N T' →
      ((PointedCone.hull ℝ (v '' (↑T : Set (Sym2 (Fin N)))) : Set V) ∩
          (PointedCone.hull ℝ (v '' (↑T' : Set (Sym2 (Fin N)))) : Set V) =
        (PointedCone.hull ℝ (v '' (↑(T ∩ T') : Set (Sym2 (Fin N)))) : Set V)))

/-- The exterior normal cone of `P` at `x`: the linear functionals `c` (paired with points by
`⟪c, y⟫ = ∑ i, c i * y i`) that attain their maximum over `P` at `x`. -/
def normalCone {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (x : ι → ℝ) : Set (ι → ℝ) :=
  {c | ∀ y ∈ P, ∑ i, c i * y i ≤ ∑ i, c i * x i}

/-- `F` is the normal fan of the polytope `P` (p. 5): `P` is the convex hull of finitely many
points, and the cones of `F` are exactly the exterior normal cones of `P` at its points (the
normal cone of a face is that of any of its relative-interior points). -/
def IsNormalFanOf {ι : Type*} [Fintype ι] (F : Set (Set (ι → ℝ))) (P : Set (ι → ℝ)) : Prop :=
  (∃ S : Finset (ι → ℝ), P = convexHull ℝ (↑S : Set (ι → ℝ))) ∧
  F = {C | ∃ x ∈ P, C = normalCone P x}

/-- Condition (2) of Lemma 5.4 for the fan of `v`: `ω` is positive on the diagonals (the
generators), and for every pair of adjacent maximal cones, i.e. triangulations `T₁`, `T₂` with
`T₁ \ T₂ = {v₁}` and `T₂ \ T₁ = {v₂}`, every linear dependence `c` among the vectors of `T₁ ∪ T₂`
that is positive at `v₁` and `v₂` has `∑ c(e) ω(e) > 0`. -/
def WeightCondition {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Sym2 (Fin N) → V) (ω : Sym2 (Fin N) → ℝ) : Prop :=
  (∀ e : Sym2 (Fin N), IsDiagonal e → 0 < ω e) ∧
  ∀ (T₁ T₂ : Finset (Sym2 (Fin N))) (v₁ v₂ : Sym2 (Fin N)),
    IsTriangulation N T₁ → IsTriangulation N T₂ → T₁ \ T₂ = {v₁} → T₂ \ T₁ = {v₂} →
    ∀ c : Sym2 (Fin N) → ℝ, ∑ e ∈ T₁ ∪ T₂, c e • v e = 0 → 0 < c v₁ → 0 < c v₂ →
      0 < ∑ e ∈ T₁ ∪ T₂, c e * ω e

/-- The paper's `g_ij = (j - i)(n + 3 + i - j)` (p. 23), as integers. -/
def gW (n : ℕ) (i j : ℤ) : ℤ := (j - i) * ((n : ℤ) + 3 + i - j)

/-- `g` on a chord `s(a, b)` of the `N`-gon: `cdist a b * cdist b a`, which for positions
`a < b` equals `(b - a)(N + a - b)`, the paper's `g_ij` with `i = a + 1`, `j = b + 1`. -/
def gDiag {N : ℕ} (e : Sym2 (Fin N)) : ℝ :=
  Sym2.lift ⟨fun a b => ((cdist a b : ℕ) : ℝ) * ((cdist b a : ℕ) : ℝ),
    fun _ _ => mul_comm _ _⟩ e

/-- The weights of p. 23: `ω_ij = 2` on the seed diagonals and `ω_ij = 1 + ε g_ij` otherwise. -/
def santosWeight {N : ℕ} (T₀ : Finset (Sym2 (Fin N))) (ε : ℝ) (e : Sym2 (Fin N)) : ℝ :=
  if e ∈ T₀ then 2 else 1 + ε * gDiag e

end AssocRealizations.SantosFan
