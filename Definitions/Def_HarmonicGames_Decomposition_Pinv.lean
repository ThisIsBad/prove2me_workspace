import Mathlib

namespace HarmonicGames.Decomposition

open scoped InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The restriction of `L` to the orthogonal complement `(ker L)ᗮ` of its kernel is injective. -/
theorem pinv_restrict_injective (L : V →ₗ[ℝ] W) :
    Function.Injective (L ∘ₗ (LinearMap.ker L)ᗮ.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h : (x : V) ∈ LinearMap.ker L ⊓ (LinearMap.ker L)ᗮ := ⟨hx, x.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h
  exact Subtype.ext h

/-- The **Moore–Penrose pseudoinverse** `L†` of a linear map `L : V → W` between
finite-dimensional real inner product spaces, taken with respect to the inner products of
`V` and `W`.  For `y : W`, `L† y` is the unique `x ∈ (ker L)ᗮ` with `L x = P y`, where `P`
is the orthogonal projection of `W` onto `range L`.  Concretely: project `y` orthogonally
onto `range (L|_{(ker L)ᗮ})` (which equals `range L`), invert the linear isomorphism
`L|_{(ker L)ᗮ} : (ker L)ᗮ ≃ range L`, and include `(ker L)ᗮ` into `V`.

This operator satisfies the four Penrose identities `L L† L = L`, `L† L L† = L†`,
`(L L†)* = L L†`, `(L† L)* = L† L` (not proved here). -/
noncomputable def pinv [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (L : V →ₗ[ℝ] W) : W →ₗ[ℝ] V :=
  (LinearMap.ker L)ᗮ.subtype ∘ₗ
    (LinearEquiv.ofInjective _ (pinv_restrict_injective L)).symm.toLinearMap ∘ₗ
    (LinearMap.range (L ∘ₗ (LinearMap.ker L)ᗮ.subtype)).orthogonalProjectionOnto.toLinearMap

end HarmonicGames.Decomposition
