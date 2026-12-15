import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix

namespace Matrix.PosSemidef

theorem mul_mul_conjTranspose_finsupp
    {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n]
    {A : Matrix n n R} (hA : A.PosSemidef) (B : Matrix m n R) :
    (B * A * Bᴴ).PosSemidef := by
  classical
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa only [conjTranspose_conjTranspose] using isHermitian_conjTranspose_mul_mul Bᴴ hA.1
  · let C : Matrix x.support n R := B.submatrix (↑) id
    have hC := hA.mul_mul_conjTranspose_same C
    have hSub : C * A * Cᴴ = (B * A * Bᴴ).submatrix (↑) (↑) := rfl
    rw [hSub] at hC
    simpa [Finsupp.sum, ← Finset.sum_attach x.support] using hC.2 (x.subtypeDomain fun i ↦ i ∈ x.support)

end Matrix.PosSemidef
