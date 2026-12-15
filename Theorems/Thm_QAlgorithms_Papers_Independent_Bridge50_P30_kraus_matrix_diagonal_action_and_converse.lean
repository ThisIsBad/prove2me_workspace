import Definitions.Def_QAlgorithms_Papers_Independent_Bridge50_P30

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace QAlgorithms.Papers.Independent.Bridge50.P30

open QAlgorithms.Papers.Independent.Information100.P50
  (M Lin choiMatrix hilbertSchmidtAdjoint)

open QAlgorithms.Papers.Independent.Claimed50.P08 (classicalEntropy)

/-- PDF p.5, Lemma 3.1, both directions. The proof's basis diagonalizes rho;
the forward output need not be diagonal. In the converse the proof constructs
the two diagonal states from p and q. The printed T^T = [t_ij] means
Phi_T(|i><i|) = sum_j T_ji |j><j|, consistently with q = T p. -/
theorem kraus_matrix_diagonal_action_and_converse
    {N : ℕ} (hN : 0 < N) :
    (∀ (Phi : Lin N N) (rho : M N),
      IsBistochastic Phi → IsDensityMatrix rho →
      rho = Matrix.diagonal (fun j => rho j j) →
      let p : Fin N → ℝ := fun j => (rho j j).re
      let q : Fin N → ℝ := fun j => (Phi rho j j).re
      p ∈ stdSimplex ℝ (Fin N) ∧ q ∈ stdSimplex ℝ (Fin N) ∧
        q = (krausMatrix Phi).mulVec p) ∧
    (∀ (p q : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ),
      p ∈ stdSimplex ℝ (Fin N) → q ∈ stdSimplex ℝ (Fin N) →
      T ∈ doublyStochastic ℝ (Fin N) → q = T.mulVec p →
      ∃ Phi : Lin N N, IsBistochastic Phi ∧ T = krausMatrix Phi ∧
        Matrix.diagonal (fun j => (q j : ℂ)) =
          Phi (Matrix.diagonal (fun j => (p j : ℂ)))) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P30

end

