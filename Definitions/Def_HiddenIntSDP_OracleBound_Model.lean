import Mathlib

namespace HiddenIntSDP.OracleBound

/-- Equal cluster sizes, stated without truncated natural-number division. -/
def Balanced (n k : ℕ) (sig : Fin n → Fin k) : Prop :=
  ∀ a : Fin k, (Finset.univ.filter (fun i => sig i = a)).card * k = n

/-- The minimum separation of distinct centers. It is used only when `2 ≤ k`. -/
noncomputable def minSep {k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ p : {p : Fin k × Fin k // p.1 ≠ p.2}, ‖mu p.1.1 - mu p.1.2‖

/-- Squared pairwise distances in the observed sample. -/
noncomputable def distMat {n d : ℕ} (h : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ‖h i - h j‖ ^ 2

/-- The trace inner product, equal to `Tr(MᵀQ)`. -/
def frob {m p : ℕ} (M Q : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * Q i j

/-- Entrywise ℓ₁ norm of a matrix. -/
def l1 {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

/-- Feasible region of the SDP (7). -/
def SDPFeasible (n k : ℕ) (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Y.mulVec (fun _ => 1) = (fun _ => (n : ℝ) / k) ∧
  (∀ i, Y i i = 1) ∧ Y.PosSemidef ∧ ∀ i j, 0 ≤ Y i j

/-- An optimum of the SDP (7). -/
def IsSDPOpt (n k : ℕ) (A Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SDPFeasible n k Y ∧ ∀ Y', SDPFeasible n k Y' → frob Y A ≤ frob Y' A

/-- The ground-truth cluster matrix. -/
def Ystar {n k : ℕ} (sig : Fin n → Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if sig i = sig j then 1 else 0

/-- Assignment matrices in the Oracle IP have exactly one 1 in each row. -/
def IsAssignment {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  (∀ j a, F j a = 0 ∨ F j a = 1) ∧ ∀ j, ∑ a, F j a = 1

/-- True assignment matrix. -/
def Fstar {n k : ℕ} (sig : Fin n → Fin k) : Matrix (Fin n) (Fin k) ℝ :=
  fun j a => if sig j = a then 1 else 0

/-- The fixed constant in the paper's augmented-noise Oracle IP. -/
noncomputable def kappa : ℝ := 1 / 8

/-- Oracle observation with the same noise realization as the SDP data. -/
noncomputable def hbar {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  mu (sig j) + (2 * kappa)⁻¹ • g j

/-- The Oracle IP objective (10). -/
noncomputable def eta {n k d : ℕ} (mu : Fin k → EuclideanSpace ℝ (Fin d))
    (sig : Fin n → Fin k) (g : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ j, ∑ a, ‖hbar mu sig g j - mu a‖ ^ 2 * F j a

end HiddenIntSDP.OracleBound
