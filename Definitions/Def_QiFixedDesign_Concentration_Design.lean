import Mathlib

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace QiFixedDesign.Concentration

def designMatrix {p : ℕ} (x : ℕ → Fin p → ℝ) (N : ℕ) : Matrix (Fin N) (Fin p) ℝ :=
  fun i j => x i.val j

noncomputable def gram {p : ℕ} (x : ℕ → Fin p → ℝ) (N : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (designMatrix x N).transpose * designMatrix x N

def admissible {p : ℕ} (x : ℕ → Fin p → ℝ) (N : ℕ) : Prop :=
  0 < N ∧ (gram x N).det ≠ 0

def GramLimit {p : ℕ} (x : ℕ → Fin p → ℝ) : Prop :=
  ∃ M : Matrix (Fin p) (Fin p) ℝ, M.det ≠ 0 ∧
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • gram x N) atTop (𝓝 M)

end QiFixedDesign.Concentration
