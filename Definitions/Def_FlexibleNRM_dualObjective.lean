import Mathlib
import Definitions.Def_FlexibleNRM_Network

namespace FlexibleNRM

/-- The objective of the dual form (10) of linear program (8):
`∑_t max_{S ⊆ J} { ∑_j φ_jt(S) max_{p ∈ R_j} { f_j − ∑_i a_ip μ_i } } + ∑_i c_i μ_i`.

Zhu, Topaloglu, manuscript of November 16, 2022, Eq. (10), p.14. -/
noncomputable def dualObjective {n m r : ℕ} (N : Network n m r) (μ : Fin m → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 N.T,
      Finset.univ.sup' Finset.univ_nonempty (fun S : Finset (Fin n) =>
        ∑ j, (N.φ t).prob S j *
          (N.R j).sup' (N.R_nonempty j) (fun p => N.f j - ∑ i, (N.a i p : ℝ) * μ i)) +
    ∑ i, (N.c i : ℝ) * μ i

end FlexibleNRM
