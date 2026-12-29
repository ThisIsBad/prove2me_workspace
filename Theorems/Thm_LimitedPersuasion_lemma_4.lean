import Mathlib
import Definitions.Def_LimitedPersuasion_PointCollection

namespace LimitedPersuasion

/-- **Lemma 4**, Gradwohl–Hahn–Hoefer–Smorodinsky, arXiv:2007.12489v2, §3.1, p.8: in a symmetric
instance (with distinct types), for every `s`-Pareto point collection `P` there is a symmetric,
direct, and persuasive signaling scheme `φ*` with `u_S(φ*) = u_S(P)`. Moreover the recommendation
points of `φ*` are the points of `P` (the scheme constructed in the proof, pp.7–8).

**Formalization Note.** `φ*` recommends action `j ∈ [k]` with signal `j`; `u_S(φ*)` is the
sender's utility when the receiver follows the recommendation (`Instance.followS`). The equality
of recommendation points is required for every `C` with `q_C ≠ 0`. -/
theorem lemma_4 {T : Type*} [Fintype T] [DecidableEq T] {n k : ℕ} [NeZero n]
    (I : Instance T n) (hk : 2 ≤ k) (hkn : k ≤ n) (hsym : I.IsSymmetric)
    (hdist : I.DistinctTypes) (s : ℝ) (P : Finset T → ℝ × ℝ) (hP : I.IsSPareto hkn s P) :
    ∃ φ : (Fin n → T) → Fin k → ℝ,
      I.IsSymmetricScheme hkn φ ∧ I.Persuasive φ (Fin.castLE hkn) ∧
        I.followS φ (Fin.castLE hkn) = I.uSP hkn P ∧
        ∀ C : Finset T, I.qC hkn C ≠ 0 → I.recPt hkn φ C = P C := by sorry

end LimitedPersuasion

