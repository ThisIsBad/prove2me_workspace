import Mathlib
import Definitions.Def_PrefixVR_Variation
import Definitions.Def_PrefixVR_prefixGrad
import Definitions.Def_PrefixVR_step
import Definitions.Def_PrefixVR_Sample
import Definitions.Def_PrefixVR_run

namespace PrefixVR

/-- **Error of the completed prefix, (32)–(33).** Jiang, Wang, Yang, Li, Zhang (manuscript,
sha256 ed33106a…), App. B, "Error of a prefix update", Eqs. (32)–(33), p.14: with
`a_{s,r} := h_{s,r} − P_r(x_{sn+r+1})` (27) and `S_u = 𝔼‖x_{u+1} − x_u‖²`,
`𝔼‖a_{s,m}‖² ≤ δ² ∑_{u=sn+1}^{sn+m} S_u` for `1 ≤ m ≤ n` (32), and, since `P_n = ∇f`,
`𝔼‖h_{s,n} − ∇f(x_{(s+1)n+1})‖² ≤ δ² ∑_{u=sn+1}^{(s+1)n} S_u` (33).

Stated for Algorithm 1 with horizon `T`, every stepsize `η` and initial point `x₁`, for every
cycle position with `sn + m ≤ T` (all times inside the horizon).

**Formalization Note.** `g i` stands for `∇fᵢ` and (2) is `Variation g δ`, with `∇f` the average
`gradAvg g` of the `g i`; no smoothness is assumed (the proof uses only (2)). `h_{s,m}` is the
accumulator after update `sn + m` (`hAfter`), `P_m` is `prefixGrad g m`, the expectation is over
`Sample n T` (`expect`), and `S_u` is `moveEnergy`. Components are `Fin n` with `NeZero n`. -/
theorem eq_32_33 {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hvar : Variation g δ) (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    (∀ s m : ℕ, 1 ≤ m → m ≤ n → s * n + m ≤ T →
      expect (fun ω : Sample n T =>
          ‖hAfter g η x₁ ω (s * n + m) - prefixGrad g m (xIter g η x₁ ω (s * n + m + 1))‖ ^ 2)
        ≤ δ ^ 2 * ∑ u ∈ Finset.Icc (s * n + 1) (s * n + m), moveEnergy g η x₁ T u) ∧
    (∀ s : ℕ, (s + 1) * n ≤ T →
      expect (fun ω : Sample n T =>
          ‖hAfter g η x₁ ω ((s + 1) * n) - gradAvg g (xIter g η x₁ ω ((s + 1) * n + 1))‖ ^ 2)
        ≤ δ ^ 2 * ∑ u ∈ Finset.Icc (s * n + 1) ((s + 1) * n), moveEnergy g η x₁ T u) := by sorry

end PrefixVR

