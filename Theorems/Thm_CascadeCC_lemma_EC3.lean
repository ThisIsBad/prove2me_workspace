import Mathlib
import Definitions.Def_CascadeCC_Analysis

namespace CascadeCC

variable {J : ℕ}

/-- Lemma EC.3, p.ec11 (SSRN abstract_id=3362921): there exists Ψ > 0, independent of k, with
E[k − τ^k] ≤ 1 + Ψ log k, in the form E[N − τ] ≤ 1 + Ψ log N, for every threshold φ̂ > 0.

**Formalization Note** N is the scaled horizon, so that the paper's T = 1 reduction is not needed; a bound in
log N is a bound in log k since N = kT. It holds for every `a` and `Y`, and Ψ depends on `M` and φ̂ only. -/
theorem lemma_EC3 (M : Instance J) (a : Fin J → ℝ) (φ : ℝ) (hφ : 0 < φ) :
    ∃ Ψ : ℝ, 0 < Ψ ∧ ∀ (N : ℕ) (Y : Fin J → ℕ), 1 ≤ N →
      ccExpect M N Y a (fun ω => (N : ℝ) - tau M N Y a φ ω) ≤ 1 + Ψ * Real.log N := by sorry

end CascadeCC

