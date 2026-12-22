import Mathlib
import Definitions.Def_QAlgorithms_Defs_Basic
import Definitions.Def_QCopyMono_IsMonoTester
import Definitions.Def_QCopyMono_PathExperiment
import Definitions.Def_QCopyMono_PathObservables
import Definitions.Def_QCopyMono_ObsLaw

namespace QCopyMono

open QAlgorithms Matrix MeasureTheory

/-- Naik, *Quantum Copy Complexity of Testing Monotonicity and Other Properties*, STOC 2027
submission (manuscript sha256 10fb4175…dac528), §3.2.2, pp.14–15, eqs. (16), (19) and the
`H_d ⊗ Z` chain: for every integer `t ≥ 1` (here `t = t_d`),

1. `p_t(f) = 2^{−n} ∑_{x,y} κ(x, y) f(x)(1 − f(y))` (eq. (16));
2. `|⟨ξ_{xy}|ψ_f⟩|² = 1[f(x) ≠ f(y)]/2ⁿ` for `(x, y) ∈ P_d`;
3. `⟨ψ_f|Q_d|ψ_f⟩ = q_d(f)` (eq. (19));
4. `∑ₓ h_d(x) = 0`;
5. `⟨ψ_f|H_d ⊗ Z|ψ_f⟩ = 2^{−n} ∑ₓ h_d(x)(1 − 2f(x)) = −2·2^{−n} ∑ₓ h_d(x) f(x)
   = −2·2^{−n} ∑_{x,y} κ(x, y)(f(x) − f(y))`;
6. `E[p̂_d] = p_{t_d}(f)`: with `U_d`, `V_d` the outcomes of measuring `Q_d` and `H_d ⊗ Z` on a
   copy of `|ψ_f⟩`, `½ E[U_d] − ¼ E[V_d] = p_{t_d}(f)`.

**Formalization Note.** `f(x)` is read as `1` or `0`. `⟨ψ|A|ψ⟩` is `star ψ ⬝ᵥ (A *ᵥ ψ)`. The
expectations in 6 are integrals against `obsLaw`, the outcome law of measuring the observable
in its eigenbasis. The subsection's standing assumptions `n ≥ n₀`, `n^{−1/2} ≤ ε ≤ 1/2` and
`t = t_d` are not used by these identities and are not imposed. -/
theorem path_expectation (n : ℕ) (ε : ℝ) (t : ℕ) (ht : 1 ≤ t) (f : Qubits n → Bool) :
    pathProb ε t f = (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y *
      ((if f x = true then 1 else 0) * (1 - if f y = true then 1 else 0))) / 2 ^ n ∧
    (∀ x y : Qubits n, PathPair ε t x y →
      Complex.normSq (star (xi x y) ⬝ᵥ fnState f) = (if f x ≠ f y then 1 else 0) / 2 ^ n) ∧
    star (fnState f) ⬝ᵥ (pathQ n ε t *ᵥ fnState f) = ((qd ε t f : ℝ) : ℂ) ∧
    ∑ x : Qubits n, hFun ε t x = 0 ∧
    star (fnState f) ⬝ᵥ (pathHZ n ε t *ᵥ fnState f) =
      (((∑ x : Qubits n, hFun ε t x * (1 - 2 * if f x = true then 1 else 0)) / 2 ^ n : ℝ) : ℂ) ∧
    (∑ x : Qubits n, hFun ε t x * (1 - 2 * if f x = true then 1 else 0)) / 2 ^ n =
      -2 * (∑ x : Qubits n, hFun ε t x * (if f x = true then 1 else 0)) / 2 ^ n ∧
    -2 * (∑ x : Qubits n, hFun ε t x * (if f x = true then 1 else 0)) / 2 ^ n =
      -2 * (∑ x : Qubits n, ∑ y : Qubits n, kappa ε t x y *
        ((if f x = true then 1 else 0) - (if f y = true then 1 else 0))) / 2 ^ n ∧
    (∫ u, u ∂(obsLaw (pathQ n ε t) (pathQ_isHermitian n ε t) (fnVec f))) / 2 -
      (∫ v, v ∂(obsLaw (pathHZ n ε t) (pathHZ_isHermitian n ε t) (fnVec f))) / 4 =
        pathProb ε t f := by sorry

end QCopyMono

