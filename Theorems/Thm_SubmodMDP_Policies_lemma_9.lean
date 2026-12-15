import Mathlib
import Definitions.Def_SubmodMDP_Policies_Layered
import Definitions.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.Def_SubsamplingSM_Offline_IsMonotoneSetFn

namespace SubmodMDP.Policies

open NonmonotoneSubmod.Shared SubsamplingSM.Offline

/-- Lemma 9 (PDF p. 15), with `n^{O(r)}` instantiated as `(n+1)^{c(r+1)}` (`c` may depend on the
fixed `ε`), `n = |V|`, for every positive integer `c_D`. Given a linear function `ℓ` with
`ℓ_I ∈ [0, f(V)]` and `T ∈ [f(V)/(n c_D), f(V)]`, a deterministic program computes non-negative
integers `ℓ̄_I`, `T̄`, all at most `2 c_D² n^{r+3}/ε + 1`, such that for all `y ∈ [0,1]^{(V choose ≤r+1)}`:
`ℓ̄(y) < T̄ ⇒ ℓ(y) < T`, and `ℓ(y) < (1-ε)T ⇒ ℓ̄(y) < T̄`. -/
theorem lemma_9 (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, ∃ Alg : Program, Alg.Deterministic ∧
    ∀ N : ℕ, 1 ≤ N → ∀ r cD : ℕ, 1 ≤ cD →
    ∀ f : Finset (Fin N) → ℚ, (∀ X, 0 ≤ f X) → IsMonotoneSetFn (fun X => (f X : ℝ)) →
      Submodular (fun X => (f X : ℝ)) →
    ∀ ℓ : Finset (Fin N) → ℚ, (∀ I : Finset (Fin N), I.card ≤ r + 1 → 0 ≤ ℓ I ∧ ℓ I ≤ f Finset.univ) →
    ∀ T : ℚ, f Finset.univ / ((N : ℚ) * (cD : ℚ)) ≤ T → T ≤ f Finset.univ →
    let O : Oracle := ⟨N, f⟩
    let inp : List ℤ := [(N : ℤ), (r : ℤ), (cD : ℤ)] ++ encPoint N (r + 1) ℓ ++ encRat T
    let B : ℕ := (N + 1) ^ (c * (r + 1))
    HaltsWithin Alg O (wordLen inp O) inp B ∧
    ∀ σ : List ℤ, some σ ∈ (outLaw Alg O (wordLen inp O) inp B).support →
      ∃ ℓb : Finset (Fin N) → ℕ, ∃ Tb : ℕ, decodeL9 N r σ = some (ℓb, Tb) ∧
        (∀ I : Finset (Fin N), I.card ≤ r + 1 →
          (ℓb I : ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε + 1) ∧
        (Tb : ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε + 1 ∧
        ∀ y : Finset (Fin N) → ℝ, (∀ I : Finset (Fin N), I.card ≤ r + 1 → 0 ≤ y I ∧ y I ≤ 1) →
          (linEval r (fun I => (ℓb I : ℝ)) y < (Tb : ℝ) →
              linEval r (fun I => (ℓ I : ℝ)) y < (T : ℝ)) ∧
          (linEval r (fun I => (ℓ I : ℝ)) y < (1 - ε) * (T : ℝ) →
              linEval r (fun I => (ℓb I : ℝ)) y < (Tb : ℝ)) := by sorry

end SubmodMDP.Policies

