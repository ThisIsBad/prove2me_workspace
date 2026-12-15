import Mathlib
import Definitions.Def_SpectralSparsify_Sampling_BernoulliSubset
import Definitions.Def_AdaptiveDynMIS_Main_BernoulliSample

namespace AdaptiveDynMIS.Main

/-- **Lemma 3.1** (Bernoulli sampling) (Chen, Fan, Zhang, arXiv:2611.05932 (PDF sha256
a65b11d9…ec4a), p. 20 (PDF 22)). For an indexed set `S` (a duplicate-free list) and `p ∈ (0, 1]`,
with i.i.d. `Geo(p)` values: the returned set `T` has the law of independent Bernoulli(`p`) selection
of the elements of `S`, i.e. `Pr[T = A] = p^{|A|} (1 - p)^{|S| - |A|}` for every `A ⊆ S`; and on every
run, if `|T| = s`, Algorithm 1 makes at most `s + 1` geometric draws and at most `s` `select`
calls. -/
theorem lemma_3_1 {α : Type*} [DecidableEq α] (S : List α) (hS : S.Nodup) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    (∀ A ⊆ S.toFinset,
      geoSeqMeasure p {g | (bernoulliSample S g).1 = A} =
        ENNReal.ofReal (SpectralSparsify.Sampling.outcomeProb S.toFinset (fun _ => p) A)) ∧
    ∀ g : ℕ → ℕ,
      (bernoulliSample S g).2.1 ≤ (bernoulliSample S g).1.card + 1 ∧
        (bernoulliSample S g).2.2 ≤ (bernoulliSample S g).1.card := by sorry

end AdaptiveDynMIS.Main

