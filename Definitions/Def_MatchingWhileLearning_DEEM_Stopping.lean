import Definitions.Def_MatchingWhileLearning_DEEM_Learning

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace MatchingWhileLearning.DEEM
attribute [local instance] Classical.propDecidable

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The length-k cylinder probability for IID job sampling, conditional on true i. -/
def iidHistoryProb (M : Model I J) (a : WildeQIT.FinDist J) (i : I) (h : History J) : ℝ :=
  (h.map (fun o => a.prob o.1 * outcome M i o)).prod

def crossed (M : Model I J) (i : I) (B : Set I) (m : ℝ) (h : History J) : Prop :=
  ∀ i' ∈ B, m * likelihood M h i' ≤ likelihood M h i

/-- Tail-sum expectation of inf{k>0 : all odds exceed m}; no-hit paths contribute infinity. -/
def stoppingExpectation (M : Model I J) (a : WildeQIT.FinDist J) (i : I)
    (B : Set I) (m : ℝ) : ENNReal :=
  ∑' k : ℕ, ∑ h ∈ histories k,
    if ∀ t, 0 < t → t ≤ k → ¬ crossed M i B m (h.drop (k - t))
    then ENNReal.ofReal (iidHistoryProb M a i h) else 0

/-- Probability of crossing by N under the alternative true type i'. -/
def crossingProbability (M : Model I J) (a : WildeQIT.FinDist J) (i i' : I)
    (N : ℕ) (threshold : ℝ) : ENNReal :=
  ∑ h ∈ histories N, if ∃ k, 0 < k ∧ k ≤ N ∧
      threshold * likelihood M (h.drop (N - k)) i' ≤ likelihood M (h.drop (N - k)) i
    then ENNReal.ofReal (iidHistoryProb M a i' h) else 0

/-- Simultaneous downward passage for arbitrary real-valued random walks. -/
def downwardTime {Ω : Type} {V : ℕ} (X : Fin V → ℕ → Ω → ℝ)
    (start : Fin V → ℝ) (lower : ℝ) (ω : Ω) : ENat :=
  ⨅ n : {n : ℕ // ∃ j, start j + ∑ k ∈ Finset.range n, X j k ω < lower}, (n.val : ENat)

/-- T on finite-hit paths, zero on no-hit paths, as in T 1_{T<∞}. -/
def finiteHitExpectation {Ω : Type} [MeasurableSpace Ω] {V : ℕ}
    (P : Measure Ω) (X : Fin V → ℕ → Ω → ℝ) (start : Fin V → ℝ) (lower : ℝ) : ENNReal :=
  ∫⁻ ω, ((downwardTime X start lower ω).toNat : ENNReal) ∂P

end MatchingWhileLearning.DEEM
