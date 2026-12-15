import Definitions.Def_BasisWeightLearning_Exact_HiddenModel

namespace BasisWeightLearning.Exact
inductive PolicyTree (A S L : Type) : ℕ → Type
  | terminal (l : L) : PolicyTree A S L 0
  | decision {n : ℕ} (action : A) (children : S → PolicyTree A S L n) :
      PolicyTree A S L (n + 1)

noncomputable def policyValue {Θ A S L : Type} [Fintype S]
    (M : HiddenModel Θ A S) (terminal : L → Θ → ℝ) :
    {n : ℕ} → PolicyTree A S L n → Θ → ℝ
  | 0, .terminal l => terminal l
  | _ + 1, .decision a children => fun θ =>
      ∑ s, M.probability a s θ *
        (M.reward a s θ + M.discount * policyValue M terminal (children s) θ)
end BasisWeightLearning.Exact
