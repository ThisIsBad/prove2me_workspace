import Definitions.Def_MatchingWhileLearning_DEEM_Model

noncomputable section
open scoped BigOperators

namespace MatchingWhileLearning.DEEM
attribute [local instance] Classical.propDecidable

/-- Extended Bernoulli divergence, including incompatible supports. -/
def bernoulliKL (p q : ℝ) : ENNReal :=
  if (q = 0 ∧ p ≠ 0) ∨ (q = 1 ∧ p ≠ 1) then ⊤ else
    ENNReal.ofReal (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)))

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def information (M : Model I J) (a : WildeQIT.FinDist J) (i i' : I) : ENNReal :=
  ∑ j, ENNReal.ofReal (a.prob j) * bernoulliKL (M.reward i j) (M.reward i' j)

def learningRate (M : Model I J) (i : I) (a : WildeQIT.FinDist J) : ENNReal :=
  ⨅ i' : strong M i, information M a i i'

def learningCost (M : Model I J) (i : I) (a : WildeQIT.FinDist J) : ℝ :=
  ∑ j, a.prob j * (U M i - (M.reward i j - price M j))

/-- Zero-information distributions are inadmissible even when cost is zero.
The empty strong set gives rate infinity and ratio zero. -/
def learningRatio (M : Model I J) (i : I) (a : WildeQIT.FinDist J) : ENNReal :=
  if learningRate M i a = 0 then ⊤ else
    ENNReal.ofReal (learningCost M i a) / learningRate M i a

def Ci (M : Model I J) (i : I) : ENNReal := ⨅ a, learningRatio M i a

def C (M : Model I J) : ENNReal := ∑ i, ENNReal.ofReal (M.rho.prob i) * Ci M i

def BestConfirmation (M : Model I J) (i : I) (a : WildeQIT.FinDist J) : Prop :=
  learningRatio M i a = Ci M i ∧
  ∀ b, learningRatio M i b = Ci M i → learningRate M i b ≤ learningRate M i a

/-- The paper claims (25) is a minimum, not merely an infimum. -/
def RatioAttained (M : Model I J) : Prop :=
  ∀ i, ∃ a : WildeQIT.FinDist J, learningRatio M i a = Ci M i

/-- Total selector; source-level claims must also assert `ConfirmationValid`.
The fallback is not a confirmation policy satisfying (25)–(26). -/
def alpha (M : Model I J) (i : I) : WildeQIT.FinDist J :=
  chooseOr (pointMass M.kappa) (BestConfirmation M i)

/-- Explicit definedness of the source's confirmation construction (25)–(26).
This is a conclusion of results using DEEM, never an extra model hypothesis. -/
def ConfirmationValid (M : Model I J) : Prop :=
  ∀ i, BestConfirmation M i (alpha M i)

def likelihood (M : Model I J) (h : History J) (i : I) : ℝ :=
  M.rho.prob i * (h.map (outcome M i)).prod

def mapType [Nonempty I] (M : Model I J) (h : History J) : I :=
  chooseOr (Classical.arbitrary I) (fun i => ∀ i', likelihood M h i' ≤ likelihood M h i)

def weakTest (M : Model I J) (N : ℕ) (h : History J) (i : I) : Prop :=
  ∀ i', i' ≠ i → Real.log N * likelihood M h i' ≤ likelihood M h i

def strongTest (M : Model I J) (N : ℕ) (h : History J) (i : I) : Prop :=
  ∀ i' ∈ strong M i, (N : ℝ) * likelihood M h i' ≤ likelihood M h i

def uniform (M : Model I J) : WildeQIT.FinDist J where
  prob _ := 1 / Fintype.card J
  nonneg _ := by positivity
  sum_eq_one := by
    have h : Fintype.card J ≠ 0 := ne_of_gt (Fintype.card_pos_iff.mpr ⟨M.kappa⟩)
    simp [h]

/-- The first successful post-observation test freezes the label. -/
def label [Nonempty I] (M : Model I J) (N : ℕ) : History J → Option I
  | [] => none
  | a :: h => match label M N h with
    | some i => some i
    | none => let i := mapType M (a :: h)
              if weakTest M N (a :: h) i ∧ strongTest M N (a :: h) i then some i else none

def explore [Nonempty I] (M : Model I J) (N : ℕ) (h : History J) : WildeQIT.FinDist J :=
  if weakTest M N h (mapType M h) then alpha M (mapType M h) else uniform M

/-- Exploitation uses the fixed label, never the latent worker type. -/
def withExploit [Nonempty I] (M : Model I J) (N : ℕ) (y : Routing I J) : Policy J :=
  fun h => match label M N h with
    | none => explore M N h
    | some i => y i

/-- Kill the history mass as soon as a previous prefix was already labeled. -/
def exploreProb [Nonempty I] (M : Model I J) (N : ℕ) (i : I) : History J → ℝ
  | [] => 1
  | a :: h => if label M N h = none then
      exploreProb M N i h * (explore M N h).prob a.1 * outcome M i a else 0

def explorationMass [Nonempty I] (M : Model I J) (N : ℕ) (i : I) (j : J) : ℝ :=
  M.rho.prob i / N * ∑ k ∈ Finset.range N, ∑ h ∈ histories k,
    if label M N h = none then exploreProb M N i h * (explore M N h).prob j else 0

/-- A first label at age k leaves N-k exploitation periods. -/
def labelMass [Nonempty I] (M : Model I J) (N : ℕ) (i i' : I) : ℝ :=
  M.rho.prob i / N * ∑ k ∈ Finset.range N, ∑ h ∈ histories k,
    if label M N h = some i' then exploreProb M N i h * (N - k : ℕ) else 0

def totalMass [Nonempty I] (M : Model I J) (N : ℕ) (y : Routing I J) (i : I) (j : J) : ℝ :=
  explorationMass M N i j + ∑ i', labelMass M N i i' * (y i').prob j

def Full (M : Model I J) (j : J) : Prop :=
  j ≠ M.kappa ∧ load M (fun i => (xStar M i).prob) j = M.capacity j

/-- Equations (27)–(31). κ has infinite slack and no constraint. -/
def ExploitFeasible [Nonempty I] (M : Model I J) (N : ℕ) (y : Routing I J) : Prop :=
  (∀ i j, (xStar M i).prob j = 0 → (y i).prob j = 0) ∧
  (∀ j, Full M j → (∑ i, totalMass M N y i j) = M.capacity j) ∧
  (∀ j, j ≠ M.kappa → ¬ Full M j → (∑ i, totalMass M N y i j) < M.capacity j)

def yStar [Nonempty I] (M : Model I J) (N : ℕ) : Routing I J :=
  chooseOr (xStar M) (ExploitFeasible M N)

def deem [Nonempty I] (M : Model I J) (N : ℕ) : Policy J := withExploit M N (yStar M N)

def Supported (M : Model I J) (y : Routing I J) : Prop :=
  ∀ i j, j ∉ bestJobs M i → (y i).prob j = 0

def relaxedW (M : Model I J) (N : ℕ) (pi : Policy J) : ℝ :=
  W M N pi - ∑ j ∈ Finset.univ.erase M.kappa,
    price M j * (load M (routing M N pi) j - M.capacity j)

/-- Extended-real limits prevent an unbounded regret sequence from collapsing to zero. -/
def scaled (M : Model I J) (w : ℕ → ℝ) (doubleLog : Bool) (N : ℕ) : EReal :=
  (((N : ℝ) / (if doubleLog then Real.log (Real.log N) else Real.log N) *
    (VStar M - w N) : ℝ) : EReal)

end MatchingWhileLearning.DEEM
