import Mathlib
import Definitions.Def_ScaleInvRM_Basic
import Definitions.Def_DilatableEntropy_SeqDecisionProblem
import Definitions.Def_DilatableEntropy_seqFormPolytope

namespace ScaleInvRM

/-!
# Tree-form decision problems, sequence form, two-player zero-sum extensive-form games and CFR

Zhang, Anagnostides and Sandholm, arXiv:2510.04407v3, Section 6, pp. 13–14 (PDF 15–16).

**Formalization Note.**
* A player's tree-form decision problem is the published `DilatableEntropy.SeqDecisionProblem`:
  finitely many decision points `J`, a finite nonempty action set `A j` at each, the parent sequence
  `p_j = parent j` (`none` is the empty sequence `∅`), and a well-founded child relation (the
  decision points form a tree). Its sequences are `Seq P = {∅} ∪ {ja}` and its sequence-form
  strategy set `Q` is the published `DilatableEntropy.seqFormPolytope P`
  (`q ≥ 0`, `q[∅] = 1`, `∑_{a} q[ja] = q[p_j]`), which is the set of sequence forms of behavioral
  strategies (Romanovskii; Koller–Megiddo–von Stengel; the paper's `Q`, p. 13).
* A behavioral strategy is `b : (j : J) → A j → ℝ` with `b j ∈ Δ(A j)` (`IsBehavioral`).
* `reach P b j = q[p_j]`, the probability of the path to `j`, defined by well-founded recursion up
  the tree (`parent_wf`); `seqForm P b` is the sequence form `q[∅] = 1`,
  `q[ja] = q[p_j]·b_j[a] = ∏_{j'a' ⪯ ja} b_{j'}[a']` (p. 13).
* `cfUtil P g b j` is the counterfactual utility at decision point `j` of the player whose
  sequence-form utility vector is `g = G(q)` (p. 14):
  `F_j(x)[a] = g[ja] + ∑_{k ∈ C_{ja}} ⟨F_k(x), x_k⟩`, `C_{ja} = {k : p_k = ja}`, by well-founded
  recursion down the tree.
* The two-player zero-sum game: player 1's tree `P₁`, player 2's tree `P₂`, payoff matrix
  `A : Matrix (Seq P₁) (Seq P₂) ℝ`; player 1 maximizes `q₁ᵀAq₂`, player 2 minimizes it. The joint
  operator is `G(q₁, q₂) = (Aq₂, −Aᵀq₁)`; player 1's counterfactual utilities use `g = Aq₂`, player
  2's use `g = −Aᵀq₁`. The joint decision points `J = J₁ ⊔ J₂` are handled player by player.
* `nashGap P₁ P₂ A q₁ q₂ = max_{q₁' ∈ Q₁} q₁'ᵀAq₂ − min_{q₂' ∈ Q₂} q₁ᵀAq₂'`; an `ε`-approximate Nash
  equilibrium has Nash gap `≤ ε`. `Q₁`, `Q₂` are nonempty and compact (entries in `[0, 1]`), so the
  real `sSup`/`sInf` are attained.
* `IsFullReach P q`: `q[p_j] > 0` for every decision point `j` (p. 14).
* `cfRegret`: the counterfactual regret `Reg_j(T) = max_{x'_j ∈ Δ(A_j)} ∑_{t=1}^T ⟨u_j(t), x'_j − x_j(t)⟩`
  of the local regret minimizer at `j`, with utilities `u_j(t)` (in CFR, `F_j(x(t))`).
* `NoMovementUntilNonconstant` is Assumption 5.4 for a local regret minimizer on `Δ(A_j)` (used by
  Theorem 6.2 and Corollary 6.3): on the simplex, "`u(τ) = 0`" is read as "`u(τ)` is a constant vector
  `c·1`", i.e. zero on the tangent space of `Δ(A_j)` (the trigger `[r̃(t)]₊ = 0` of Algorithm 2 fires
  exactly while all past utilities are constant, and a constant utility does not move a Euclidean
  projection onto the simplex); the start `x̃(1)` is in the relative interior of `Δ(A_j)` (all entries
  positive).
-/

open Finset DilatableEntropy

/-- Behavioral strategies of a tree-form decision problem: a vector `b j` on `A j` at every decision
point. -/
abbrev Behavioral (P : SeqDecisionProblem) : Type := (j : P.J) → P.A j → ℝ

/-- `b` is a behavioral strategy: `b j ∈ Δ(A j)` for every decision point `j`. -/
def IsBehavioral (P : SeqDecisionProblem) (b : Behavioral P) : Prop :=
  ∀ j, b j ∈ stdSimplex ℝ (P.A j)

/-- The parent relation (`j'` is the decision point of `j`'s parent sequence) is well-founded: the
tree has finite depth. -/
theorem parent_wf (P : SeqDecisionProblem) :
    WellFounded (fun j' j : P.J => ∃ a, P.parent j = some ⟨j', a⟩) := by
  classical
  let R : P.J → P.J → Prop := fun j' j => ∃ a, P.parent j' = some ⟨j, a⟩
  have hR : WellFounded (Relation.TransGen R) := P.wf.transGen
  let S : P.J → P.J → Prop := fun a b => Relation.TransGen R b a
  have : IsTrans P.J S := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
  have : Std.Irrefl S := ⟨fun a h => hR.irrefl.irrefl a h⟩
  have hS : WellFounded S := Finite.wellFounded_of_trans_of_irrefl S
  exact Subrelation.wf (fun {_ _} h => Relation.TransGen.single h) hS

/-- `reach P b j = q[p_j]`: the product of `b_{j'}[a']` over the actions `j'a'` on the path from the
root to decision point `j`. -/
noncomputable def reach (P : SeqDecisionProblem) (b : Behavioral P) : P.J → ℝ :=
  (parent_wf P).fix fun j ih =>
    match h : P.parent j with
    | none => 1
    | some ⟨j', a⟩ => ih j' ⟨a, h⟩ * b j' a

/-- The sequence form `q` of a behavioral strategy `b`: `q[∅] = 1`, `q[ja] = q[p_j] · b_j[a]`. -/
noncomputable def seqForm (P : SeqDecisionProblem) (b : Behavioral P) : Seq P → ℝ
  | none => 1
  | some ⟨j, a⟩ => reach P b j * b j a

/-- The counterfactual utility (p. 14) of a player with sequence-form utility vector `g`, at
behavioral strategy `b`: `F_j(b)[a] = g[ja] + ∑_{k : p_k = ja} ⟨F_k(b), b_k⟩`. -/
noncomputable def cfUtil (P : SeqDecisionProblem) (g : Seq P → ℝ) (b : Behavioral P) :
    (j : P.J) → P.A j → ℝ :=
  P.wf.fix fun j ih a =>
    g (some ⟨j, a⟩) +
      ∑ k ∈ (Finset.univ.filter fun k : P.J => P.parent k = some ⟨j, a⟩).attach,
        dot (ih k.1 ⟨a, (Finset.mem_filter.1 k.2).2⟩) (b k.1)

/-- The counterfactual regret `Reg_j(T)` of the local regret minimizer at `j` that played `x_j(t)`
against the utilities `u_j(t)`. -/
noncomputable def cfRegret (P : SeqDecisionProblem) (u x : ℕ → Behavioral P) (j : P.J) (T : ℕ) :
    ℝ :=
  regret (stdSimplex ℝ (P.A j)) (fun t => x t j) (fun t => u t j) T

/-- Player 1's counterfactual utilities at the joint behavioral profile `(b₁, b₂)`: `g = A q₂`. -/
noncomputable def cfUtil₁ (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (b₁ : Behavioral P₁) (b₂ : Behavioral P₂) : Behavioral P₁ :=
  cfUtil P₁ (A.mulVec (seqForm P₂ b₂)) b₁

/-- Player 2's counterfactual utilities at the joint behavioral profile `(b₁, b₂)`: `g = −Aᵀ q₁`. -/
noncomputable def cfUtil₂ (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (b₁ : Behavioral P₁) (b₂ : Behavioral P₂) : Behavioral P₂ :=
  cfUtil P₂ (-(A.transpose.mulVec (seqForm P₁ b₁))) b₂

/-- The Nash gap of `(q₁, q₂)`: `max_{q₁' ∈ Q₁} q₁'ᵀAq₂ − min_{q₂' ∈ Q₂} q₁ᵀAq₂'`. -/
noncomputable def nashGap (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (q₁ : Seq P₁ → ℝ) (q₂ : Seq P₂ → ℝ) : ℝ :=
  sSup ((fun q : Seq P₁ → ℝ => dot q (A.mulVec q₂)) '' seqFormPolytope P₁) -
    sInf ((fun q : Seq P₂ → ℝ => dot q₁ (A.mulVec q)) '' seqFormPolytope P₂)

/-- `(q₁, q₂)` is a Nash equilibrium of the zero-sum game `max_{q₁} min_{q₂} q₁ᵀAq₂`. -/
def IsNashEq (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ)
    (q₁ : Seq P₁ → ℝ) (q₂ : Seq P₂ → ℝ) : Prop :=
  q₁ ∈ seqFormPolytope P₁ ∧ q₂ ∈ seqFormPolytope P₂ ∧
  (∀ q ∈ seqFormPolytope P₁, dot q (A.mulVec q₂) ≤ dot q₁ (A.mulVec q₂)) ∧
  (∀ q ∈ seqFormPolytope P₂, dot q₁ (A.mulVec q₂) ≤ dot q₁ (A.mulVec q))

/-- `q` is full-reach: every decision point is reached with positive probability, `q[p_j] > 0`. -/
def IsFullReach (P : SeqDecisionProblem) (q : Seq P → ℝ) : Prop :=
  ∀ j : P.J, 0 < q (P.parent j)

/-- The game admits a full-reach Nash equilibrium. -/
def HasFullReachNash (P₁ P₂ : SeqDecisionProblem) (A : Matrix (Seq P₁) (Seq P₂) ℝ) : Prop :=
  ∃ q₁ q₂, IsNashEq P₁ P₂ A q₁ q₂ ∧ IsFullReach P₁ q₁ ∧ IsFullReach P₂ q₂

/-- The average sequence form `q̄(T) = (1/T) ∑_{t=1}^T q(t)` of the iterates. -/
noncomputable def avgSeqForm (P : SeqDecisionProblem) (x : ℕ → Behavioral P) (T : ℕ) : Seq P → ℝ :=
  avgIterate (fun t => seqForm P (x t)) T

/-- `v` is a constant vector `c·1`. -/
def IsConstVec {α : Type} (v : α → ℝ) : Prop := ∃ c : ℝ, v = fun _ => c

/-- **Assumption 5.4 on a simplex `Δ(α)`** (reading for decision points): the start `x̃(1)` has all
entries positive (relative interior of `Δ(α)`); while every past utility is a constant vector the
prediction is `0` and `x(t) = x̃(t) = x̃(1)`; afterwards `m(t) = f t` (`= F_j(x̃(t))`). -/
def NoMovementUntilNonconstant {α : Type} (xt m x u f : ℕ → α → ℝ) : Prop :=
  (∀ a, 0 < xt 1 a) ∧
  ∀ t : ℕ, 1 ≤ t →
    ((∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)) → m t = 0 ∧ x t = xt 1 ∧ xt t = xt 1) ∧
    (¬ (∀ τ : ℕ, 1 ≤ τ → τ < t → IsConstVec (u τ)) → m t = f t)

end ScaleInvRM
