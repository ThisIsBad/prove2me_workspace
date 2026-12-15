import Definitions.Def_CombOpt_MatroidPolytope_Graph_IsMatching

open MeasureTheory
set_option autoImplicit false
noncomputable section

namespace HarmonicRanking.Main

/-- Sampled ranks exclude 1, including for the step score. -/
abbrev Rank := Set.Ico (0 : ℝ) 1

/-- Lebesgue probability on the half-open unit interval. -/
def rankLaw : Measure Rank := Measure.comap Subtype.val volume

abbrev Ranks (L R : Type*) := (L ⊕ R) → Rank

/-- The finite independent product law, including the empty product. -/
def ranksLaw (L R : Type*) [Fintype L] [Fintype R] : Measure (Ranks L R) :=
  Measure.pi (fun _ => rankLaw)

/-- Potential weights are known, while the realized set is fixed and hidden. -/
structure Instance (L R : Type*) where
  weight : L × R → NNReal
  realized : Finset (L × R)

/-- Potential pairs have endpoints in the disjoint sum of the two vertex types. -/
def pairGraph (L R : Type*) : CombOpt.MatroidPolytope.Graph (L ⊕ R) (L × R) where
  ends := fun e => Sym2.mk (Sum.inl e.1) (Sum.inr e.2)

/-- Reuse the published generic graph matching predicate. -/
def IsMatching {L R : Type*} (M : Finset (L × R)) : Prop :=
  (pairGraph L R).IsMatching M

def matchingWeight {L R : Type*} (G : Instance L R) (M : Finset (L × R)) : ℝ :=
  ∑ e ∈ M, (G.weight e : ℝ)

/-- Finite maximum, with bottom 0. The empty matching is always feasible. -/
def OPT {L R : Type*} [Fintype L] [Fintype R] (G : Instance L R) : ℝ := by
  classical
  exact (((G.realized.powerset.filter IsMatching).sup
    (fun M => ∑ e ∈ M, G.weight e) : NNReal) : ℝ)

/-- Values outside [0,1) are irrelevant to this predicate. -/
def IsScore (h : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < h x) ∧
  AntitoneOn h (Set.Ico 0 1) ∧
  ∀ x ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt h (Set.Ico x 1) x

/-- Analytical extension, equation (8); these boundary inputs are never sampled. -/
def gain (h : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = 1 then (if y = 1 then 1 / 2 else 1)
  else if y = 1 then 0 else h y / (h x + h y)

end HarmonicRanking.Main
