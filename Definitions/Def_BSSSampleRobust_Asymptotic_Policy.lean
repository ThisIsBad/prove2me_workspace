import Mathlib

open MeasureTheory

open scoped ENNReal Classical

namespace BSSSampleRobust.Asymptotic

/-- A finite real coordinate space with its chosen lp norm and Borel sigma algebra. -/
abbrev Vec (p : ℝ≥0∞) (ι : Type) := PiLp p (fun _ : ι => ℝ)

instance vecMeasurableSpace (p : ℝ≥0∞) (ι : Type) : MeasurableSpace (Vec p ι) :=
  borel (Vec p ι)

instance vecBorelSpace (p : ℝ≥0∞) (ι : Type) : BorelSpace (Vec p ι) := ⟨rfl⟩

/-- Dimensions for a finite horizon, including the integer suffix of each decision. -/
structure Layout where
  T : ℕ
  positive_horizon : 0 < T
  d : Fin T → ℕ
  n : Fin T → ℕ
  integerCount : Fin T → ℕ
  integer_le : ∀ t, integerCount t ≤ n t
  positive_dimension : 0 < ∑ t, d t

abbrev Coord (D : Layout) := (t : Fin D.T) × Fin (D.d t)
abbrev Path (p : ℝ≥0∞) (D : Layout) := Vec p (Coord D)
abbrev History (D : Layout) (t : Fin D.T) :=
  {i : Coord D // i.1 < t} → ℝ
abbrev Decision (p : ℝ≥0∞) (D : Layout) (t : Fin D.T) := Vec p (Fin (D.n t))

def historyOf {p : ℝ≥0∞} {D : Layout} (t : Fin D.T) (z : Path p D) : History D t :=
  fun i => z i.1

/-- All Borel measurable history policies, with the last integerCount coordinates integral. -/
structure Policy (p : ℝ≥0∞) (D : Layout) where
  act : (t : Fin D.T) → History D t → Decision p D t
  measurable_act : ∀ t, Measurable (act t)
  integer_act : ∀ t h (i : Fin (D.n t)),
    D.n t - D.integerCount t ≤ i.val → ∃ k : ℤ, act t h i = (k : ℝ)

end BSSSampleRobust.Asymptotic
