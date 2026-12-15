import Mathlib

namespace Prove2MeSteinerbergerFeldheimTail

open MeasureTheory

noncomputable def density (x : ℝ) : ℝ :=
  if 0 ≤ x then (1+x/100)*Real.exp (-x-x^2/200) else 0

noncomputable def law : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

noncomputable def mean : ℝ :=
  ∫ x : ℝ, x ∂law

noncomputable def numerator (z : ℝ) : ℝ :=
  ((law.prod law) {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ min p.1 p.2 ≤ z}).toReal

noncomputable def denominator (z : ℝ) : ℝ :=
  ((law.prod law) {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ z ≤ min p.1 p.2}).toReal

noncomputable def ratio (z : ℝ) : ℝ :=
  numerator z/denominator z

end Prove2MeSteinerbergerFeldheimTail