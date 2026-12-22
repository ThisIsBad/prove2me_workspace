import Mathlib
import Definitions.Def_SelbergZeros_Defs

open SelbergZeros
open scoped ComplexConjugate
open Complex Set

theorem solution {F : ℂ → ℂ} (hF : IsSelberg F)
    (hd : Differentiable ℂ F) (hr : ∀ x : ℝ, conj (F x) = F x)
    (hl : (F lo).re < 0) (hh : 0 < (F hi).re) : RealCounterexample := by
  have hcont : Continuous (fun x : ℝ => (F x).re) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  have hle : lo ≤ hi := by unfold lo hi; norm_num
  have hmem : (0:ℝ) ∈ Icc ((F lo).re) ((F hi).re) := ⟨hl.le, hh.le⟩
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
  simp only at hx0
  refine ⟨F, hF, hd, x, ⟨?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with h | h
    · subst h; linarith
    · exact h
  · rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h] at hx0; linarith
    · exact h
  · have him : (F x).im = 0 := Complex.conj_eq_iff_im.mp (hr x)
    exact Complex.ext hx0 him
