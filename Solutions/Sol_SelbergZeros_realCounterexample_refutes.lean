import Mathlib
import Definitions.Def_SelbergZeros_Defs

open SelbergZeros
open scoped ComplexConjugate
open Complex Set

theorem solution (h : RealCounterexample) : ¬ SelbergGRH := by
  intro hG
  obtain ⟨F, hF, -, x, hx, hx0⟩ := h
  have h1 : lo = 11/20 := rfl
  have h2 : hi = 23/40 := rfl
  rw [mem_Ioo, h1, h2] at hx
  have := hG F hF (x : ℂ) (by simp; linarith [hx.1]) (by simp; linarith [hx.2]) hx0
  simp at this
  linarith [hx.1]
