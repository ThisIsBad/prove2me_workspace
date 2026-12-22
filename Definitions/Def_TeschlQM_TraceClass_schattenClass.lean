import Mathlib
import Definitions.Def_TeschlQM_Shared_compactOperators
import Definitions.Def_TeschlQM_TraceClass_schattenNorm

namespace TeschlQM.TraceClass

open scoped ENNReal

/-- Teschl (6.20), p. 141: the **Schatten `p`-class** `𝔍_p(ℌ) = {K ∈ ℭ(ℌ) | ‖K‖_p < ∞}`. -/
def schattenClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : ℝ) : Set (H →L[ℂ] H) :=
  {K | K ∈ TeschlQM.Shared.compactOperators H ∧ schattenNorm p K < ⊤}

/-- Teschl (6.14), p. 140: a compact operator `K` is **Hilbert–Schmidt** if `∑_j s_j(K)² < ∞`,
i.e. `K ∈ 𝔍_2(ℌ)` (p. 142). -/
def IsHilbertSchmidt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) : Prop :=
  K ∈ schattenClass H 2

/-- Teschl, p. 142: `𝔍_1(ℌ)` is the space of **trace class** operators, i.e. compact operators with
`∑_j s_j(K) < ∞`. -/
def IsTraceClass {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) : Prop :=
  K ∈ schattenClass H 1

end TeschlQM.TraceClass
