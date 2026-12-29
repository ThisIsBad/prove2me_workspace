import Mathlib
import Definitions.Def_ChvatalSankoff_Constant
import Definitions.Def_ChvatalSankoff_Certificate
import Theorems.Thm_ChvatalSankoff_theorem_4_1
import Theorems.Thm_ChvatalSankoff_lemma_4_2

set_option autoImplicit false

open ChvatalSankoff

namespace CSLFAux

lemma rep_reduced {h : ℕ} (q : State h) : q.rep.IsReduced := by
  unfold State.rep
  split_ifs with hq
  · exact hq
  · intro t ht
    simp only [State.IsReduced, not_forall] at hq
    obtain ⟨t0, ht0, hx⟩ := hq
    have : t = t0 := Fin.ext (by omega)
    subst this
    simp only [State.compl, Bool.not_eq_false']
    simpa using hx

lemma start_reduced (h : ℕ) : (startState h).IsReduced := by
  intro t _; rfl

end CSLFAux

open CSLFAux in
theorem solution (h : ℕ) (hh : 2 ≤ h) (z lam θ : ℝ) (hz0 : 0 < z) (hz1 : z < 1 / 2)
    (hlam : 0 < lam) (hθ : 0 < θ) (S : Set (State h)) (v : State h → ℝ)
    (hS : IsCertificate deltaRed z lam S v) (hpow : lam ^ θ < (2 * z) ^ 2) :
    gamma2 ≤ θ := by
  set Sred : Set (State h) := {q | q ∈ S ∧ q.IsReduced} with hSred
  have hred : ∀ q ∈ Sred, q.IsReduced := fun q hq => hq.2
  have hcert : IsCertificate deltaRed z lam Sred v := by
    refine ⟨⟨hS.start_mem, start_reduced h⟩, ?_, fun q hq => hS.pos q hq.1,
      fun q hq => hS.row_le q hq.1⟩
    intro q hq p hp q' hq'
    refine ⟨hS.closed q hq.1 p hp q' hq', ?_⟩
    unfold deltaRed at hq'
    cases hd : delta q (matchPair p.1 p.2) with
    | none => rw [hd] at hq'; simp at hq'
    | some q'' =>
      rw [hd] at hq'
      simp only [Option.map_some, Option.some.injEq] at hq'
      rw [← hq']
      exact rep_reduced q''
  obtain ⟨⟨v', hv'⟩, hall⟩ := lemma_4_2 h hh z lam Sred v hred hcert
  have hcert' := hall v' hv'
  have h2z : 0 < 2 * z := by positivity
  have h2z1 : 2 * z < 1 := by linarith
  have hsq : (2 * z) ^ 2 < 1 := by nlinarith
  have hlam1 : lam < 1 := by
    by_contra hge
    push_neg at hge
    have : 1 ≤ lam ^ θ := Real.one_le_rpow hge hθ.le
    linarith
  have hbound := theorem_4_1 h hh z lam hz0 hz1 hlam hlam1 _ v' hcert'
  have hll : Real.log lam < 0 := Real.log_neg hlam hlam1
  have hlog : θ * Real.log lam < 2 * Real.log (2 * z) := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos hlam θ) hpow
    rw [Real.log_rpow hlam, Real.log_pow] at this
    push_cast at this
    linarith
  have : 2 * Real.log (2 * z) / Real.log lam < θ := by
    rw [div_lt_iff_of_neg hll]; linarith
  linarith
