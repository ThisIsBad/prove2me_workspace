import Definitions.Def_TCS500_C_ArithmeticLogic

open Atlas500.GroupC Atlas500.GroupC.FirstOrderProof

namespace Fc6D

abbrev Fm := FirstOrderProof.Formula PV.Sym
abbrev Tm := FirstOrderProof.Term PV.Sym

/-- the atom substitution really substitutes into the substituted term -/
example (x : ℕ) (t a b : Tm) : Formula.sub x t (.eq a b) = .eq (Term.sub x a t) (Term.sub x b t) := rfl

/-- derivable in every context -/
def D (p : Fm) : Prop := ∀ Γ, Derives PV.Proof.Axiom Γ p

def cj (p q : Fm) : Fm := .imp (.imp p (.imp q .bot)) .bot

theorem cj1 {p q : Fm} (h : D (cj p q)) : D p := fun Γ =>
  Derives.classical (Derives.impI (Derives.impE (h _) (Derives.impI (Derives.impI
    (Derives.impE (p := p) (Derives.hyp (by simp)) (Derives.hyp (by simp)))))))

theorem cj2 {p q : Fm} (h : D (cj p q)) : D q := fun Γ =>
  Derives.classical (Derives.impI (Derives.impE (h _) (Derives.impI
    (Derives.hyp (by simp)))))

def qf : Fm → Bool
  | .all _ _ => false
  | .imp p q => qf p && qf q
  | _ => true

theorem ff_qf (x : ℕ) (t : Tm) : ∀ p : Fm, qf p = true → p.freeFor x t
  | .eq _ _, _ => by simp [Formula.freeFor]
  | .le _ _, _ => by simp [Formula.freeFor]
  | .bot, _ => by simp [Formula.freeFor]
  | .imp p q, h => by
      simp only [qf, Bool.and_eq_true] at h
      simp only [Formula.freeFor]
      exact ⟨ff_qf x t p h.1, ff_qf x t q h.2⟩
  | .all _ _, h => by simp [qf] at h

theorem qf_sub (x : ℕ) (t : Tm) : ∀ p : Fm, qf (p.sub x t) = qf p
  | .eq _ _ => rfl
  | .le _ _ => rfl
  | .bot => rfl
  | .imp p q => by simp only [Formula.sub, qf, qf_sub x t p, qf_sub x t q]
  | .all _ _ => by simp only [Formula.sub, qf]

def body2 : Fm → Fm
  | .all _ (.all _ b) => b
  | p => p

def Bb : Fm := body2 (PV.Proof.basic 0)

theorem basic_eq : PV.Proof.basic 0 = .all 0 (.all 1 Bb) := rfl

theorem qfBb : qf Bb = true := by decide

def v7 : Tm := .var 7
def E7 : Fm := .eq v7 v7
def L7 : Fm := .le v7 v7

theorem s1 : D (.all 1 (Formula.sub 0 v7 Bb)) := fun Γ => by
  have h0 : Derives PV.Proof.Axiom Γ (.all 0 (.all 1 Bb)) := by
    rw [← basic_eq]; exact Derives.ax PV.Proof.Axiom.arithmetic
  have hff : (Formula.all 1 Bb).freeFor 0 v7 := by
    simp only [Formula.freeFor]
    intro _
    refine ⟨fun _ h => ?_, ff_qf 0 v7 Bb qfBb⟩
    have : (1 : ℕ) = 7 := h
    omega
  exact Derives.allE v7 hff h0

theorem s2 : D (Formula.sub 1 v7 (Formula.sub 0 v7 Bb)) := fun Γ =>
  Derives.allE v7 (ff_qf 1 v7 _ (by rw [qf_sub]; exact qfBb)) (s1 Γ)

theorem h5 : D L7 := cj1 (cj2 (cj2 (cj2 (cj2 s2))))

theorem h6 : D (cj (.imp L7 (cj L7 (.imp E7 .bot))) (.imp (cj L7 (.imp E7 .bot)) L7)) :=
  cj1 (cj2 (cj2 (cj2 (cj2 (cj2 s2)))))

theorem bot_all : D .bot := fun Γ => by
  have h7 : D (.imp L7 (cj L7 (.imp E7 .bot))) := cj1 h6
  have h8 : D (cj L7 (.imp E7 .bot)) := fun Γ => Derives.impE (h7 Γ) (h5 Γ)
  have h9 : D (.imp E7 .bot) := cj2 h8
  exact Derives.impE (h9 Γ) (Derives.refl v7)

end Fc6D

theorem solution : ¬ Atlas500.GroupC.TCS1098 := by
  intro h
  apply h PV.Sym.succ
  exact Derives.classical (Derives.impI (Fc6D.bot_all _))
