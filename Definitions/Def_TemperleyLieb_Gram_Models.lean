import Mathlib
import Definitions.Def_TemperleyLieb_Gram_JM

noncomputable section

namespace TemperleyLieb.Gram

open QAlgorithms.Papers.Independent.Support21.P08

abbrev R := Polynomial ℤ
abbrev F := FractionRing R
def xF : F := algebraMap R F Polynomial.X

abbrev RDatum (n : ℕ) :=
  CellDatum (R := R) (A := TL R Polynomial.X n) (T := Tab n)
abbrev FDatum (n : ℕ) :=
  CellDatum (R := F) (A := TL F xF n) (T := Tab n)

/-- The field-valued content is the image of the integral p. 15 polynomial. -/
def rF {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (k : ℕ) : F :=
  algebraMap R F (r t k)

def ztF {n : ℕ} {f : Fin (n / 2 + 1)} (t : Tab n f) (k : ℕ) : F :=
  algebraMap R F (zt t k)

/-- The JM datum uses the displayed `T_k` and their p. 15 contents. -/
def IsPaperJMFamily (n : ℕ) (D : FDatum n) (J : JMFamily D (n + 1)) : Prop :=
  (∀ k : Fin (n + 1), J.L k = JM F xF n k) ∧
  (∀ (f : Fin (n / 2 + 1)) (t : Tab n f) (k : Fin (n + 1)),
    J.content ⟨f, t⟩ k = rF t k)

end TemperleyLieb.Gram
