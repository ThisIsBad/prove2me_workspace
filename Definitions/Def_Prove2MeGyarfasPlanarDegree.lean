import Mathlib

namespace Prove2MeGyarfasPlanarDegree

abbrev Point := ℚ×ℚ

def det (p q r : Point) : ℚ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def line (p q : Point) : Set Point :=
  {r | det p q r=0}

def Noncollinear (S : Finset Point) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, det p q r ≠ 0

noncomputable def degree (S : Finset Point) (p : Point) : ℕ :=
  ((line p) '' {q : Point | q ∈ S ∧ q ≠ p}).ncard

noncomputable def multiplicity (S : Finset Point) (d : ℕ) : ℕ := by
  classical
  exact (S.filter (fun p => degree S p=d)).card

end Prove2MeGyarfasPlanarDegree