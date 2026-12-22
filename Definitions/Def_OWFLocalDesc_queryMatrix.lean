import Mathlib
set_option autoImplicit false

namespace OWFLocalDesc

/-- **The query matrix `M_X` (Lemma 4.4).** Myrisiotis, *One-Way Functions and Local Descriptions of Random Data*, STOC 2027 submission
(held manuscript, sha256 d818fa43…4c4e), Lemma 4.4, p.18:
"Let M_X be the matrix whose ith row is S(X_i)." -/
def queryMatrix {m n L : ℕ} (S : (Fin n → Bool) → (Fin L → ZMod 2)) (X : Fin m → Fin n → Bool) :
    Matrix (Fin m) (Fin L) (ZMod 2) :=
  Matrix.of fun i j => S (X i) j

end OWFLocalDesc
