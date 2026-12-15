import Mathlib

namespace Prove2MeNathansonSidon

def IsSystem {h : ℕ} (c : Fin h → ℤ) (N q : ℕ) (A : Fin h → Finset ℕ) : Prop :=
  (∀ i, A i ⊆ Finset.Icc 1 N ∧ (A i).card = q) ∧
  Set.InjOn (fun x : Fin h → ℕ => ∑ i, c i*(x i : ℤ))
    {x | ∀ i, x i ∈ A i}

noncomputable def maxSize {h : ℕ} (c : Fin h → ℤ) (N : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ A, IsSystem c N q A}

end Prove2MeNathansonSidon