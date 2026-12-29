import Definitions.Def_EFXMenusModel
open EFXMenus

theorem EFXMenus.blockers :
    ∃ B : Finset (Fin 1024 × Fin 1024), B.card = 20325 ∧
      (∀ p, p ∈ B ↔ p.2 ≤ p.1 ∧ ¬ Uniform p) ∧
      ∀ p ∈ B, ∃ v : Row 10, (∀ g, 0 < v g) ∧
        ∀ A, ∃ w, Root p w ∧ ¬ Works A w (Add v) := by sorry

