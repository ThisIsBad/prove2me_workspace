import Mathlib

namespace MinrankTW

/-- The **join** of two linear relations (Perles–Weinstein, *Efficient Algorithms for Minrank and Index Coding for Low-Treewidth Graphs*, STOC 2027 submission manuscript (sha256 32a91384…c57991), §2.1, p.6, Eq. (7)):
`R₁ ⊞ R₂ = {(x, y₁ + y₂) : (x, y₁) ∈ R₁, (x, y₂) ∈ R₂}`. -/
def relJoin {F : Type*} [Field F] {α γ : Type*} (R₁ R₂ : Submodule F ((α → F) × (γ → F))) :
    Submodule F ((α → F) × (γ → F)) where
  carrier := {p | ∃ y₁ y₂, (p.1, y₁) ∈ R₁ ∧ (p.1, y₂) ∈ R₂ ∧ p.2 = y₁ + y₂}
  zero_mem' := ⟨0, 0, R₁.zero_mem, R₂.zero_mem, by simp⟩
  add_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b, ha, hb, h⟩ ⟨a', b', ha', hb', h'⟩
    dsimp only at ha hb h ha' hb' h'
    refine ⟨a + a', b + b', ?_, ?_, ?_⟩
    · simpa using R₁.add_mem ha ha'
    · simpa using R₂.add_mem hb hb'
    · simp only [Prod.snd_add, h, h']
      abel
  smul_mem' := by
    rintro r ⟨x, y⟩ ⟨a, b, ha, hb, h⟩
    dsimp only at ha hb h
    refine ⟨r • a, r • b, ?_, ?_, ?_⟩
    · simpa using R₁.smul_mem r ha
    · simpa using R₂.smul_mem r hb
    · simp only [Prod.smul_snd, h, smul_add]

end MinrankTW
