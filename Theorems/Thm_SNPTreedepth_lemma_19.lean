import Mathlib
import Definitions.Def_SNPTreedepth_Structure
import Definitions.Def_SNPTreedepth_Sentence
import Definitions.Def_SNPTreedepth_treedepth
import Definitions.Def_SNPTreedepth_ptype

set_option autoImplicit false

namespace SNPTreedepth

/-- **Lemma 19** (Depian, Ganian, Greilhuber, Gründel, Wietheger, *A Uniform Algorithm for Strict NP on
Bounded-Treedepth Structures*, STOC 2027 submission (manuscript sha256 98e4e1a9…), p.18 (PDF p.19)): "There is a computable function g such that for any
instance (R, φ) of SNP Model Checking, any treedepth decomposition T of R of height h, and any
integer p ≥ 1 the number |{p-type(v) | v ∈ V(R)}| of distinct vertex p-types is bounded by
g(h, p, |φ|)."

**Formalization Note** "Computable" for a function of three arguments is `Computable` of its
uncurried form on `ℕ × ℕ × ℕ`. An instance of SNP Model Checking is a well-formed sentence `φ` and a
structure `R` of the signature of `φ` on a finite non-empty domain. Vertex `p`-types are compared
through their codes (`ptype`), which are equal exactly when the types are equal. -/
theorem lemma_19 :
    ∃ g : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => g x.1 x.2.1 x.2.2) ∧
      ∀ (σ : Signature) (φ : Sentence σ), φ.WellFormed →
      ∀ (V : Type) [Fintype V] [Nonempty V] (R : Structure σ V) (T : RootedForest V),
        IsTDDecomp R T → ∀ p : ℕ, 1 ≤ p →
          (Finset.univ.image (ptype R T p)).card ≤ g T.height p φ.length := by sorry

end SNPTreedepth

