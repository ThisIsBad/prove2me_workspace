import Mathlib

noncomputable section

namespace SubspaceEvasion312.Explicit
open scoped BigOperators ENNReal

abbrev Vec (F : Type) (n : ℕ) := Fin n → F
abbrev Blocks (F : Type) (s m : ℕ) := Fin m → Vec F s
abbrev Code (F : Type) [Field F] (s m : ℕ) := Submodule F (Blocks F s m)

/-- Definition 3. Finiteness is explicit even over an infinite field. -/
def Evasive {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A : Set V) (r c : ℕ) : Prop :=
  ∀ U : Submodule F V, Module.finrank F U ≤ r →
    (A ∩ (U : Set V)).Finite ∧ (A ∩ (U : Set V)).ncard ≤ c

/-- The introductory convention: translates of linear spaces. -/
def AffineEvasive {F : Type} [Field F] {n : ℕ} (A : Set (Vec F n)) (r c : ℕ) : Prop :=
  ∀ U : Submodule F (Vec F n), Module.finrank F U ≤ r → ∀ a : Vec F n,
    (A ∩ {x | x - a ∈ U}).Finite ∧ (A ∩ {x | x - a ∈ U}).ncard ≤ c

/-- Definition 7, with the two coordinate blocks kept visible. -/
def graph {X Y : Type} (f : X → Y) : Set (X × Y) := {z | z.2 = f z.1}

def graphEquiv {X Y : Type} (f : X → Y) : X ≃ graph f where
  toFun x := ⟨(x, f x), rfl⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    have h : z.val.2 = f z.val.1 := z.property
    exact Prod.ext rfl h.symm

def hamming {F : Type} {s m : ℕ} (x y : Blocks F s m) : ℕ := by
  classical exact (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- Definition 4, including the existential witness in the product of input lists. -/
def recovered {F : Type} [Field F] {s m : ℕ} (C : Code F s m)
    (U : Submodule F (Blocks F s m)) (S : Fin m → Finset (Vec F s))
    (ρ : ℝ) : Set (Blocks F s m) :=
  {c | c ∈ C ∧ c ∈ U ∧ ∃ y : Blocks F s m,
    (∀ i, y i ∈ S i) ∧ (hamming c y : ℝ) ≤ ρ * m}

/-- Finite output bounds cannot hold vacuously for infinite recovered sets.
The extended value top is used only for the endpoint in Corollary 16. -/
def ListRecoverable {F : Type} [Field F] {s m : ℕ} (C : Code F s m)
    (r : ℕ) (ρ : ℝ) (ℓ : ℕ) (L : ℝ≥0∞) : Prop :=
  ∀ U : Submodule F (Blocks F s m), Module.finrank F U ≤ r →
    ∀ S : Fin m → Finset (Vec F s), (∀ i, (S i).card ≤ ℓ) →
      ∀ T : Finset (Blocks F s m), (↑T : Set _) ⊆ recovered C U S ρ →
        (T.card : ℝ≥0∞) ≤ L

/-- Dimension-correct source encoder; injectivity is not an independent assumption. -/
def IsEncoder {F : Type} [Field F] {s m k : ℕ}
    (C : Code F s m) (E : Vec F k →ₗ[F] Blocks F s m) : Prop :=
  k = Module.finrank F C ∧ LinearMap.range E = C

def codeRate {F : Type} [Field F] {s m : ℕ} (C : Code F s m) : ℝ :=
  (Module.finrank F C : ℝ) / (s * m : ℕ)

/-- Definition 11, including the zero subspace. -/
def RankCondenser {F : Type} [Field F] {s m : ℕ} (C : Code F s m) (r : ℕ) : Prop :=
  ∀ U : Submodule F (Blocks F s m), U ≤ C → Module.finrank F U ≤ r →
    ∃ i : Fin m, Set.InjOn (fun x : Blocks F s m => x i) U

def coordinateKernel {F : Type} [Field F] {s m : ℕ}
    (A : Submodule F (Blocks F s m)) (i : Fin m) : Submodule F (Blocks F s m) where
  carrier := {a | a ∈ A ∧ a i = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; exact ⟨A.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  smul_mem' := by intro a x hx; exact ⟨A.smul_mem a hx.1, by simp [hx.2]⟩

/-- Definition 13: tau is bounded above by one, with no lower bound. -/
def SubspaceDesign {F : Type} [Field F] {s m : ℕ}
    (C : Code F s m) (τ : ℕ → ℝ) : Prop :=
  (∀ t, τ t ≤ 1) ∧ ∀ t (A : Submodule F (Blocks F s m)),
    A ≤ C → Module.finrank F A ≤ t →
      (∑ i : Fin m, (Module.finrank F (coordinateKernel A i) : ℝ)) / m ≤
        (Module.finrank F A : ℝ) * τ t

def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2

def zeroErrorBound (ℓ : ℕ) (τr : ℝ) : ℝ≥0∞ :=
  if ℓ = 0 then 0 else if τr < 1 then ENNReal.ofReal ((ℓ : ℝ) ^ (1 / (1 - τr))) else ⊤

/-- Theorem 8's actual composition. -/
def compose {F : Type} [Field F] {s b m k : ℕ}
    (E : Vec F k →ₗ[F] Blocks F s m) (f : Vec F s → Vec F b)
    (x : Vec F k) : Blocks F b m := fun i => f (E x i)

end SubspaceEvasion312.Explicit
