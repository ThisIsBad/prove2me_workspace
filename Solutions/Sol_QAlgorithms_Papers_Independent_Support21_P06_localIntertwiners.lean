import Definitions.Def_QAlgorithms_Papers_Independent_Support21_P06

noncomputable section

open scoped BigOperators

open QAlgorithms.Papers.Independent.Renew46.P26 (Adjacent nextPosition)
open QAlgorithms.Papers.Independent.Support21.P06

attribute [local instance] Classical.propDecidable

section goalpart

universe v

variable {n : ℕ} {q : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A commutative ring acting on `V` through which all `x_j` factor. -/
structure XRing (A : AffineAction n q V) (R : Type*) [CommRing R] [Algebra ℂ R] where
  phi : R →ₐ[ℂ] Module.End ℂ V
  X : Fin n → R
  hX : ∀ j, phi (X j) = A.x j

theorem exists_xring {n : ℕ} {q : ℂ} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A : AffineAction n q V) : ∃ (R : Type v) (_ : CommRing R) (_ : Algebra ℂ R), Nonempty (XRing A R) := by
  have hc : ∀ a ∈ Set.range A.x, ∀ b ∈ Set.range A.x, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact A.x_commute i j
  letI : CommRing (Algebra.adjoin ℂ (Set.range A.x)) := Algebra.adjoinCommRingOfComm ℂ hc
  exact ⟨Algebra.adjoin ℂ (Set.range A.x), inferInstance, inferInstance,
    ⟨{ phi := (Algebra.adjoin ℂ (Set.range A.x)).val
       X := fun j => ⟨A.x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
       hX := fun j => rfl }⟩⟩

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def diR (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (a b : Fin n) : R :=
  (t b - t a)⁻¹ • ∑ k ∈ Finset.range (2 * Module.finrank ℂ V),
    (-(t b - t a)⁻¹ • (S.X b - S.X a - (t b - t a) • (1 : R))) ^ k

theorem phi_diR (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (a b : Fin n) :
    S.phi (diR A S t a b) = differenceInverse A t a b := by
  simp only [diR, differenceInverse, map_smul, map_sum, map_pow, map_sub, S.hX, map_one]

theorem gen_iff (A : AffineAction n q V) (t : Fin n → ℂ) (m : V)
    (h : IsGeneralizedWeightVector A t m) (j : Fin n) :
    ((A.x j - t j • (1 : Module.End ℂ V)) ^ (Module.finrank ℂ V)) m = 0 := by
  obtain ⟨k, -, hk⟩ := h j
  have h1 : m ∈ (A.x j).genEigenspace (t j) k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
    exact hk
  have h2 := Module.End.genEigenspace_le_genEigenspace_finrank (A.x j) (t j) k h1
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at h2
  exact h2

/-- `(X_b - X_a) * diR` acts as the identity on the generalized weight space. -/
theorem diR_spec (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (a b : Fin n)
    (hab : t a ≠ t b) (m : V) (h : IsGeneralizedWeightVector A t m) :
    S.phi ((S.X b - S.X a) * diR A S t a b) m = m := by
  set δ := t b - t a with hδ
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab.symm
  set d := Module.finrank ℂ V with hd
  set N : R := S.X b - S.X a - δ • (1 : R) with hN
  have e1 : (S.X b - S.X a) * diR A S t a b = 1 - (-δ⁻¹ • N) ^ (2 * d) := by
    have hg := mul_neg_geom_sum (-δ⁻¹ • N) (2 * d)
    rw [← hg]
    have : S.X b - S.X a = δ • (1 - (-δ⁻¹ • N)) := by
      rw [smul_sub, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hδ0, one_smul, hN]
      abel
    rw [this, diR, smul_mul_smul_comm, mul_inv_cancel₀ hδ0, one_smul]
  have hNd : S.phi (N ^ (2 * d)) m = 0 := by
    have h2 : N = (S.X b - t b • (1 : R)) + (-(S.X a - t a • (1 : R))) := by
      rw [hN, hδ, sub_smul]; abel
    have hpa : S.phi ((S.X a - t a • (1 : R)) ^ d) m = 0 := by
      have := gen_iff A t m h a
      simpa [S.hX] using this
    have hpb : S.phi ((S.X b - t b • (1 : R)) ^ d) m = 0 := by
      have := gen_iff A t m h b
      simpa [S.hX] using this
    rw [h2, add_pow, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : d ≤ k
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
      have : (S.X b - t b • (1 : R)) ^ (d + c) * (-(S.X a - t a • (1 : R))) ^ (2 * d - (d + c)) *
          ((2 * d).choose (d + c) : R) =
          ((S.X b - t b • (1 : R)) ^ c * (-(S.X a - t a • (1 : R))) ^ (2 * d - (d + c)) *
          ((2 * d).choose (d + c) : R)) * (S.X b - t b • (1 : R)) ^ d := by ring
      rw [this, map_mul, Module.End.mul_apply, hpb, map_zero]
    · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show d ≤ 2 * d - k by omega)
      rw [hc, neg_pow]
      have : (S.X b - t b • (1 : R)) ^ k * ((-1) ^ (d + c) * (S.X a - t a • (1 : R)) ^ (d + c)) *
          ((2 * d).choose k : R) =
          ((S.X b - t b • (1 : R)) ^ k * (-1) ^ (d + c) * (S.X a - t a • (1 : R)) ^ c *
          ((2 * d).choose k : R)) * (S.X a - t a • (1 : R)) ^ d := by ring
      rw [this, map_mul, Module.End.mul_apply, hpa, map_zero]
  rw [e1, map_sub, map_one, smul_pow, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hNd]
  simp

theorem gen_phi (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (m : V)
    (h : IsGeneralizedWeightVector A t m) (f : R) : IsGeneralizedWeightVector A t (S.phi f m) := by
  intro j
  obtain ⟨k, hk, e⟩ := h j
  refine ⟨k, hk, ?_⟩
  have : (A.x j - t j • (1 : Module.End ℂ V)) ^ k = S.phi ((S.X j - t j • (1 : R)) ^ k) := by
    simp [S.hX]
  rw [this] at e ⊢
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, e, map_zero]

theorem phi_phi (A : AffineAction n q V) (S : XRing A R) (f g : R) (m : V) :
    S.phi f (S.phi g m) = S.phi (f * g) m := by
  rw [map_mul, Module.End.mul_apply]

/-- `b T = T a + h b`. -/
theorem bT (A : AffineAction n q V) (i : Adjacent n) :
    A.x (nextPosition i) * A.t i = A.t i * A.x i.val + (q - q⁻¹) • A.x (nextPosition i) := by
  have h := A.conjugation i
  have h2 := A.quadratic i
  calc A.x (nextPosition i) * A.t i = A.t i * A.x i.val * (A.t i * A.t i) := by
        rw [← h]; simp only [mul_assoc]
    _ = (q - q⁻¹) • (A.t i * A.x i.val * A.t i) + A.t i * A.x i.val := by
        rw [h2, mul_add, mul_one, mul_smul_comm]
    _ = _ := by rw [h, add_comm]

/-- `a T = T b - h b`. -/
theorem aT (A : AffineAction n q V) (i : Adjacent n) :
    A.x i.val * A.t i = A.t i * A.x (nextPosition i) - (q - q⁻¹) • A.x (nextPosition i) := by
  have h := A.conjugation i
  have h2 := A.quadratic i
  have : A.t i * A.x (nextPosition i) =
      (q - q⁻¹) • A.x (nextPosition i) + A.x i.val * A.t i := by
    calc A.t i * A.x (nextPosition i) = (A.t i * A.t i) * (A.x i.val * A.t i) := by
          rw [← h]; simp only [mul_assoc]
      _ = (q - q⁻¹) • (A.t i * A.x i.val * A.t i) + A.x i.val * A.t i := by
          rw [h2, add_mul, one_mul, smul_mul_assoc]; simp only [mul_assoc]
      _ = _ := by rw [h]
  rw [this]; abel

/-- The intertwiner in terms of the commutative ring. -/
theorem tau_apply (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n) (m : V) :
    tauGeneralized A t i m = A.t i m -
      (q - q⁻¹) • S.phi (S.X (nextPosition i) * diR A S t i.val (nextPosition i)) m := by
  rw [map_mul, phi_diR, S.hX]
  rfl

theorem tau_a (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) :
    A.x i.val (tauGeneralized A t i m) = tauGeneralized A t i (A.x (nextPosition i) m) := by
  have hs := diR_spec A S t _ _ hi m h
  have e1 := LinearMap.congr_fun (aT A i) m
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at e1
  rw [tau_apply A S, tau_apply A S, map_sub, map_smul, e1]
  rw [← S.hX, ← S.hX, phi_phi, phi_phi]
  set X := S.X i.val
  set Y := S.X (nextPosition i)
  set u := diR A S t i.val (nextPosition i)
  have e2 : S.phi Y m = S.phi (Y * u * Y - X * (Y * u)) m := by
    have : Y * u * Y - X * (Y * u) = Y * ((Y - X) * u) := by ring
    rw [this, map_mul, Module.End.mul_apply, hs]
  rw [map_sub, LinearMap.sub_apply] at e2
  nth_rewrite 2 [e2]
  rw [smul_sub]
  abel

theorem tau_b (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) :
    A.x (nextPosition i) (tauGeneralized A t i m) = tauGeneralized A t i (A.x i.val m) := by
  have hs := diR_spec A S t _ _ hi m h
  have e1 := LinearMap.congr_fun (bT A i) m
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e1
  rw [tau_apply A S, tau_apply A S, map_sub, map_smul, e1]
  rw [← S.hX, ← S.hX, phi_phi, phi_phi]
  set X := S.X i.val
  set Y := S.X (nextPosition i)
  set u := diR A S t i.val (nextPosition i)
  have e2 : S.phi Y m = S.phi (Y * (Y * u) - Y * u * X) m := by
    have : Y * (Y * u) - Y * u * X = Y * ((Y - X) * u) := by ring
    rw [this, map_mul, Module.End.mul_apply, hs]
  rw [map_sub, LinearMap.sub_apply] at e2
  rw [e2, smul_sub]
  abel

theorem tau_c (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (j : Fin n) (h1 : j ≠ i.val) (h2 : j ≠ nextPosition i) (m : V) :
    A.x j (tauGeneralized A t i m) = tauGeneralized A t i (A.x j m) := by
  have e1 := LinearMap.congr_fun (A.mixed i j h1 h2) m
  simp only [Module.End.mul_apply] at e1
  rw [tau_apply A S, tau_apply A S, map_sub, map_smul, e1]
  rw [← S.hX, phi_phi, phi_phi, mul_comm]

/-- Uniform intertwining relation. -/
theorem tau_x (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) (j : Fin n) :
    A.x j (tauGeneralized A t i m) = tauGeneralized A t i (A.x (simplePerm i j) m) := by
  by_cases h1 : j = i.val
  · subst h1
    rw [simplePerm, Equiv.swap_apply_left]; exact tau_a A S t i hi m h
  by_cases h2 : j = nextPosition i
  · subst h2
    rw [simplePerm, Equiv.swap_apply_right]; exact tau_b A S t i hi m h
  rw [simplePerm, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact tau_c A S t i j h1 h2 m

theorem pw_simple (t : Fin n → ℂ) (i : Adjacent n) (j : Fin n) :
    permuteWeight (simplePerm i) t j = t (simplePerm i j) := by
  simp [permuteWeight, simplePerm]

theorem tau_gen (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) :
    IsGeneralizedWeightVector A (permuteWeight (simplePerm i) t) (tauGeneralized A t i m) := by
  intro j
  obtain ⟨k, hk, e⟩ := h (simplePerm i j)
  refine ⟨k, hk, ?_⟩
  have key : ∀ (k : ℕ) (m : V), IsGeneralizedWeightVector A t m →
      ((A.x j - permuteWeight (simplePerm i) t j • (1 : Module.End ℂ V)) ^ k)
        (tauGeneralized A t i m) = tauGeneralized A t i
          (((A.x (simplePerm i j) - t (simplePerm i j) • (1 : Module.End ℂ V)) ^ k) m) := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]
      have : (A.x j - permuteWeight (simplePerm i) t j • (1 : Module.End ℂ V))
          (tauGeneralized A t i m) = tauGeneralized A t i
          ((A.x (simplePerm i j) - t (simplePerm i j) • (1 : Module.End ℂ V)) m) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, pw_simple, tau_x A S t i hi m hm j]
      rw [this]
      apply ih
      have h2 : (A.x (simplePerm i j) - t (simplePerm i j) • (1 : Module.End ℂ V)) =
          S.phi (S.X (simplePerm i j) - t (simplePerm i j) • (1 : R)) := by simp [S.hX]
      rw [h2]
      exact gen_phi A S t m hm _
  rw [key k m h, e, map_zero]

/-- Transport of the inverse through the intertwiner. -/
theorem tau_di (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) (a b : Fin n)
    (hab : t (simplePerm i a) ≠ t (simplePerm i b)) :
    S.phi (diR A S (permuteWeight (simplePerm i) t) a b) (tauGeneralized A t i m) =
      tauGeneralized A t i (S.phi (diR A S t (simplePerm i a) (simplePerm i b)) m) := by
  set f := diR A S t (simplePerm i a) (simplePerm i b)
  have hf := gen_phi A S t m h f
  have h1 : (S.phi (S.X b - S.X a)) (tauGeneralized A t i (S.phi f m)) = tauGeneralized A t i m := by
    rw [map_sub, LinearMap.sub_apply, S.hX, S.hX, tau_x A S t i hi _ hf, tau_x A S t i hi _ hf,
      ← map_sub, ← LinearMap.sub_apply, ← S.hX, ← S.hX, ← map_sub, phi_phi,
      diR_spec A S t _ _ hab m h]
  rw [← h1, phi_phi, mul_comm]
  apply diR_spec A S _ a b _ _ (tau_gen A S t i hi _ hf)
  rwa [pw_simple, pw_simple]


/-- The fraction `x_b / (x_b - x_a)`. -/
def cc (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (a b : Fin n) : R :=
  S.X b * diR A S t a b

theorem tau_apply' (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (m : V) : tauGeneralized A t i m = A.t i m -
      (q - q⁻¹) • S.phi (cc A S t i.val (nextPosition i)) m := tau_apply A S t i m

theorem tau_cc (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) (a b : Fin n)
    (hab : t (simplePerm i a) ≠ t (simplePerm i b)) :
    S.phi (cc A S (permuteWeight (simplePerm i) t) a b) (tauGeneralized A t i m) =
      tauGeneralized A t i (S.phi (cc A S t (simplePerm i a) (simplePerm i b)) m) := by
  rw [cc, map_mul, Module.End.mul_apply, tau_di A S t i hi m h a b hab, S.hX,
    tau_x A S t i hi _ (gen_phi A S t m h _), ← S.hX, phi_phi, cc]

theorem tau_sq (A : AffineAction n q V) (S : XRing A R) (hq : q ≠ 0) (t : Fin n → ℂ) (i : Adjacent n)
    (hi : t i.val ≠ t (nextPosition i)) (m : V) (h : IsGeneralizedWeightVector A t m) :
    tauGeneralized A (permuteWeight (simplePerm i) t) i (tauGeneralized A t i m) =
        (((q • A.x (nextPosition i) - q⁻¹ • A.x i.val) *
          (q • A.x i.val - q⁻¹ • A.x (nextPosition i))) *
          differenceInverse A t i.val (nextPosition i) *
          differenceInverse A t (nextPosition i) i.val) m := by
  have s1 : simplePerm i i.val = nextPosition i := Equiv.swap_apply_left _ _
  have s2 : simplePerm i (nextPosition i) = i.val := Equiv.swap_apply_right _ _
  have hu := diR_spec A S t _ _ hi m h
  have hv := diR_spec A S t _ _ hi.symm m h
  have e2 : ∀ w : V, A.t i (A.t i w) = (q - q⁻¹) • A.t i w + w := fun w => by
    have := LinearMap.congr_fun (A.quadratic i) w
    simpa using this
  rw [tau_apply' A S (permuteWeight (simplePerm i) t),
    tau_cc A S t i hi m h _ _ (by rw [s1, s2]; exact hi.symm), s1, s2, tau_apply' A S, tau_apply' A S,
    map_sub, map_smul, e2, ← phi_diR A S, ← phi_diR A S, ← S.hX, ← S.hX, phi_phi]
  simp only [cc]
  set X := S.X i.val
  set Y := S.X (nextPosition i)
  set u := diR A S t i.val (nextPosition i)
  set v := diR A S t (nextPosition i) i.val
  have r : (q • S.phi Y - q⁻¹ • S.phi X) * (q • S.phi X - q⁻¹ • S.phi Y) * S.phi u * S.phi v
      = S.phi ((q • Y - q⁻¹ • X) * (q • X - q⁻¹ • Y) * u * v) := by
    simp only [map_mul, map_sub, map_smul]
  rw [r]
  have a1 : S.phi (X * v) m = m - S.phi (Y * u) m := by
    have : X * v = (X - Y) * v - Y * u * ((X - Y) * v) -
        (Y * v * ((Y - X) * u) - Y * v) := by ring
    have k1 : S.phi (Y * v * ((Y - X) * u)) m = S.phi (Y * v) m := by
      rw [← phi_phi, hu]
    have k2 : S.phi (Y * u * ((X - Y) * v)) m = S.phi (Y * u) m := by
      rw [← phi_phi, hv]
    rw [this]
    rw [map_sub, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      k1, k2, hv, sub_self, sub_zero]
  have a2 : S.phi ((q • Y - q⁻¹ • X) * (q • X - q⁻¹ • Y) * u * v) m =
      m + ((q - q⁻¹) * (q - q⁻¹)) • S.phi (Y * u * (X * v)) m := by
    have : (q • Y - q⁻¹ • X) * (q • X - q⁻¹ • Y) * u * v =
        ((q - q⁻¹) * (q - q⁻¹)) • (Y * u * (X * v)) + ((Y - X) * u) * ((X - Y) * v) := by
      simp only [Algebra.smul_def]
      have hQ : algebraMap ℂ R q * algebraMap ℂ R q⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      simp only [map_mul, map_sub]
      linear_combination (-(X^2+Y^2)*u*v + 2 * X * Y * u * v) * hQ
    rw [this, map_add, LinearMap.add_apply, ← phi_phi A S ((Y - X) * u), hv, hu, map_smul,
      LinearMap.smul_apply, add_comm]
  rw [a2, a1, map_sub]
  simp only [smul_sub, smul_smul]
  abel

theorem pw_mul (v w : Equiv.Perm (Fin n)) (t : Fin n → ℂ) :
    permuteWeight (v * w) t = permuteWeight v (permuteWeight w t) := by
  funext j
  simp [permuteWeight, Equiv.Perm.mul_def]

theorem pw_one (t : Fin n → ℂ) : permuteWeight (1 : Equiv.Perm (Fin n)) t = t := rfl

/-- Expansion of a product of two intertwiners. -/
theorem word2 (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (k l : Adjacent n)
    (hk : t k.val ≠ t (nextPosition k)) (m : V) (h : IsGeneralizedWeightVector A t m)
    (hl : t (simplePerm k l.val) ≠ t (simplePerm k (nextPosition l))) :
    tauGeneralized A (permuteWeight (simplePerm k) t) l (tauGeneralized A t k m) =
      A.t l (tauGeneralized A t k m) - (q - q⁻¹) •
        tauGeneralized A t k (S.phi (cc A S t (simplePerm k l.val) (simplePerm k (nextPosition l))) m) := by
  rw [tau_apply' A S (permuteWeight (simplePerm k) t), tau_cc A S t k hk m h _ _ hl]

/-- Expansion of a product of three intertwiners, all fractions moved to the right. -/
theorem word3 (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (k l : Adjacent n)
    (hk : t k.val ≠ t (nextPosition k)) (m : V) (h : IsGeneralizedWeightVector A t m)
    (hl : t (simplePerm k l.val) ≠ t (simplePerm k (nextPosition l)))
    (hr : t (simplePerm k (simplePerm l k.val)) ≠ t (simplePerm k (simplePerm l (nextPosition k))))
    (a p r : R) (ha : cc A S t k.val (nextPosition k) = a)
    (hp : cc A S t (simplePerm k l.val) (simplePerm k (nextPosition l)) = p)
    (hre : cc A S t (simplePerm k (simplePerm l k.val))
      (simplePerm k (simplePerm l (nextPosition k))) = r) :
    tauGeneralized A (permuteWeight (simplePerm l) (permuteWeight (simplePerm k) t)) k
      (tauGeneralized A (permuteWeight (simplePerm k) t) l (tauGeneralized A t k m)) =
      A.t k (A.t l (A.t k m)) - (q - q⁻¹) • A.t k (A.t l (S.phi a m))
        - (q - q⁻¹) • A.t l (A.t k (S.phi r m)) - (q - q⁻¹) • S.phi p m
        + ((q - q⁻¹) * (q - q⁻¹)) • A.t k (S.phi (a * p + p * r - p) m)
        + ((q - q⁻¹) * (q - q⁻¹)) • A.t l (S.phi (a * r) m)
        - ((q - q⁻¹) * (q - q⁻¹) * (q - q⁻¹)) • S.phi (a * p * r) m := by
  have e2 : ∀ w : V, A.t k (A.t k w) = (q - q⁻¹) • A.t k w + w := fun w => by
    have := LinearMap.congr_fun (A.quadratic k) w
    simpa using this
  have hl' : permuteWeight (simplePerm k) t l.val ≠ permuteWeight (simplePerm k) t (nextPosition l) := by
    rwa [pw_simple, pw_simple]
  have hr' : permuteWeight (simplePerm k) t (simplePerm l k.val) ≠
      permuteWeight (simplePerm k) t (simplePerm l (nextPosition k)) := by
    rwa [pw_simple, pw_simple]
  have hg := tau_gen A S t k hk m h
  rw [word2 A S _ l k hl' _ hg hr', tau_cc A S t k hk m h _ _ hr, hre,
    word2 A S t k l hk m h hl, hp, word2 A S t k l hk _ (gen_phi A S t m h r) hl, hp]
  simp only [tau_apply' A S t k, ha, phi_phi, map_sub, map_smul, e2, map_add, LinearMap.add_apply,
    LinearMap.sub_apply]
  rw [show a * (p * r) = a * p * r by ring]
  simp only [smul_sub, smul_add, smul_smul, mul_assoc]
  abel

theorem ybe (A : AffineAction n q V) (S : XRing A R) (t : Fin n → ℂ) (a b c : Fin n)
    (h1 : t a ≠ t b) (h2 : t a ≠ t c) (h3 : t b ≠ t c) (m : V)
    (h : IsGeneralizedWeightVector A t m) :
    S.phi (cc A S t a b * cc A S t a c + cc A S t a c * cc A S t b c - cc A S t a c) m =
      S.phi (cc A S t a b * cc A S t b c) m := by
  have g1 := diR_spec A S t _ _ h1 m h
  have g2 := diR_spec A S t _ _ h2 m h
  have g3 := diR_spec A S t _ _ h3 m h
  simp only [cc]
  set x := S.X a
  set y := S.X b
  set z := S.X c
  set u := diR A S t a b
  set v := diR A S t a c
  set w := diR A S t b c
  have f : ∀ g e : R, S.phi e m = m → S.phi (g * (e - 1)) m = 0 := by
    intro g e he
    rw [← phi_phi, map_sub, LinearMap.sub_apply, he, map_one, Module.End.one_apply, sub_self, map_zero]
  have : y * u * (z * v) + z * v * (z * w) - z * v = y * u * (z * w) +
      (z * v) * ((z - y) * w - 1) + (y * z * u * w) * ((z - x) * v - 1)
      + (- (y * z * u * v)) * ((z - y) * w - 1) + (-(y * z * v * w)) * ((y - x) * u - 1) := by ring
  rw [this]
  simp only [map_add, LinearMap.add_apply]
  rw [f _ _ g1, f _ _ g3, f _ _ g3, f _ _ g2]
  simp

end goalpart

theorem solution
    (n : ℕ) (hn : 0 < n) (q : ℂ) (hq : GenericParameter q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : AffineAction n q V) (t : Fin n → ℂ) (ht : TorusWeight t)
    (i : Adjacent n) (hi : t i.val ≠ t (nextPosition i)) :
    (∀ m, IsGeneralizedWeightVector A t m →
      (A.x (nextPosition i) - A.x i.val)
        (differenceInverse A t i.val (nextPosition i) m) = m ∧
      differenceInverse A t i.val (nextPosition i)
        ((A.x (nextPosition i) - A.x i.val) m) = m ∧
      IsGeneralizedWeightVector A (permuteWeight (simplePerm i) t)
        (tauGeneralized A t i m) ∧
      A.x i.val (tauGeneralized A t i m) =
        tauGeneralized A t i (A.x (nextPosition i) m) ∧
      A.x (nextPosition i) (tauGeneralized A t i m) =
        tauGeneralized A t i (A.x i.val m) ∧
      (∀ j, j ≠ i.val → j ≠ nextPosition i →
        A.x j (tauGeneralized A t i m) = tauGeneralized A t i (A.x j m)) ∧
      tauGeneralized A (permuteWeight (simplePerm i) t) i (tauGeneralized A t i m) =
        (((q • A.x (nextPosition i) - q⁻¹ • A.x i.val) *
          (q • A.x i.val - q⁻¹ • A.x (nextPosition i))) *
          differenceInverse A t i.val (nextPosition i) *
          differenceInverse A t (nextPosition i) i.val) m) ∧
    (∀ j : Adjacent n,
      (i.val.val + 1 < j.val.val ∨ j.val.val + 1 < i.val.val) →
      WordDefined [i, j] t → WordDefined [j, i] t →
      ∀ m, IsGeneralizedWeightVector A t m →
        tauGeneralizedWord A [i, j] t m = tauGeneralizedWord A [j, i] t m) ∧
    (∀ j : Adjacent n, j.val.val = i.val.val + 1 →
      WordDefined [i, j, i] t → WordDefined [j, i, j] t →
      ∀ m, IsGeneralizedWeightVector A t m →
        tauGeneralizedWord A [i, j, i] t m = tauGeneralizedWord A [j, i, j] t m) := by
  obtain ⟨R, _, _, ⟨S⟩⟩ := exists_xring A
  refine ⟨fun m h => ⟨?_, ?_, tau_gen A S t i hi m h, tau_a A S t i hi m h, tau_b A S t i hi m h,
    fun j h1 h2 => tau_c A S t i j h1 h2 m, tau_sq A S hq.1 t i hi m h⟩, ?_, ?_⟩
  · have := diR_spec A S t _ _ hi m h
    rwa [← phi_phi, phi_diR, map_sub, S.hX, S.hX] at this
  · have := diR_spec A S t _ _ hi m h
    rwa [mul_comm, ← phi_phi, phi_diR, map_sub, S.hX, S.hX] at this
  · intro j hij w1 w2 m h
    have hj : t j.val ≠ t (nextPosition j) := by
      have := w1.2.1
      simpa [wordPerm, pw_one] using this
    have a1 : i.val ≠ j.val := fun e => by have := congrArg Fin.val e; omega
    have a2 : i.val ≠ nextPosition j := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    have a3 : nextPosition i ≠ j.val := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    have a4 : nextPosition i ≠ nextPosition j := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    have s1 : simplePerm j i.val = i.val := Equiv.swap_apply_of_ne_of_ne a1 a2
    have s2 : simplePerm j (nextPosition i) = nextPosition i := Equiv.swap_apply_of_ne_of_ne a3 a4
    have s3 : simplePerm i j.val = j.val := Equiv.swap_apply_of_ne_of_ne a1.symm a3.symm
    have s4 : simplePerm i (nextPosition j) = nextPosition j :=
      Equiv.swap_apply_of_ne_of_ne a2.symm a4.symm
    have e : A.t i (A.t j m) = A.t j (A.t i m) := LinearMap.congr_fun (A.distant i j hij) m
    simp only [tauGeneralizedWord, wordPerm, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pw_one, Module.End.mul_apply]
    rw [word2 A S t j i hj m h (by rw [s1, s2]; exact hi),
      word2 A S t i j hi m h (by rw [s3, s4]; exact hj), s1, s2, s3, s4]
    simp only [tau_apply' A S t, phi_phi, map_sub, map_smul, e, smul_sub]
    rw [mul_comm (cc A S t j.val (nextPosition j))]
    abel
  · intro j hij w1 w2 m h
    have n1 : nextPosition i = j.val := Fin.ext hij.symm
    have a1 : i.val ≠ j.val := fun e => by have := congrArg Fin.val e; omega
    have a2 : i.val ≠ nextPosition j := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    have a3 : nextPosition j ≠ j.val := fun e => by
      have := congrArg Fin.val e; simp only [nextPosition] at this; omega
    have s1 : simplePerm i i.val = j.val := by rw [simplePerm, n1, Equiv.swap_apply_left]
    have s2 : simplePerm i j.val = i.val := by rw [simplePerm, n1, Equiv.swap_apply_right]
    have s3 : simplePerm i (nextPosition j) = nextPosition j := by
      rw [simplePerm, n1, Equiv.swap_apply_of_ne_of_ne a2.symm a3]
    have s4 : simplePerm j j.val = nextPosition j := by rw [simplePerm, Equiv.swap_apply_left]
    have s5 : simplePerm j (nextPosition j) = j.val := by rw [simplePerm, Equiv.swap_apply_right]
    have s6 : simplePerm j i.val = i.val := by
      rw [simplePerm, Equiv.swap_apply_of_ne_of_ne a1 a2]
    have h12 : t i.val ≠ t j.val := by rw [← n1]; exact hi
    have h23 : t j.val ≠ t (nextPosition j) := by
      have := w2.2.2.1
      simpa [wordPerm, pw_one] using this
    have h13 : t i.val ≠ t (nextPosition j) := by
      have := w1.2.1
      simp only [wordPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        pw_simple, s2, s3] at this
      exact this
    have e : A.t i (A.t j (A.t i m)) = A.t j (A.t i (A.t j m)) :=
      LinearMap.congr_fun (A.braid i j hij) m
    have y := ybe A S t _ _ _ h12 h13 h23 m h
    simp only [tauGeneralizedWord, wordPerm, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pw_one, pw_mul, Module.End.mul_apply, Module.End.one_apply]
    rw [word3 A S t i j hi m h (by rw [s2, s3]; exact h13) (by rw [s6, n1, s4, s1, s3]; exact h23)
      (cc A S t i.val j.val) (cc A S t i.val (nextPosition j)) (cc A S t j.val (nextPosition j))
      (by rw [n1]) (by rw [s2, s3]) (by rw [s6, n1, s4, s1, s3]),
      word3 A S t j i h23 m h (by rw [s6, n1, s4]; exact h13) (by rw [s2, s3, s6, s5]; exact h12)
      (cc A S t j.val (nextPosition j)) (cc A S t i.val (nextPosition j)) (cc A S t i.val j.val)
      rfl (by rw [s6, n1, s4]) (by rw [s2, s3, s6, s5]), y,
      show cc A S t j.val (nextPosition j) * cc A S t i.val (nextPosition j) +
        cc A S t i.val (nextPosition j) * cc A S t i.val j.val - cc A S t i.val (nextPosition j) =
        cc A S t i.val j.val * cc A S t i.val (nextPosition j) +
        cc A S t i.val (nextPosition j) * cc A S t j.val (nextPosition j)
          - cc A S t i.val (nextPosition j) by ring, y, e,
      mul_comm (cc A S t j.val (nextPosition j)) (cc A S t i.val j.val),
      show cc A S t j.val (nextPosition j) * cc A S t i.val (nextPosition j) * cc A S t i.val j.val
        = cc A S t i.val j.val * cc A S t i.val (nextPosition j) * cc A S t j.val (nextPosition j)
        by ring]
    abel
