import Mathlib
import Definitions.Def_CascadeCC_CCPolicy

namespace CascadeCC

variable {J : ℕ}

/-- The deterministic revenue-to-go R^D_tj(σ_j, z) of (EC.20), from product `j` over `n` remaining periods
with arrival rates `σ` and inventories `z` (Najafi, Duenyas, Jasin, Uichanco, Multi-product Dynamic Pricing with Limited Inventories under a Cascade Click Model, SSRN abstract_id=3362921, §EC.4, p.ec4):
the supremum over rates α ∈ [0, u]^n with ∑_t σ_t α_t ≤ z_j of
∑_t σ_t r_j(α_t) + R^D_{t,j+1}(σ ζ_j − ζ_j σ ∘ α, z − (∑_t σ_t α_t) e_j), and 0 past the last product.

**Formalization Note** With n = T − t + 1 the period `t` disappears. The product index `j` is a natural
number, 0-based, and the recursion runs on `J - j`. W_j(σ) of (EC.28), p.ec7, is `Rev M T j σ y`. The
paper's `max` is a real `sSup` here, nonempty and bounded above on σ, z ≥ 0
(`Solutions/verification/CascadeCC_Bounds.lean`). -/
noncomputable def Rev (M : Instance J) (n j : ℕ) (σ : Fin n → ℝ) (z : Fin J → ℝ) : ℝ :=
  if h : j < J then
    sSup ((fun α : Fin n → ℝ =>
        ∑ t, σ t * M.r ⟨j, h⟩ (α t) +
          Rev M n (j + 1) (fun t => σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t)
            (Function.update z ⟨j, h⟩ (z ⟨j, h⟩ - ∑ t, σ t * α t))) ''
      {α | (∀ t, α t ∈ Set.Icc 0 M.u) ∧ ∑ t, σ t * α t ≤ z ⟨j, h⟩})
  else 0
termination_by J - j
decreasing_by omega

/-- The row `j` of the matrix −A⁻¹M⁻¹ of (15), summed: ∑_{i<j} ∏_{i≤m<j} ζ_m. -/
noncomputable def qRow (M : Instance J) (j : Fin J) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin J => i < j),
    ∏ m ∈ Finset.univ.filter (fun m : Fin J => i ≤ m ∧ m < j), M.zeta m

/-- The constant Q = ‖−A⁻¹M⁻¹‖_∞ (SSRN abstract_id=3362921, p.ec10).

**Formalization Note** From (15), p.24, the inverse is explicit, A⁻¹_ij = ∏_{k=j+1}^i ζ_k for j ≤ i, and
−M⁻¹ = diag(ζ_j), so the row sums of the norm are `qRow`, with the indices shifted so that the row of
σ_{j} is `j`. The supremum is over the finite type `Fin J`, and is 0 when J = 0 or J = 1. -/
noncomputable def Q (M : Instance J) : ℝ := ⨆ j : Fin J, qRow M j

/-- The arrival deviation δ^σ_tj = σ̂_tj − σ^D_j (SSRN abstract_id=3362921, p.25) at correction `δ`. -/
noncomputable def arrivalDev (M : Instance J) (a δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  hatArrival M (hatPurchase M a δ) j - arrival M a j

/-- The rate deviation ϵ_tj = α̂_tj − a_j (SSRN abstract_id=3362921, p.ec12) at correction `δ`. -/
noncomputable def rateDev (M : Instance J) (a δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  hatRate M a δ j - a j

/-- `φ` is an admissible threshold for `a`: 0 < φ, φ ≤ v^D_j, Q φ ≤ σ^D_j, and (1 + Q) φ ≤ σ^D_j (u − a_j).

**Formalization Note** This replaces (EC.32)–(EC.35), p.ec10 (SSRN abstract_id=3362921), which cannot stand as
printed: (EC.34) forces φ = 0 when σ^D_1 = λ = 1, Q⁻¹ is undefined at J = 1, and (EC.35) proves α̂ < 1, not
α̂ ≤ u. (EC.32) is not needed, because the inventory is handled by the exact formula of `lemma_EC2`. The condition
Q φ ≤ σ^D_j is the counterpart of (EC.34); it follows from the last one when 0 ≤ a_j, and is kept as the page has it. The
multiplicative forms stay meaningful at Q = 0. -/
def IsAdmissible (M : Instance J) (a : Fin J → ℝ) (φ : ℝ) : Prop :=
  0 < φ ∧ (∀ j, φ ≤ purchase M a j) ∧ (∀ j, Q M * φ ≤ arrival M a j) ∧
    ∀ j, (1 + Q M) * φ ≤ arrival M a j * (M.u - a j)

/-- The correction δ^v_{s+1} on a path `ω`: its value at the beginning of the period with `s` earlier
periods (1-based period t = s + 1). -/
noncomputable def delta (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (ω : Fin N → Option (Fin J)) (s : ℕ) : Fin J → ℝ :=
  (ccState M N Y a (pathPrefix ω s)).corr

/-- The expectation under the law of the Cascade Correction policy. -/
noncomputable def ccExpect (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ)
    (f : (Fin N → Option (Fin J)) → ℝ) : ℝ :=
  pathExpect (outcomeProb M) (ccPolicy M N Y a) f

open scoped Classical in
/-- The stopping time τ^k, the 1-based first period t ≤ N with ‖δ^v_t‖_∞ ≥ φ̂, and N if there is none
(SSRN abstract_id=3362921, Step 2, p.ec11).

**Formalization Note** The witness `s` is t − 1, so `tau` is 1-based, as in the paper. -/
noncomputable def tau (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (ω : Fin N → Option (Fin J)) : ℕ :=
  if h : ∃ s, s < N ∧ φ ≤ ‖delta M N Y a ω s‖ then Nat.find h + 1 else N

open scoped Classical in
/-- The sum of `g s` over the periods before τ: ∑_{t=1}^{τ−1}, with the 1-based period t = s + 1. -/
noncomputable def sumBeforeTau (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (ω : Fin N → Option (Fin J)) (g : Fin N → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin N => s.1 + 1 < tau M N Y a φ ω), g s

/-- The realized revenue R^{k,CC}(1, τ − 1) of the Cascade Correction policy in the periods before τ
(SSRN abstract_id=3362921, Step 3, p.ec11). -/
noncomputable def stoppedRevenue (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ)
    (ω : Fin N → Option (Fin J)) : ℝ :=
  sumBeforeTau M N Y a φ ω fun s =>
    periodRevenue M (ccPolicy M N Y a (pathPrefix ω s)) (ω s)

/-- The term Φ₁ = E[∑_{t<τ} ∑_j σ^D_j r_j(a_j + ϵ_tj)] (SSRN abstract_id=3362921, p.ec12). -/
noncomputable def Phi1 (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ) : ℝ :=
  ccExpect M N Y a fun ω => sumBeforeTau M N Y a φ ω fun s =>
    ∑ j, arrival M a j * M.r j (a j + rateDev M a (delta M N Y a ω s) j)

/-- The term Φ₂ = E[∑_{t<τ} ∑_j δ^σ_tj r_j(a_j + ϵ_tj)] (SSRN abstract_id=3362921, p.ec12). -/
noncomputable def Phi2 (M : Instance J) (N : ℕ) (Y : Fin J → ℕ) (a : Fin J → ℝ) (φ : ℝ) : ℝ :=
  ccExpect M N Y a fun ω => sumBeforeTau M N Y a φ ω fun s =>
    ∑ j, arrivalDev M a (delta M N Y a ω s) j *
      M.r j (a j + rateDev M a (delta M N Y a ω s) j)

end CascadeCC
