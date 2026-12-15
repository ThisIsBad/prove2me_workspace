import Mathlib
import Definitions.Def_SSNonExt_scheme

namespace SSNonExt

/-- The support `Ω_T = {Cᵢ : i ∈ T} ∪ {Lᵢ, Rᵢ : i ∉ T}` of display (2), p.6.
D. Aggarwal, *Secret Sharing Despite Non-Extractable Randomness*, arXiv:2610.20173 (version of
2026-11-03, sha256 438a7f71…), §3, display (2), p.6. `Tᶜ` is `V \ T`. -/
noncomputable def Omega {b : ℕ} (T : Finset (V b)) : Finset (Key b) :=
  (T.image fun i => ((Branch.C, i) : Key b)) ∪ (Tᶜ.image fun i => ((Branch.L, i) : Key b)) ∪
    (Tᶜ.image fun i => ((Branch.R, i) : Key b))

/-- `Ω_T` is nonempty: it contains `C₀` if `0 ∈ T` and `L₀` otherwise. -/
theorem Omega_nonempty {b : ℕ} (T : Finset (V b)) : (Omega T).Nonempty := by
  by_cases h : (0 : V b) ∈ T
  · exact ⟨(Branch.C, 0), by simp [Omega, h]⟩
  · exact ⟨(Branch.L, 0), by simp [Omega, h]⟩

/-- The source `P_T = U_{Ω_T}`, uniform on `Ω_T` (display (2), p.6). -/
noncomputable def srcP {b : ℕ} (T : Finset (V b)) : PMF (Key b) :=
  PMF.uniformOfFinset (Omega T) (Omega_nonempty T)

/-- The source class `𝒮_b = {P_T : T ⊆ V}` on the key set `𝒦 = {L, R, C} × V` (§3, p.6). It does
not depend on `α`, on the message, or on any extractor. -/
def srcClass (b : ℕ) : Set (PMF (Key b)) :=
  Set.range (srcP (b := b))

/-- The set `V ∪ {ī : i ∉ T}` of display (3), p.6 (Lemma 3.2): all untagged values and the tagged
values `ī` with `i ∉ T`. -/
noncomputable def shareSupport {b : ℕ} (T : Finset (V b)) : Finset (Share b) :=
  (Finset.univ.image fun x => ((false, x) : Share b)) ∪ (Tᶜ.image fun i => ((true, i) : Share b))

/-- The set (3) is nonempty (it contains the untagged `0`). -/
theorem shareSupport_nonempty {b : ℕ} (T : Finset (V b)) : (shareSupport T).Nonempty :=
  ⟨(false, 0), by simp [shareSupport]⟩

end SSNonExt
