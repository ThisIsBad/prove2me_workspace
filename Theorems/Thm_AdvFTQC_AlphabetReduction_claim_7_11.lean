import Mathlib
import Definitions.Def_AdvFTQC_AlphabetReduction_SmoothMending

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Claim 7.11** (in the proof of Lemma 7.9, Item 2; arXiv:2608.16857v2, p. 95).
Setting of the proof of Lemma 7.9, Item 2 (pp. 92-94), with the hypotheses of Lemma 7.9 and
Definition 7.6: `D = (C(q, u, n, k, K), Enc, ·)` with `C(q, u, n, k, K) = C₀|_K`, `|K| = κ`,
`G = CF_{Z,f}` on `b̄` qudits, `B_in ⊆ [b̄]`, `x_min` satisfying (54)-(55). After the reduction of the
proof, `σ = P ∘ Enc^{⊔b̄} ⊗ I_ℓ(ρ)` is a Pauli `E'_in ⊔ [ℓ]`-deviation, with `P` a Pauli superoperator on
the code qudits `N₀^{⊔b̄}` (identity on the external system, as in the proof's `σ'_{x,x'} = ρ'_{x,x'}`)
whose support is `⊔_b E_{in,b}`-avoiding (`E_{in,b} = 2^{[n]^u}|_{≥λ_max}` for `b ∈ B_in`, `∅`
otherwise), and the postselection of the `CF_{Z,F}` gate is a product `ζ = ζ_1 ⊗ ⋯ ⊗ ζ_{b̄}`.
Let `f : F_{q'}^{b̄} → F_{q'}^{b̄}`, `Enc₀ : F_q^K → C_Z` linear with `Enc₀(x) ∈ Enc(x)`, `F` the
function (56), and `ζ̄`, `L̄` as in Claim 7.10 (they satisfy its conclusion). Writing `ζ̄` also for
`ϕ^{⊔b̄}(ζ̄) ∈ C^{F_{q'}^{b̄}}` and `Enc₀` for the isometry `|x⟩⟨x'| ↦ |Enc₀(x)⟩⟨Enc₀(x')|`,
`CF^ζ_{Z,F} ⊗ I_ℓ(σ) ∝ ((Enc₀)^{⊔b̄} ∘ Ō[ζ̄] ∘ L̄) ⊗ I_ℓ(ρ)` with
`Ō[ζ̄] = (ϕ^{-1}_{q,q'})^{⊔b̄} ∘ CF^{ζ̄}_{Z,f} ∘ ϕ^{⊔b̄}_{q,q'}`. -/
theorem claim_7_11 (η : ℝ) (hη : 0 < η) (hfill : HasFillingBound η)
    {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
    [Algebra F F'] (u n : ℕ) (hu : 4 ≤ u) (hn : 8 ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀) (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i)
    (hF : Fintype.card F = q₀ ^ ∏ i, n' i) (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ)
    (hκ : (κ : ℝ) ≤ (((n / 8 : ℕ) : ℝ) ^ u) ^ ((1 : ℝ) / 3) / 4)
    (𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin (n / 8)) Empty)) (hsuit : IsSuitableFT 𝒞 (dPar n))
    (K₀' : Type) [Fintype K₀'] [DecidableEq K₀']
    (C₀ : EncodedCode F (Fin u → Fin n) (Fin u → Fin (n / 8)) K₀') (hC₀ : InFam 𝒞 id C₀)
    (K : Finset (Fin u → Fin (n / 8))) (hK : K.card = κ) (φ : (↥K → F) ≃ₗ[F] F')
    (b : ℕ) (Bin : Finset (Fin b))
    (xmin : ((Fin u → Fin n) → F) → (↥K → F)) (hxmin : IsXmin (restrictCode C₀ K) xmin)
    (ℓ : ℕ) (ρ : AdvFTQC.Gadgets.Op F ((Σ _ : Fin b, ↥K) ⊕ Fin ℓ))
    (P : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, Fin u → Fin n) (Σ _ : Fin b, Fin u → Fin n)) (hP : AdvFTQC.Gadgets.IsPauliSup P)
    (hPa : IsAvoiding (blockBad b Bin fun _ => lamMax u n) (AdvFTQC.Gadgets.supSupp P))
    (ζs : Fin b → ((Fin u → Fin n) → F) → ℂ)
    (f : (Fin b → F') → (Fin b → F')) (Enc0 : (↥K → F) →ₗ[F] ((Fin u → Fin n) → F))
    (hEnc0 : IsEnc0 (restrictCode C₀ K) Enc0)
    (ζb : ((Σ _ : Fin b, ↥K) → F) → ℂ) (Lb : AdvFTQC.Gadgets.SupOp F (Σ _ : Fin b, ↥K) (Σ _ : Fin b, ↥K))
    (hLb : AdvFTQC.Gadgets.IsPauliSup Lb) (hLbsupp : AdvFTQC.Gadgets.supSupp Lb ⊆ Finset.univ.filter (fun p => p.1 ∉ Bin))
    (h710 : ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (cfZMap (xminPow b xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (cfZMap id ζb ∘ₗ Lb) (Fin ℓ) ρ) :
    ∃ c : ℂ, AdvFTQC.Gadgets.tensorId (AdvFTQC.ErrorCorrection.cfZOn (cfMap b Enc0 φ f xmin) (fun y => ∏ i, ζs i (fun v => y ⟨i, v⟩))) (Fin ℓ) (AdvFTQC.Gadgets.tensorId P (Fin ℓ) ((simCodePow C₀ K b 0).encodeExt (Fin ℓ) ρ 1)) =
      c • AdvFTQC.Gadgets.tensorId (basisMapSup (enc0Pow b Enc0) ∘ₗ
        cfLogical φ b f (fun w => ζb ((phiLabels (Fin b) φ).symm w)) ∘ₗ Lb) (Fin ℓ) ρ := by sorry

end AdvFTQC.AlphabetReduction

