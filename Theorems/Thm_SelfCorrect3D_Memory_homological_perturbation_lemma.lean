import Mathlib
import Definitions.Def_SelfCorrect3D_Memory_hplSigma

namespace SelfCorrect3D.Memory

/-- **Homological perturbation lemma.** Balasubramanian, Davydova, Lin, *A passive self-correcting quantum memory in three dimensions*, arXiv:2605.10943, Appendix A,
pp. 94–95, eqs. (244)–(247) (also §2.3.1, eqs. (30)–(33), pp. 14–15).

Let `(C, d)`, `(H, d_H)` be complexes (`d² = 0`, `d_H² = 0`) over `𝔽₂`, `i : H → C`, `p : C → H`
chain maps and `h : C → C` with (1) `pi = id_H`, (2) `ip = id_C + hd + dh`, (3) `hi = 0`,
(4) `ph = 0`, (5) `h² = 0`. Let `δ` be a perturbation with `(d + δ)² = 0` and `(hδ)^N = 0`. With
`Σ = Σ_k (δh)^k δ`, `d′_H = d_H + pΣi`, `i′ = i + hΣi`, `p′ = p + pΣh`, `h′ = h + hΣh`:
`(d′_H)² = 0`, `i′`, `p′` are chain maps between `(H, d′_H)` and `(C, d + δ)`, and conditions
(1)–(5) hold for `(i′, p′, h′, d + δ)`.

**Formalization Note.** Ungraded: `C`, `H` are `𝔽₂`-modules and all maps are linear
endomorphisms/maps; the identities do not use the grading, and over `𝔽₂` there are no signs. The
smallness condition is the nilpotence `(hδ)^N = 0` of eq. (33), under which `hplSigma δ h N` is the
whole series (246). -/
theorem homological_perturbation_lemma {C H : Type} [AddCommGroup C] [Module (ZMod 2) C]
    [AddCommGroup H] [Module (ZMod 2) H]
    (d δ h : C →ₗ[ZMod 2] C) (dH : H →ₗ[ZMod 2] H) (i : H →ₗ[ZMod 2] C) (p : C →ₗ[ZMod 2] H)
    (N : ℕ)
    (hd : d ∘ₗ d = 0) (hdH : dH ∘ₗ dH = 0)
    (hi_chain : d ∘ₗ i = i ∘ₗ dH) (hp_chain : dH ∘ₗ p = p ∘ₗ d)
    (h1 : p ∘ₗ i = LinearMap.id) (h2 : i ∘ₗ p = LinearMap.id + h ∘ₗ d + d ∘ₗ h)
    (h3 : h ∘ₗ i = 0) (h4 : p ∘ₗ h = 0) (h5 : h ∘ₗ h = 0)
    (hpert : (d + δ) ∘ₗ (d + δ) = 0) (hsmall : (h ∘ₗ δ) ^ N = 0) :
    let S := hplSigma δ h N
    let dH' := dH + p ∘ₗ S ∘ₗ i
    let i' := i + h ∘ₗ S ∘ₗ i
    let p' := p + p ∘ₗ S ∘ₗ h
    let h' := h + h ∘ₗ S ∘ₗ h
    dH' ∘ₗ dH' = 0 ∧ (d + δ) ∘ₗ i' = i' ∘ₗ dH' ∧ dH' ∘ₗ p' = p' ∘ₗ (d + δ) ∧
      p' ∘ₗ i' = LinearMap.id ∧ i' ∘ₗ p' = LinearMap.id + h' ∘ₗ (d + δ) + (d + δ) ∘ₗ h' ∧
      h' ∘ₗ i' = 0 ∧ p' ∘ₗ h' = 0 ∧ h' ∘ₗ h' = 0 := by sorry

end SelfCorrect3D.Memory

