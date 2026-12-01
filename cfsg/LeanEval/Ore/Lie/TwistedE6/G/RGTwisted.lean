module

public import LeanEval.Ore.Lie.TwistedE6.G.RGAbs
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePGen

/-!
# ²E₆: relative Gauss–Lang assembly for an arbitrary removed relative node `i`

`RadN k θ i 1` / `NegRadN k θ i 1` are the radical and opposite radical of the maximal parabolic with
Levi `LeviN k θ i hθ`; the Levi normalises both (`radFilt_N`).  Hence the abstract theorems of
`RGAbs.lean` apply to `fixedGroup k θ`:
* `rg_mem_commutatorSet`: `g ~ v₋ ℓ v₊` with `ℓ = c d`, `d = n c⁻¹ n⁻¹`, `c`/`d` fpf on the
  opposite radical / radical ⇒ commutator;
* `rg_coset_mem_commutatorSet`: the same from `ℓ = vl · t · ul` and a *coset datum* for `t`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem leviN_le_normalizer_rad (i : Fin (Tag.rank .F4)) :
    LeviN k θ i hθ ≤ Subgroup.normalizer (RadN k θ i 1 : Set (fixedGroup k θ)) := by
  obtain ⟨⟨h, hF⟩, -⟩ := radFilt_N hθ i
  have := h.norm 1 le_rfl
  rwa [hF 1] at this

theorem leviN_le_normalizer_negRad (i : Fin (Tag.rank .F4)) :
    LeviN k θ i hθ ≤ Subgroup.normalizer (NegRadN k θ i 1 : Set (fixedGroup k θ)) := by
  obtain ⟨-, ⟨h, hF⟩⟩ := radFilt_N hθ i
  have := h.norm 1 le_rfl
  rwa [hF 1] at this

/-- **Twisted RG.** -/
theorem rg_mem_commutatorSet (i : Fin (Tag.rank .F4)) (g : fixedGroup k θ)
    (hgauss : ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ i 1, ∃ ℓ ∈ LeviN k θ i hθ,
      ∃ y ∈ RadN k θ i 1, kk * g * kk⁻¹ = x * ℓ * y)
    (hLevi : ∀ ℓ ∈ LeviN k θ i hθ, ∃ c ∈ LeviN k θ i hθ, ∃ d ∈ LeviN k θ i hθ,
      ∃ n : fixedGroup k θ, ℓ = c * d ∧ d = n * c⁻¹ * n⁻¹ ∧
      (∀ z ∈ NegRadN k θ i 1, c * z = z * c → z = 1) ∧
      (∀ z ∈ RadN k θ i 1, d * z = z * d → z = 1)) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, x, hx, ℓ, hℓ, y, hy, hg⟩ := hgauss
  obtain ⟨c, hc, d, hd, n, hcd, hdn, hcf, hdf⟩ := hLevi ℓ hℓ
  exact rg_of_levi_factor (RadN k θ i 1) (NegRadN k θ i 1) (LeviN k θ i hθ)
    (leviN_le_normalizer_rad hθ i) (leviN_le_normalizer_negRad hθ i) g kk x y ℓ c d n hx hy hg hcd
    hc hd hdn hcf hdf

/-- **Twisted RG with a coset datum for the torus part.**  `G1 ≤ LeviN` is the semisimple part of the
Levi (it contains the unipotent parts `vl`, `ul` of `ℓ = vl · t · ul`). -/
theorem rg_coset_mem_commutatorSet (i : Fin (Tag.rank .F4)) (G1 : Subgroup (fixedGroup k θ))
    (Tset : Set (fixedGroup k θ))
    (hG1 : G1 ≤ LeviN k θ i hθ) (g : fixedGroup k θ)
    (hgauss : ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ i 1, ∃ vl ∈ G1, ∃ t ∈ Tset,
      ∃ ul ∈ G1, ∃ y ∈ RadN k θ i 1, kk * g * kk⁻¹ = x * (vl * t * ul) * y)
    (hdatum : ∀ t ∈ Tset, ∃ (a b S D ω : fixedGroup k θ) (ε : ℤ),
      a ∈ LeviN k θ i hθ ∧ b ∈ LeviN k θ i hθ ∧
      (∀ w ∈ LeviN k θ i hθ, a * w = w * a) ∧ (∀ w ∈ LeviN k θ i hθ, b * w = w * b) ∧
      S ∈ G1 ∧ D ∈ G1 ∧ t = a * b * D ∧
      (∀ z ∈ NegRadN k θ i 1, (a * S) * z = z * (a * S) → z = 1) ∧
      (∀ z ∈ RadN k θ i 1, (b * S ^ ε) * z = z * (b * S ^ ε) → z = 1) ∧
      ω * (a * S)⁻¹ * ω⁻¹ = b * S ^ ε ∧
      ∀ A ∈ G1, ∃ P ∈ G1, ∃ Q ∈ G1, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹)) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, x, hx, vl, hvl, t, htT, ul, hul, y, hy, hg⟩ := hgauss
  obtain ⟨a, b, S, D, ω, ε, haL, hbL, hac, hbc, hS, hD, hteq, hfC, hfE, hω, hcov⟩ := hdatum t htT
  exact rg_coset_abs (RadN k θ i 1) (NegRadN k θ i 1) (LeviN k θ i hθ) G1 hG1
    (leviN_le_normalizer_rad hθ i) (leviN_le_normalizer_negRad hθ i) g kk x y vl ul t a b ω S D ε
    hx hy hvl hul hg haL hbL hac hbc hS hD hteq hfC hfE hω hcov

/-- **Twisted RG, class-product form (no centrality, any coset of the semisimple part).**
For each Levi element `ℓ` one supplies classes `c`, `e` (related by `ω`, fpf on the opposite radical
resp. radical) with `ℓ ∈ Cl_L(c) · Cl_L(e)`. -/
theorem rg_class_mem_commutatorSet (i : Fin (Tag.rank .F4)) (g : fixedGroup k θ)
    (hgauss : ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ i 1, ∃ ℓ ∈ LeviN k θ i hθ,
      ∃ y ∈ RadN k θ i 1, kk * g * kk⁻¹ = x * ℓ * y)
    (hcls : ∀ ℓ ∈ LeviN k θ i hθ, ∃ c ∈ LeviN k θ i hθ, ∃ e ∈ LeviN k θ i hθ, ∃ ω : fixedGroup k θ,
      ∃ P ∈ LeviN k θ i hθ, ∃ Q ∈ LeviN k θ i hθ,
      ℓ = P * c * P⁻¹ * (Q * e * Q⁻¹) ∧ ω * c⁻¹ * ω⁻¹ = e ∧
      (∀ z ∈ NegRadN k θ i 1, c * z = z * c → z = 1) ∧
      (∀ z ∈ RadN k θ i 1, e * z = z * e → z = 1)) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  refine rg_mem_commutatorSet hθ i g hgauss fun ℓ hℓ => ?_
  obtain ⟨c, hc, e, he, ω, P, hP, Q, hQ, hl, hω, hfc, hfe⟩ := hcls ℓ hℓ
  obtain ⟨c₀, hc₀, d₀, hd₀, n, h1, h2, h3, h4⟩ := levi_factor_of_class_product (RadN k θ i 1)
    (NegRadN k θ i 1) (LeviN k θ i hθ) (leviN_le_normalizer_rad hθ i)
    (leviN_le_normalizer_negRad hθ i) ℓ c e ω P Q hc he hP hQ hl hω hfc hfe
  exact ⟨c₀, hc₀, d₀, hd₀, n, h1, h2, h3, h4⟩

end CFSG.LeanEval.Ore.TwistedE6Core
