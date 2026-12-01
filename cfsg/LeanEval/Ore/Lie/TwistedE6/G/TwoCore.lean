module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoInputs

/-!
# ²E₆(2): the core assembly — `z⁻¹ g` is a commutator for some central `z`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal CFSG.ClassicalInvolution.ModelFacts
  CFSG.LeanEval.Ore

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
theorem two_core (hk : Nat.card k = 2 ^ 2) (hFr : ∀ c, θ c = c ^ 2) (g : fixedGroup k θ)
    (hg : g ∉ Subgroup.center (fixedGroup k θ)) :
    ∃ z ∈ Subgroup.center (fixedGroup k θ), z⁻¹ * g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, x, hx, vl, hvl, t, ht, ul, hul, y, hy, he⟩ := two_step1 hθ hk hFr g hg
  obtain ⟨z, hz, D, hD, rfl⟩ := t2_centre_split hθ hk hFr t ht
  obtain ⟨f, R, hf, hR, -, -, hRf, hfc, hfe, hcov⟩ := two_fcover (θ := θ) hk hFr
  have hzc : ∀ w : fixedGroup k θ, z * w = w * z := fun w =>
    (Subgroup.mem_center_iff.1 hz w).symm
  have hzi : ∀ w : fixedGroup k θ, z⁻¹ * w = w * z⁻¹ := fun w =>
    (Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ hz) w).symm
  refine ⟨z, hz, ?_⟩
  have hDG := (Subgroup.mem_inf.1 hD).1
  set ℓ : fixedGroup k θ := vl * D * ul with hℓ
  have hℓG : ℓ ∈ G1two k θ := mul_mem (mul_mem hvl hDG) hul
  have e1 : vl * (z * D) * ul = z * ℓ := by
    calc vl * (z * D) * ul = (vl * z) * D * ul := by group
      _ = (z * vl) * D * ul := by rw [← hzc vl]
      _ = z * ℓ := by rw [hℓ]; group
  have e2 : x * (z * ℓ) * y = z * (x * ℓ * y) := by
    calc x * (z * ℓ) * y = (x * z) * ℓ * y := by group
      _ = (z * x) * ℓ * y := by rw [← hzc x]
      _ = z * (x * ℓ * y) := by group
  have hgauss : kk * (z⁻¹ * g) * kk⁻¹ = x * ℓ * y := by
    have : kk * (z⁻¹ * g) * kk⁻¹ = z⁻¹ * (kk * g * kk⁻¹) := by
      calc kk * (z⁻¹ * g) * kk⁻¹ = (kk * z⁻¹) * g * kk⁻¹ := by group
        _ = (z⁻¹ * kk) * g * kk⁻¹ := by rw [← hzi kk]
        _ = z⁻¹ * (kk * g * kk⁻¹) := by group
    rw [this, he, e1, e2]; group
  obtain ⟨P, hP, Q, hQ, hl⟩ := hcov ℓ hℓG
  have hL := G1two_le_leviN hθ (k := k) (θ := θ)
  obtain ⟨c₀, hc₀, d₀, hd₀, n, h1, h2, h3, h4⟩ := levi_factor_of_class_product
    (RadN k θ (nf 3) 1) (NegRadN k θ (nf 3) 1) (LeviN k θ (nf 3) hθ)
    (leviN_le_normalizer_rad hθ (nf 3)) (leviN_le_normalizer_negRad hθ (nf 3))
    ℓ f f R P Q (hL hf) (hL hf) (hL hP) (hL hQ) hl hRf hfc hfe
  exact rg_of_levi_factor (RadN k θ (nf 3) 1) (NegRadN k θ (nf 3) 1) (LeviN k θ (nf 3) hθ)
    (leviN_le_normalizer_rad hθ (nf 3)) (leviN_le_normalizer_negRad hθ (nf 3))
    (z⁻¹ * g) kk x y ℓ c₀ d₀ n hx hy hgauss h1 hc₀ hd₀ h2 h3 h4

end CFSG.LeanEval.Ore.TwistedE6Core
