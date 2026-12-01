module

public import LeanEval.Ore.Lie.TwistedE6.G.RGNode1
public import LeanEval.Ore.Lie.TwistedE6.G.RGLevi

/-!
# ²E₆(3), node 1: the class-product cover hypotheses (statements)

`ThreeCovR`: per-`ℓ` class-product cover of `ℓ ∈ G1N 1` with `ℓ₃ ≠ 1`, i.e. `ℓ ∉ ρ(SL₂(F₃))`, in exactly
the form consumed by `rg_class_mem_commutatorSet` (`RGTwisted.lean`).  `ThreeCov1` is the case `ℓ₃ = 1`; `rg_class_three` consumes both.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

/-- the class-product conclusion at node `1` for one Levi element `ℓ` -/
@[expose] def ClassProd (hθ : ∀ c, θ (θ c) = c) (ℓ : fixedGroup k θ) : Prop :=
  ∃ c ∈ LeviN k θ (nf 1) hθ, ∃ e ∈ LeviN k θ (nf 1) hθ, ∃ ω : fixedGroup k θ,
    ∃ P ∈ LeviN k θ (nf 1) hθ, ∃ Q ∈ LeviN k θ (nf 1) hθ,
    ℓ = P * c * P⁻¹ * (Q * e * Q⁻¹) ∧ ω * c⁻¹ * ω⁻¹ = e ∧
    (∀ z ∈ NegRadN k θ (nf 1) 1, c * z = z * c → z = 1) ∧
    (∀ z ∈ RadN k θ (nf 1) 1, e * z = z * e → z = 1)

/-- **`hcovR`**: every `ℓ ∈ G1N 1` with `ℓ₃ ≠ 1` (not in `ρ(SL₂(F₃))`) is a class product. -/
@[expose] def ThreeCovR (hθ : ∀ c, θ (θ c) = c) : Prop :=
  ∀ ℓ ∈ G1N k θ (nf 1), ℓ ∉ (rho hθ j3).range → ClassProd hθ ℓ

/-- the complementary case `ℓ₃ = 1`, `ℓ ∈ ρ(SL₂(F₃))` (true by G-fusion: `ω` is an arbitrary element of `G`) -/
@[expose] def ThreeCov1 (hθ : ∀ c, θ (θ c) = c) : Prop :=
  ∀ ℓ ∈ (rho hθ j3).range, ClassProd hθ ℓ

/-- **RG, class-product form, with the class cover required only on `G1N 1`.** -/
theorem rg_class_three (hθ : ∀ c, θ (θ c) = c) (g : fixedGroup k θ)
    (hgauss : ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ (nf 1) 1, ∃ ℓ ∈ G1N k θ (nf 1),
      ∃ y ∈ RadN k θ (nf 1) 1, kk * g * kk⁻¹ = x * ℓ * y)
    (hR : ThreeCovR hθ) (h1 : ThreeCov1 hθ) :
    g ∈ commutatorSet (fixedGroup k θ) := by
  haveI : Finite (Module.End k (Fin e6Data.d →₀ k)) := Module.finite_of_finite k
  haveI : Finite (fixedGroup k θ) := Subtype.finite
  obtain ⟨kk, x, hx, ℓ, hℓ, y, hy, hg⟩ := hgauss
  have hcl : ClassProd hθ ℓ := by
    by_cases h : ℓ ∈ (rho hθ j3).range
    · exact h1 ℓ h
    · exact hR ℓ hℓ h
  obtain ⟨c, hc, e, he, ω, P, hP, Q, hQ, hl, hω, hfc, hfe⟩ := hcl
  obtain ⟨c₀, hc₀, d₀, hd₀, n, h1', h2, h3, h4⟩ := levi_factor_of_class_product (RadN k θ (nf 1) 1)
    (NegRadN k θ (nf 1) 1) (LeviN k θ (nf 1) hθ) (leviN_le_normalizer_rad hθ (nf 1))
    (leviN_le_normalizer_negRad hθ (nf 1)) ℓ c e ω P Q hc he hP hQ hl hω hfc hfe
  exact rg_of_levi_factor (RadN k θ (nf 1) 1) (NegRadN k θ (nf 1) 1) (LeviN k θ (nf 1) hθ)
    (leviN_le_normalizer_rad hθ (nf 1)) (leviN_le_normalizer_negRad hθ (nf 1)) g kk x y ℓ c₀ d₀ n hx hy
    hg h1' hc₀ hd₀ h2 h3 h4

end CFSG.LeanEval.Ore.TwistedE6Core
