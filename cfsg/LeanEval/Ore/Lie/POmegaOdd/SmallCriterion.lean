module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Ellers–Gordeev with a Levi part (abstract form), used for the small-field `Ω_{2n+1}` (see `SMALL_PROOF.md`)

If `g = u⁻ · ℓ₁ℓ₂ · u` with `ℓ₁` regular on `Q⁻`, `ℓ₂⁻¹` regular on `Q⁺` and `ℓ₂⁻¹ = c ℓ₁ c⁻¹`,
then `g` is a commutator of two elements of `Ω`.
-/

public section

namespace CFSG.LeanEval.Ore

theorem commutator_of_levi_gauss {G : Type*} [Group G] (Ω Qm Qp : Subgroup G)
    (hQm : Qm ≤ Ω) (hQp : Qp ≤ Ω) (ℓ₁ ℓ₂ c : G) (h1 : ℓ₁ ∈ Ω) (hc : c ∈ Ω)
    (hreg1 : ∀ w ∈ Qm, ∃ x ∈ Qm, w = x * ℓ₁ * x⁻¹ * ℓ₁⁻¹)
    (hreg2 : ∀ w ∈ Qp, ∃ x ∈ Qp, w = x * ℓ₂⁻¹ * x⁻¹ * ℓ₂)
    (hcc : c * ℓ₁ * c⁻¹ = ℓ₂⁻¹) {um up : G} (hum : um ∈ Qm) (hup : up ∈ Qp) :
    ∃ a ∈ Ω, ∃ m ∈ Ω, a * m * a⁻¹ * m⁻¹ = um * (ℓ₁ * ℓ₂) * up := by
  obtain ⟨x, hx, hxe⟩ := hreg1 um hum
  obtain ⟨x', hx', hxe'⟩ := hreg2 up⁻¹ (Qp.inv_mem hup)
  have hℓ2 : ℓ₂ = (c * ℓ₁ * c⁻¹)⁻¹ := by rw [hcc]; group
  refine ⟨x * ℓ₁ * x⁻¹, Ω.mul_mem (Ω.mul_mem (hQm hx) h1) (Ω.inv_mem (hQm hx)),
    x' * c * x⁻¹, Ω.mul_mem (Ω.mul_mem (hQp hx') hc) (Ω.inv_mem (hQm hx)), ?_⟩
  have hup' : up = ℓ₂⁻¹ * x' * ℓ₂ * x'⁻¹ := by
    have : up = (up⁻¹)⁻¹ := by group
    rw [this, hxe']; group
  have e1 : um = x * ℓ₁ * x⁻¹ * ℓ₁⁻¹ := hxe
  rw [hup', e1, hℓ2]
  group

end CFSG.LeanEval.Ore
