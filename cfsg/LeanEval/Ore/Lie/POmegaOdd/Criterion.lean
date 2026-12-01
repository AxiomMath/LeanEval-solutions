module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Ellers–Gordeev criterion with conjugation by an ambient group

`Ω = ⁅O, O⁆`; every `g ∈ Ω` is `O`-conjugate into `U * V` (with `U, V ⊆ Ω`), `h ∈ Ω` regular on
`U` and `V`. Then every element of `Ω` is a commutator of two elements of `Ω`.
-/

public section

namespace CFSG.LeanEval.Ore

theorem commutator_of_gauss_ambient {G : Type*} [Group G] (O Ω : Subgroup G) (hΩ : Ω = ⁅O, O⁆) (hΩO : Ω ≤ O) (U V : Set G) (h : G)
    (hU : U ⊆ Ω) (hV : V ⊆ Ω) (hh : h ∈ Ω)
    (hconj : ∀ g ∈ Ω, ∃ k ∈ O, ∃ u ∈ U, ∃ v ∈ V, k * g * k⁻¹ = u * v)
    (regU : ∀ u ∈ U, ∃ x ∈ U, u = x⁻¹ * h * x * h⁻¹)
    (regV : ∀ v ∈ V, ∃ z ∈ V, v = h * z * h⁻¹ * z⁻¹) :
    ∀ g ∈ Ω, ∃ a ∈ Ω, ∃ b ∈ Ω, a * b * a⁻¹ * b⁻¹ = g := by
  intro g hg
  obtain ⟨k, hk, u, hu, v, hv, hkg⟩ := hconj g hg
  obtain ⟨x, hx, rfl⟩ := regU u hu
  obtain ⟨z, hz, rfl⟩ := regV v hv
  have hc : ∀ w ∈ Ω, k⁻¹ * w * k ∈ Ω := fun w hw => by
    have hwO : w ∈ O := hΩO hw
    have : w⁻¹ * k⁻¹ * w * k ∈ Ω := by
      rw [hΩ]
      simpa [commutatorElement_def] using
        Subgroup.commutator_mem_commutator (O.inv_mem hwO) (O.inv_mem hk)
    have e : k⁻¹ * w * k = w * (w⁻¹ * k⁻¹ * w * k) := by group
    rw [e]; exact Ω.mul_mem hw this
  have hxΩ := hU hx
  have hzΩ := hV hz
  refine ⟨k⁻¹ * (x⁻¹ * h * x) * k, hc _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ hxΩ) hh) hxΩ), k⁻¹ * (z * x) * k,
    hc _ (Subgroup.mul_mem _ hzΩ hxΩ), ?_⟩
  have hg' : g = k⁻¹ * (x⁻¹ * h * x * h⁻¹ * (h * z * h⁻¹ * z⁻¹)) * k := by
    have e : g = k⁻¹ * (k * g * k⁻¹) * k := by group
    rw [hkg] at e; exact e
  rw [hg']
  group

end CFSG.LeanEval.Ore
