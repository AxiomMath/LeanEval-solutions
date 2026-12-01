module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

/-!
# Abstract Ellers–Gordeev step

If every element of `G` is conjugate into `U * V`, and `h` normalizes `U`, `V` with
`x ↦ x⁻¹ h x h⁻¹` onto `U` and `z ↦ h z h⁻¹ z⁻¹` onto `V`, then every element is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Abstract Ellers–Gordeev criterion: if every element is conjugate into `U * V` and `h` acts
surjectively as described by `hU`, `hV`, then every element of `G` is a commutator. -/
theorem commutatorSet_eq_univ_of_gauss {G : Type*} [Group G] (U V : Subgroup G) (h : G)
    (hconj : ∀ g : G, ∃ k : G, ∃ x ∈ U, ∃ z ∈ V, k * g * k⁻¹ = x * z)
    (hU : ∀ x ∈ U, ∃ y ∈ U, y⁻¹ * h * y * h⁻¹ = x)
    (hV : ∀ z ∈ V, ∃ w ∈ V, h * w * h⁻¹ * w⁻¹ = z) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨k, x, hx, z, hz, hk⟩ := hconj g
  obtain ⟨y, hy, rfl⟩ := hU x hx
  obtain ⟨w, hw, rfl⟩ := hV z hz
  -- (y⁻¹ h y h⁻¹)(h w h⁻¹ w⁻¹) = y⁻¹ · [h, y w] · y
  refine mem_commutatorSet_iff.2 ⟨(k⁻¹ * y⁻¹) * h * (k⁻¹ * y⁻¹)⁻¹,
    (k⁻¹ * y⁻¹) * (y * w) * (k⁻¹ * y⁻¹)⁻¹, ?_⟩
  have : g = k⁻¹ * (y⁻¹ * h * y * h⁻¹ * (h * w * h⁻¹ * w⁻¹)) * k := by
    have e : g = k⁻¹ * (k * g * k⁻¹) * k := by group
    rw [hk] at e; exact e
  rw [this, commutatorElement_def]
  group

theorem mem_commutatorSet_of_conj_mem_mul {G : Type*} [Group G] (U V : Subgroup G) (h : G)
    (hU1 : ∀ y ∈ U, ∃ x ∈ U, y = h * x * h⁻¹)
    (hU2 : ∀ u ∈ U, ∃ c ∈ U, h * u = c * h * c⁻¹)
    (hV : ∀ v ∈ V, ∃ d ∈ V, h⁻¹ * v = d * h⁻¹ * d⁻¹)
    (g : G) (hg : ∃ k : G, ∃ u ∈ U, ∃ v ∈ V, k * g * k⁻¹ = u * v) :
    g ∈ commutatorSet G := by
  obtain ⟨k, u, hu, v, hv, hkg⟩ := hg
  obtain ⟨u1, hu1, rfl⟩ := hU1 u hu
  obtain ⟨c, -, hc⟩ := hU2 u1 hu1
  obtain ⟨d, -, hd⟩ := hV v hv
  have hg' : g = k⁻¹ * ((h * u1 * h⁻¹) * v) * k := by
    rw [← hkg]; group
  refine mem_commutatorSet_iff.2 ⟨k⁻¹ * c * h * c⁻¹ * k, k⁻¹ * c * (c⁻¹ * d) * c⁻¹ * k, ?_⟩
  rw [hg']
  have : h * u1 * h⁻¹ * v = (h * u1) * (h⁻¹ * v) := by group
  rw [this, hc, hd]
  simp only [commutatorElement_def]
  group

end CFSG.LeanEval.Ore
