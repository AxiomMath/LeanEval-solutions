module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Group

/-!
# Regular elements: trivial centralizer on a finite normalized subgroup gives surjective maps
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- If `h` normalizes a finite subgroup `U` and centralizes only `1` in it, every `u ∈ U` is
`x⁻¹ h x h⁻¹` for some `x ∈ U`. -/
theorem exists_regU (U : Subgroup G) [Finite U] (h : G) (hn : ∀ u ∈ U, h * u * h⁻¹ ∈ U)
    (hc : ∀ u ∈ U, h * u = u * h → u = 1) : ∀ u ∈ U, ∃ x ∈ U, u = x⁻¹ * h * x * h⁻¹ := by
  let f : U → U := fun x => ⟨x⁻¹ * (h * x * h⁻¹), U.mul_mem (U.inv_mem x.2) (hn _ x.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have e : (x : G)⁻¹ * (h * x * h⁻¹) = (y : G)⁻¹ * (h * y * h⁻¹) := congrArg Subtype.val hxy
    have e2 : (x : G)⁻¹ * h * x = (y : G)⁻¹ * h * y := by
      have := mul_right_cancel (a := (x : G)⁻¹ * h * x) (b := h⁻¹) (c := (y : G)⁻¹ * h * y)
        (by simpa [mul_assoc] using e)
      exact this
    have h1 : h * ((y : G) * (x : G)⁻¹) = ((y : G) * (x : G)⁻¹) * h := by
      calc h * ((y : G) * (x : G)⁻¹) = (y : G) * ((y : G)⁻¹ * h * y) * (x : G)⁻¹ := by group
        _ = (y : G) * ((x : G)⁻¹ * h * x) * (x : G)⁻¹ := by rw [e2]
        _ = ((y : G) * (x : G)⁻¹) * h := by group
    have := hc _ (U.mul_mem y.2 (U.inv_mem x.2)) h1
    exact Subtype.ext (mul_inv_eq_one.1 this).symm
  have hs := Finite.injective_iff_surjective.1 hf
  intro u hu
  obtain ⟨x, hx⟩ := hs ⟨u, hu⟩
  refine ⟨x, x.2, ?_⟩
  have := congrArg Subtype.val hx
  simp only [f] at this
  rw [← this]; simp only [InvMemClass.coe_inv]; group

/-- Companion for the negative side: every `v ∈ V` is `h z h⁻¹ z⁻¹` for some `z ∈ V`. -/
theorem exists_regV (V : Subgroup G) [Finite V] (h : G) (hn : ∀ u ∈ V, h * u * h⁻¹ ∈ V)
    (hc : ∀ u ∈ V, h * u = u * h → u = 1) : ∀ v ∈ V, ∃ z ∈ V, v = h * z * h⁻¹ * z⁻¹ := by
  let f : V → V := fun z => ⟨(h * z * h⁻¹) * z⁻¹, V.mul_mem (hn _ z.2) (V.inv_mem z.2)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have e : h * (x : G) * h⁻¹ * (x : G)⁻¹ = h * (y : G) * h⁻¹ * (y : G)⁻¹ :=
      congrArg Subtype.val hxy
    have h3 : h * (x : G) * h⁻¹ = h * (y : G) * h⁻¹ * ((y : G)⁻¹ * (x : G)) := by
      have := congrArg (fun t => t * (x : G)) e
      calc h * (x : G) * h⁻¹ = h * (x : G) * h⁻¹ * (x : G)⁻¹ * (x : G) := by group
        _ = _ := by rw [this]; group
    have e2 : ((y : G)⁻¹ * (x : G)) * h⁻¹ = h⁻¹ * ((y : G)⁻¹ * (x : G)) := by
      apply mul_left_cancel (a := h * (y : G))
      calc h * (y : G) * ((y : G)⁻¹ * (x : G) * h⁻¹) = h * (x : G) * h⁻¹ := by group
        _ = h * (y : G) * h⁻¹ * ((y : G)⁻¹ * (x : G)) := h3
        _ = _ := by group
    have h1 : h * ((y : G)⁻¹ * (x : G)) = ((y : G)⁻¹ * (x : G)) * h := by
      calc h * ((y : G)⁻¹ * (x : G)) = h * ((y : G)⁻¹ * (x : G) * h⁻¹) * h := by group
        _ = h * (h⁻¹ * ((y : G)⁻¹ * (x : G))) * h := by rw [e2]
        _ = _ := by group
    have := hc _ (V.mul_mem (V.inv_mem y.2) x.2) h1
    exact Subtype.ext (inv_mul_eq_one.1 this).symm
  have hs := Finite.injective_iff_surjective.1 hf
  intro u hu
  obtain ⟨x, hx⟩ := hs ⟨u, hu⟩
  refine ⟨x, x.2, ?_⟩
  have := congrArg Subtype.val hx
  simp only [f] at this
  rw [← this]; simp only [InvMemClass.coe_inv]

end CFSG.LeanEval.Ore
