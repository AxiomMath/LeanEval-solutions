module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Regular elements act surjectively by commutation on a finite normalised subgroup

If `S` is a finite subgroup normalised by `h` whose elements commuting with `h` are trivial,
then `y ↦ y⁻¹ h y h⁻¹` and `z ↦ h z h⁻¹ z⁻¹` are bijections of `S`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem regular_left_surj (S : Subgroup G) [Finite S] (h : G)
    (hn : ∀ y ∈ S, h * y * h⁻¹ ∈ S) (hc : ∀ c ∈ S, c * h = h * c → c = 1) :
    ∀ u ∈ S, ∃ x ∈ S, u = x⁻¹ * h * x * h⁻¹ := by
  let φ : S → S := fun y => ⟨y.1⁻¹ * h * y.1 * h⁻¹, by
    have := S.mul_mem (S.inv_mem y.2) (hn y.1 y.2)
    simpa [mul_assoc] using this⟩
  have hinj : Function.Injective φ := by
    intro y y' hyy
    have e : y.1⁻¹ * h * y.1 * h⁻¹ = y'.1⁻¹ * h * y'.1 * h⁻¹ := congrArg Subtype.val hyy
    have e2 : y.1⁻¹ * h * y.1 = y'.1⁻¹ * h * y'.1 := mul_right_cancel e
    have hcom : (y'.1 * y.1⁻¹) * h = h * (y'.1 * y.1⁻¹) := by
      have : y'.1 * (y.1⁻¹ * h * y.1) * y.1⁻¹ = y'.1 * (y'.1⁻¹ * h * y'.1) * y.1⁻¹ := by rw [e2]
      calc (y'.1 * y.1⁻¹) * h = y'.1 * (y.1⁻¹ * h * y.1) * y.1⁻¹ := by group
        _ = y'.1 * (y'.1⁻¹ * h * y'.1) * y.1⁻¹ := this
        _ = h * (y'.1 * y.1⁻¹) := by group
    have h1 := hc _ (S.mul_mem y'.2 (S.inv_mem y.2)) hcom
    exact Subtype.ext (mul_inv_eq_one.mp h1).symm
  have hsurj := Finite.injective_iff_surjective.mp hinj
  intro u hu
  obtain ⟨x, hx⟩ := hsurj ⟨u, hu⟩
  exact ⟨x.1, x.2, (congrArg Subtype.val hx).symm⟩

theorem regular_right_surj (S : Subgroup G) [Finite S] (h : G)
    (hn : ∀ z ∈ S, h * z * h⁻¹ ∈ S) (hc : ∀ c ∈ S, c * h = h * c → c = 1) :
    ∀ v ∈ S, ∃ z ∈ S, v = h * z * h⁻¹ * z⁻¹ := by
  let ψ : S → S := fun z => ⟨h * z.1 * h⁻¹ * z.1⁻¹, S.mul_mem (hn z.1 z.2) (S.inv_mem z.2)⟩
  have hinj : Function.Injective ψ := by
    intro z z' hzz
    have e : h * z.1 * h⁻¹ * z.1⁻¹ = h * z'.1 * h⁻¹ * z'.1⁻¹ := congrArg Subtype.val hzz
    have e2 : z.1 * h⁻¹ * z.1⁻¹ = z'.1 * h⁻¹ * z'.1⁻¹ := by
      have := congrArg (fun w => h⁻¹ * w) e
      simpa [mul_assoc] using this
    have hcom : (z'.1⁻¹ * z.1) * h = h * (z'.1⁻¹ * z.1) := by
      have e3 : z'.1⁻¹ * z.1 * h⁻¹ * (z'.1⁻¹ * z.1)⁻¹ = h⁻¹ := by
        calc z'.1⁻¹ * z.1 * h⁻¹ * (z'.1⁻¹ * z.1)⁻¹ = z'.1⁻¹ * (z.1 * h⁻¹ * z.1⁻¹) * z'.1 := by group
          _ = h⁻¹ := by rw [e2]; group
      have e4 : z'.1⁻¹ * z.1 * h⁻¹ = h⁻¹ * (z'.1⁻¹ * z.1) := by
        calc _ = z'.1⁻¹ * z.1 * h⁻¹ * (z'.1⁻¹ * z.1)⁻¹ * (z'.1⁻¹ * z.1) := by group
          _ = _ := by rw [e3]
      calc (z'.1⁻¹ * z.1) * h = h * (h⁻¹ * (z'.1⁻¹ * z.1)) * h := by group
        _ = h * (z'.1⁻¹ * z.1 * h⁻¹) * h := by rw [e4]
        _ = h * (z'.1⁻¹ * z.1) := by group
    have h1 := hc _ (S.mul_mem (S.inv_mem z'.2) z.2) hcom
    exact Subtype.ext (inv_mul_eq_one.mp h1).symm
  have hsurj := Finite.injective_iff_surjective.mp hinj
  intro u hu
  obtain ⟨x, hx⟩ := hsurj ⟨u, hu⟩
  exact ⟨x.1, x.2, (congrArg Subtype.val hx).symm⟩

end CFSG.LeanEval.Ore
