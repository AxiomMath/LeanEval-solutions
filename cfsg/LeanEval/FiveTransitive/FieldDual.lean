module

public import LeanEval.FiveTransitive.AbelCore
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.AbelCore

/-- Duality for additive functionals on a finite field of characteristic `2`. -/
theorem field_dual_surj {K : Type} [Field K] [Finite K] [CharP K 2] (f : K →+ ZMod 2) (hf : f ≠ 0)
    (g : K →+ ZMod 2) : ∃ w : K, ∀ x, f (w * x) = g x := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) K := AddCommGroup.zmodModule (n := 2) (G := K) (fun x => by
    rw [← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul])
  let Φ : K → Module.Dual (ZMod 2) K := fun w =>
    AddMonoidHom.toZModLinearMap 2 (f.comp (AddMonoidHom.mulLeft w))
  have hΦ : Function.Injective Φ := by
    intro w w' h
    by_contra hne
    apply hf
    ext y
    have hw : w - w' ≠ 0 := sub_ne_zero.2 hne
    have h1 : ∀ z, f (w * z) = f (w' * z) := fun z => by
      have := LinearMap.congr_fun h z
      simpa [Φ] using this
    have h2 := h1 ((w - w')⁻¹ * y)
    have h3 : f ((w - w') * ((w - w')⁻¹ * y)) = 0 := by
      rw [sub_mul, map_sub, h2, sub_self]
    rwa [← mul_assoc, mul_inv_cancel₀ hw, one_mul] at h3
  haveI : Finite K := inferInstance
  haveI : Finite (Module.Dual (ZMod 2) K) :=
    Finite.of_injective (fun f : Module.Dual (ZMod 2) K => (f : K → ZMod 2)) DFunLike.coe_injective
  have hcard : Nat.card (Module.Dual (ZMod 2) K) ≤ Nat.card K := (card_dual_eq (V := K)).le
  have hbij := hΦ.bijective_of_nat_card_le hcard
  obtain ⟨w, hw⟩ := hbij.2 (AddMonoidHom.toZModLinearMap 2 g)
  refine ⟨w, fun x => ?_⟩
  have := LinearMap.congr_fun hw x
  simpa [Φ] using this

end CFSG.Applications.LeanEval.FiveTransitive.AbelCore
