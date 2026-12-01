module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.MulChar.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourCharacterData
open Complex
open scoped ComplexConjugate

/-- The square of any character modulo four is principal. -/
theorem square (χ : DirichletCharacter ℂ 4) : χ^2=1 := by
  apply MulChar.ext
  intro u
  have hu : (u:ZMod 4)^2=1 := by
    have H : ∀ a : ZMod 4, IsUnit a → a^2=1 := by decide +kernel
    exact H u u.isUnit
  rw [MulChar.pow_apply_coe,←map_pow,hu,map_one,MulChar.one_apply_coe]

/-- Every character modulo four is self-inverse, including its zero values at nonunits. -/
theorem inverse (χ : DirichletCharacter ℂ 4) : χ⁻¹=χ := by
  exact inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using square χ)

/-- Complex conjugation fixes the actual values of a modulus-four character. -/
theorem conjugate (χ : DirichletCharacter ℂ 4) (z : ZMod 4) : conj (χ z)=χ z := by
  exact (MulChar.star_apply' χ z).trans (congrArg (fun ψ : DirichletCharacter ℂ 4=>ψ z) (inverse χ))

/-- Every even character modulo four is principal. -/
theorem even_eq_one (χ : DirichletCharacter ℂ 4) (hχ : χ.Even) : χ=1 := by
  apply MulChar.ext
  intro u
  have h : (u:ZMod 4)=1 ∨ (u:ZMod 4)=-1 := by
    have H : ∀ a : ZMod 4, IsUnit a → a=1 ∨ a=-1 := by decide +kernel
    exact H u u.isUnit
  rw [MulChar.one_apply_coe]
  rcases h with h|h
  · rw [h,map_one]
  · rw [h,hχ]

/-- Primitivity selects the nontrivial quadratic character modulo four. -/
theorem primitive_value (χ : DirichletCharacter ℂ 4) (hχ : χ.IsPrimitive) (z : ZMod 4) :
    χ z=(ZMod.χ₄ z : ℂ) := by
  have ho : χ.Odd := by
    rcases χ.even_or_odd with he|ho
    · have hh := hχ
      rw [even_eq_one χ he,DirichletCharacter.isPrimitive_def,
        DirichletCharacter.conductor_one] at hh
      norm_num at hh
    · exact ho
  have hz : z=0 ∨ z=1 ∨ z=2 ∨ z=-1 := by
    have H : ∀ a : ZMod 4, a=0 ∨ a=1 ∨ a=2 ∨ a=-1 := by decide +kernel
    exact H z
  rcases hz with rfl|rfl|rfl|rfl
  · rw [χ.map_nonunit (by decide : ¬IsUnit (0:ZMod 4))]
    norm_num [ZMod.χ₄]
  · rw [map_one]
    norm_num [ZMod.χ₄]
  · rw [χ.map_nonunit (by decide : ¬IsUnit (2:ZMod 4))]
    norm_num [ZMod.χ₄]
  · rw [ho,show (-1:ZMod 4)=3 from by decide]
    norm_num [ZMod.χ₄]

end DirichletWeylBound.FourCharacterData
