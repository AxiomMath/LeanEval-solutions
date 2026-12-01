module

public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClass
public import StacksFrontier.AlgebraicGeometry.NormAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.Ample.AmpleCriteria

set_option maxSynthPendingDepth 3

/-!
# The Weil divisor class of a tensor power

`[L^{⊗ n}] = n • [L]` in `Cl(X)`, read off the Picard group.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

attribute [local instance] schemePicardGroupAddCommGroup

/-- The two spellings of invertibility (via `X.presheaf` and via `X.sheaf.obj`) agree. -/
theorem isInvertible_sheafObj_of_presheaf {Y : Scheme.{u}} (L : Y.Modules)
    [h : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := h

/-- The tensor powers of an invertible module are invertible. -/
theorem isInvertible_tensorPower (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L n) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf X.ringCatSheaf.2 L n

/-- **`[L^{⊗ n}] = n • [L]` in `Cl(X)`.** -/
theorem weilDivisorClassOfInvertibleSheaf_tensorPower (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℕ) :
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ)) :=
      isInvertible_tensorPower L (n : ℤ)
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
      ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L›
    weilDivisorClassOfInvertibleSheaf X
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ)) =
      n • weilDivisorClassOfInvertibleSheaf X L := by
  have hn : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ)) :=
    isInvertible_tensorPower L (n : ℤ)
  have hL : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L›
  have h1 := weilDivisorClassOfPicardClass_picardClass X L (hL := hL)
  have h2 := weilDivisorClassOfPicardClass_picardClass X
    (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ)) (hL := hn)
  have h3 := Stacks.SheafOfModules.Invertible.picardClass_tensorPowerModule'
    (X := X.toRingedSpace) L hL n hn
  rw [← h1, ← h2]
  change picardToWeilDivisorClassGroup X _ = n • picardToWeilDivisorClassGroup X _
  rw [← map_nsmul]
  exact congrArg _ h3

end KLOS

end
