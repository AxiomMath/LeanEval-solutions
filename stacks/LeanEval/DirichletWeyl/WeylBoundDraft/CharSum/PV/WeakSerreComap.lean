module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Weak Serre classes pull back along exact functors

If `F : A ⥤ B` is an exact functor between abelian categories and `P` is a weak Serre class of
`B`, then `P.inverseImage F` is a weak Serre class of `A`.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject

namespace DirichletWeylBound.CharSum.PV

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (F : A ⥤ B) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (P : ObjectProperty B) [P.IsWeakSerreClass]

open ObjectProperty in
/-- The inverse image of a weak Serre class along an exact functor is a weak Serre class. -/
instance isWeakSerreClass_inverseImage : (ObjectProperty.inverseImage P F).IsWeakSerreClass where
  toContainsZero := ⟨⟨(0 : A), isZero_zero A, by
    have : IsZero (F.obj 0) := F.map_isZero (isZero_zero A)
    exact P.prop_of_isZero this⟩⟩
  toIsClosedUnderIsomorphisms := ⟨fun {X Y} e hX => P.prop_of_iso (F.mapIso e) hX⟩
  toIsClosedUnderKernels := ⟨by
    intro Z ⟨g, k, hk, hg⟩
    have e : F.obj k.pt ≅ kernel (F.map g) :=
      F.mapIso (IsLimit.conePointUniqueUpToIso hk (kernelIsKernel g)) ≪≫ PreservesKernel.iso F g
    exact P.prop_of_iso e.symm (P.prop_kernel _ hg.1 hg.2)⟩
  toIsClosedUnderCokernels := ⟨by
    intro Z ⟨g, k, hk, hg⟩
    have e : F.obj k.pt ≅ cokernel (F.map g) :=
      F.mapIso (IsColimit.coconePointUniqueUpToIso hk (cokernelIsCokernel g)) ≪≫
        PreservesCokernel.iso F g
    exact P.prop_of_iso e.symm (P.prop_cokernel _ hg.1 hg.2)⟩
  toIsClosedUnderExtensions := ⟨fun {S} hS h₁ h₃ =>
    P.prop_X₂_of_shortExact (hS.map_of_exact F) h₁ h₃⟩

end DirichletWeylBound.CharSum.PV
