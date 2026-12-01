module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueRestrict
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.OpenRestriction
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic

set_option maxSynthPendingDepth 3

/-!
# `PicNat`: naturality of the first Chern class under open immersions
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X] [IsLocallyNoetherian U]
  [IsLocallyNoetherian X] [IsNoetherian U] [IsNoetherian X] (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]

theorem weilDivisorClassOfInvertibleSheaf_restrictClass (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    AlgebraicGeometry.OpenWeilRestriction.restrictClass j (weilDivisorClassOfInvertibleSheaf X L) =
      weilDivisorClassOfInvertibleSheaf U (L.restrict j) := by
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isIntegral X L
  rw [weilDivisorClassOfInvertibleSheaf_eq X L s hs,
    weilDivisorClassOfInvertibleSheaf_eq U (L.restrict j)
      (restrictMeromorphicSection j L s)
      (isRegularMeromorphicSection_restrictMeromorphicSection j L s hs),
    OpenWeilRestriction.restrictClass_mk]
  congr 1
  apply Subtype.ext
  funext W
  rw [OpenWeilRestriction.restrictWeil_apply, weilDivisorOfMeromorphicSection_apply,
    weilDivisorOfMeromorphicSection_apply]
  exact (orderOfVanishingMeromorphic_restrict j L s hs _ W
    (OpenWeilRestriction.genericPoint_primeDivisorMap j W)).symm

theorem restrictClass_picardToWeilDivisorClassGroup (x : X.picardGroup) :
    AlgebraicGeometry.OpenWeilRestriction.restrictClass j (picardToWeilDivisorClassGroup X x) =
      picardToWeilDivisorClassGroup U (Stacks.SheafOfModules.pullbackPicardHom j x) := by
  exact (KLOS.Descent.Glue.picardToWeil_pullbackPicardHom j x).symm

end

end KLOS.Lsim

end
