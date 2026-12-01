module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.Ample.StructureSheaf

set_option maxSynthPendingDepth 3

/-!
# An `NPVar` carries an ample invertible sheaf

`X → Spec k` is H-projective, `Spec k` carries the ample structure sheaf, and H-projective
morphisms pull back ample invertible sheaves from an ample base (Stacks 0BCL).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace KLOS

theorem NPVar.exists_ample_aux {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L := by
  obtain ⟨M, hM, hMa⟩ := Scheme.Modules.exists_isAmple_of_isAffine (Spec (.of k))
  have hMa' : Stacks.Ample.IsAmple (Spec (.of k)) M :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ M).mp hMa
  obtain ⟨L, hL, hLa⟩ := exists_isAmple_of_isProjectiveMorphism f M hMa'
    (isProjectiveMorphism_of_isProjectiveHom hX.proj)
  exact ⟨L, hL, (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ L).mpr hLa⟩

end KLOS

end
