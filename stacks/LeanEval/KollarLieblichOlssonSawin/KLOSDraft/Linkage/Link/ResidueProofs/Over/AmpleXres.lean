module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.Common
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Ample

set_option maxSynthPendingDepth 3

/-!
# An ample invertible module on `X_K` (leaf A4)

`X_K = X ×_k Spec K` is H-projective over `K` (base change, Stacks 01WF), hence carries the
pullback of `𝒪(1)` of `ℙⁿ_K` as an ample invertible module.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Res

/-- An H-projective morphism to `Spec K` has an ample invertible module on its source. -/
theorem exists_ample_of_isProjectiveMorphism {Y : Scheme.{u}} {K : Type u} [Field K]
    {g : Y ⟶ Spec (.of K)} (hg : IsProjectiveMorphism g) :
    ∃ (L : Y.Modules) (_ : IsInvertibleModule Y L), Scheme.Modules.IsAmple Y L := by
  obtain ⟨n, j, hj, hjf⟩ := hg
  have := hj
  let L := (Scheme.Modules.pullback j).obj
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of K)))
  have hinv : Stacks.Ample.IsInvertibleModule Y L := inferInstance
  refine ⟨L, hinv, ?_⟩
  have hP : Scheme.Modules.IsAmple (projectiveSpaceOver n (Spec (.of K)))
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of K))) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).mpr
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf (n := n) (S := Spec (.of K)))
  exact Scheme.Modules.isAmple_pullback_of_isClosedImmersion j _ hP

end KLOS.Link.Res

end
