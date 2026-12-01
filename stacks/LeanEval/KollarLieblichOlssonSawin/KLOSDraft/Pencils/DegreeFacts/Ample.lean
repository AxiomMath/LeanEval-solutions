module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectivePairProductEmbedding
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Existence of an ample invertible sheaf on a projective `k`-scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.DegFacts

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_isAmple' (hX : NPVar X k f) :
    ∃ (L : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L),
      Scheme.Modules.IsAmple X L := by
  obtain ⟨n, j, hj, hjf⟩ := isProjectiveMorphism_of_isProjectiveHom hX.proj
  have := hj
  let L := (Scheme.Modules.pullback j).obj (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k)))
  have hinv : Stacks.Ample.IsInvertibleModule X L := inferInstance
  refine ⟨L, hinv, ?_⟩
  have hP : Scheme.Modules.IsAmple (projectiveSpaceOver n (Spec (.of k)))
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k))) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).mpr
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf (n := n) (S := Spec (.of k)))
  exact Scheme.Modules.isAmple_pullback_of_isClosedImmersion j _ hP

end KLOS.DegFacts

end
