module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroCohomology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroTransport
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullbackSymmetric

set_option maxSynthPendingDepth 3

/-!
# C-c.1: `H⁰(B, N) = 0` for a nontrivial translation invariant `N` (Mumford §8 (vii), step (a))

A nonzero section `s` of `N` gives a nonzero section `t` of `(-1)^*N`, and `N ⊗ (-1)^*N` is
trivial by translation invariance; on the integral proper `B` two nonzero sections of inverse
line bundles make `N` trivial (`PicZero.nonempty_iso_unit_of_sections`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Opposite TopologicalSpace

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

theorem subsingleton_cohomologyK_zero [IsAlgClosed L] {B : Ob L} [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety L B] (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls) (hne : N.cls ≠ 0) :
    Subsingleton (Stacks.CechKunneth.cohomologyK B.hom N.M 0) := by
  refine (PicZero.subsingleton_cohomologyK_zero_iff B.hom (N.M : B.left.Modules)).mpr ?_
  refine subsingleton_of_forall_eq 0 fun x => ?_
  by_contra hx
  haveI := N.inv
  haveI : IsIntegral B.left := inferInstance
  haveI : IsReduced B.left := inferInstance
  haveI : IrreducibleSpace B.left := inferInstance
  have hΓ : IsField Γ(B.left, ⊤) := isField_of_universallyClosed L B.hom
  obtain ⟨s, hs⟩ := PicZero.exists_section_eval_top N.M x
  have hs0 : s.eval (op (⊤ : Opens B.left.toRingedSpace.carrier)) ≠ 0 := by rw [hs]; exact hx
  haveI hιiso : IsIso (ι : B ⟶ B).left :=
    ⟨⟨(ι : B ⟶ B).left, Stacks.Groupoids.inv_left_comp_inv_left B,
      Stacks.Groupoids.inv_left_comp_inv_left B⟩⟩
  obtain ⟨t, ht⟩ := PicZero.exists_ne_zero_eval_modulePullback (ι : B ⟶ B).left N.M s hs0
  have hι : mulN B (-1) = (ι : B ⟶ B) := by
    unfold mulN
    exact CategoryTheory.GrpObj.zpow_id_neg_one B
  have hcls := cls_add_pbClass_neg_eq_zero B N hN
  rw [hι] at hcls
  have hcl : Stacks.SheafOfModules.picardClass B.left.presheaf B.left.ringCatIsSheaf
      (Stacks.Groupoids.symmetrize B N.M) (Stacks.Groupoids.isInvertible_symmetrize B N.M N.inv)
      = 0 := by
    rw [Stacks.Groupoids.picardClass_symmetrize]
    exact hcls
  obtain ⟨ψ⟩ := (Stacks.SheafOfModules.picardClass_eq_zero_iff B.left.presheaf
    B.left.ringCatIsSheaf _ _).mp hcl
  haveI : Stacks.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf
      (Stacks.Groupoids.pullbackOver (ι : B ⟶ B) N.M) :=
    Stacks.Groupoids.isInvertible_pullbackOver (ι : B ⟶ B) N.M N.inv
  obtain ⟨e⟩ := PicZero.nonempty_iso_unit_of_sections (Y := B.left) hΓ ψ s t hs0 ht
  exact hne ((Stacks.SheafOfModules.picardClass_eq_zero_iff B.left.presheaf
    B.left.ringCatIsSheaf _ N.inv).mpr ⟨e.symm⟩)

end KLOS.AV

end
