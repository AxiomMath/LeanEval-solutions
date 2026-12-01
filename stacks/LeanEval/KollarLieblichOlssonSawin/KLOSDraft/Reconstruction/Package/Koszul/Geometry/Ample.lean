module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension

set_option maxSynthPendingDepth 3

/-!
# An ample section meets every positive-dimensional closed subset

`KLOS.inter_nonempty_of_isAmple_aux`: on a scheme proper over a field, a global section of an
ample invertible module vanishes somewhere on every irreducible closed subset of positive
dimension. Otherwise the subset lies in the nonvanishing open of the section, which is affine
([Stacks, Tag 0EKE]); its reduced subscheme is then affine and proper over the field, hence
finite, hence discrete. The argument is that of
`AlgebraicGeometry.GoodNeighbourhood.exists_mem_support_zeroScheme_of_subschemeSmoothAt`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS

variable {Y : Scheme.{u}} {k : Type u} [Field k]

theorem inter_nonempty_of_isAmple_aux (π : Y ⟶ Spec (.of k)) [IsProper π] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule Y M] (hM : Scheme.Modules.IsAmple Y M) (s : Γ(M, ⊤))
    (C : Set Y) (hCc : IsClosed C) (hdim : 1 ≤ topologicalKrullDim C) :
    (C ∩ ((zeroScheme Y M s).support : Set Y)).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hM' : Stacks.Ample.IsAmple Y M := (Stacks.AmpleBridge.isAmple_iff_isAmple Y M).mpr hM
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    M hM' (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ π) s
  let T := Scheme.IdealSheafData.vanishingIdeal ⟨C, hCc⟩
  have hT : (T.support : Set Y) = C := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  set ι := T.subschemeι
  have htop : ι ⁻¹ᵁ Stacks.NonvanishingOpen.nonvanishingOpen Y M s = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    refine Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme M s ?_
    intro hy
    have hyC : ι y ∈ C := by
      rw [← hT, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y, rfl⟩
    exact (Set.eq_empty_iff_forall_notMem.mp h) _ ⟨hyC, hy⟩
  have haff' := haff.preimage ι
  rw [htop] at haff'
  have : IsAffine (⊤ : T.subscheme.Opens).toScheme := haff'
  have : IsAffine T.subscheme := IsAffine.of_isIso T.subscheme.topIso.inv
  have : IsFinite (ι ≫ π) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := ι ≫ π)).2 ⟨inferInstance, inferInstance⟩
  have : DiscreteTopology T.subscheme :=
    AlgebraicGeometry.discreteTopology_of_isFinite_over_field k (ι ≫ π)
  have hle := topologicalKrullDim_zero_of_discreteTopology T.subscheme
  rw [Stacks.Chow.topologicalKrullDim_subscheme, hT] at hle
  exact absurd (hdim.trans hle) (by norm_num)

end KLOS

end
