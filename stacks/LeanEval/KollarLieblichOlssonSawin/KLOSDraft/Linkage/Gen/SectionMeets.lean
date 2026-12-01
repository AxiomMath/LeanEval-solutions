module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.GlobalSections
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem

set_option maxSynthPendingDepth 3

/-!
# A section of an ample invertible module meets every closed irreducible set of dimension `≥ 1`

(`tensorPowModule`-free version of `KLOS.Lsim.ample_section_meets`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Gen

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule

theorem section_meets {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M] (hM : Stacks.Ample.IsAmple X M)
    (u : Γ(M, ⊤)) (W : Set X) (hW : IsClosed W) (hirr : IsIrreducible W)
    (hdim : 1 ≤ topologicalKrullDim W) :
    ((Stacks.Ample.nonvanishingLocus M u)ᶜ ∩ W).Nonempty := by
  by_contra hempty
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    M hM (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ f) u
  set T := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨W, hW⟩ with hT
  set ι := T.subschemeι with hι
  have hrange : Set.range ι = W := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨W, hW⟩
  have htop : ι ⁻¹ᵁ Stacks.NonvanishingOpen.nonvanishingOpen X M u = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    have hyW : ι y ∈ W := by rw [← hrange]; exact ⟨y, rfl⟩
    have hy' : ι y ∈ Stacks.Ample.nonvanishingLocus M u := by
      by_contra hc
      exact hempty ⟨ι y, hc, hyW⟩
    have := (AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
      M u (ι y)).1 hy'
    exact Stacks.Algebraization.mem_nonvanishingOpen_of_notMem_support_zeroScheme M u this
  have : IsAffine (⊤ : T.subscheme.Opens).toScheme :=
    (htop ▸ haff.preimage ι : IsAffineOpen (⊤ : T.subscheme.Opens))
  have : IsAffine T.subscheme := IsAffine.of_isIso T.subscheme.topIso.inv
  have : IsFinite (ι ≫ f) :=
    (IsFinite.iff_isProper_and_isAffineHom (f := ι ≫ f)).2 ⟨inferInstance, inferInstance⟩
  have : DiscreteTopology T.subscheme :=
    AlgebraicGeometry.discreteTopology_of_isFinite_over_field k (ι ≫ f)
  have h0 : topologicalKrullDim T.subscheme ≤ 0 := topologicalKrullDim_zero_of_discreteTopology _
  have hemb : Topology.IsEmbedding ι := ι.isClosedEmbedding.isEmbedding
  let e : T.subscheme ≃ₜ W := (hemb.toHomeomorph).trans (Homeomorph.setCongr hrange)
  have := IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph
  rw [this] at h0
  exact absurd (le_trans hdim h0) (by simp)

end KLOS.Gen

end
