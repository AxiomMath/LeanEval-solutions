module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.AmpleSectionMeetsCurve

set_option maxSynthPendingDepth 3

/-!
# An ample invertible module on a proper curve has no nowhere vanishing global section

If `u ∈ Γ(Y, N)` had nonvanishing locus `Y_u = Y`, then `Y = Y_u` would be affine (ampleness gives
affine `Y_s`, `StacksDraft`'s `isAffineOpen_nonvanishingOpen_of_isAmple`), contradicting
`not_isAffine_of_isCurve` (a proper curve is not affine).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE.Gen

variable {k : Type u} [Field k]

theorem nonvanishingLocus_ne_univ_of_isAmple {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsProper g] (hdim : topologicalKrullDim Y = 1) (N : Y.Modules) [IsInvertibleModule Y N]
    (hN : Scheme.Modules.IsAmple Y N) (u : Γ(N, ⊤)) :
    Stacks.Ample.nonvanishingLocus N u ≠ Set.univ := by
  intro hu
  have hamp : Stacks.Ample.IsAmple Y N := (Stacks.AmpleBridge.isAmple_iff_isAmple Y N).2 hN
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    N hamp (Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ g) u
  have htop : Stacks.NonvanishingOpen.nonvanishingOpen Y N u = ⊤ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_top]
    exact hu
  rw [htop] at haff
  have : IsAffine Y := AlgebraicGeometry.isAffine_of_isAffineOpen_top Y haff
  have : IsFinite g := (IsFinite.iff_isProper_and_isAffineHom (f := g)).2 ⟨inferInstance, inferInstance⟩
  have : DiscreteTopology Y := AlgebraicGeometry.discreteTopology_of_isFinite_over_field k g
  have h0 := topologicalKrullDim_zero_of_discreteTopology Y
  rw [hdim] at h0
  exact absurd h0 (by norm_num)

end KLOS.Link.SLE.Gen

end
