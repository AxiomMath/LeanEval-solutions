module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.GFDQ
public import StacksFrontier.AlgebraicGeometry.AmpleQuasiAffinePullback.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePullback.QuasiAffineUnitIso
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleZeroSupport
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion

set_option maxSynthPendingDepth 3

/-!
# Finite fibres of morphisms with ample pullback

Part of the Bertini decomposition (the "GFD" fibre argument). Invertible sheaves on the spectrum
of a residue field are trivial; the residue-field map of a separated scheme is affine; and a
proper morphism `ψ : Y ⟶ P` such that the pullback of an invertible `N` is ample on `Y` has finite
fibres.

## Main results
* `KLOS.Ji.GFD.nonempty_iso_unit_residueField` : an invertible module on `Spec κ(y)` is isomorphic to the unit.
* `KLOS.Ji.GFD.isAffineHom_fromSpecResidueField` : `Spec κ(y) → P` is affine for separated `P`.
* `KLOS.Ji.GFD.finite_preimage_singleton_of_ample` : fibres of `ψ` are finite.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Stacks.Ample

universe u

namespace KLOS.Ji.GFD

open RingedSpaceModuleAdjunction

/-- An invertible module on the spectrum of a field is trivial (here for any `Spec` of a field
given as the residue field of a point). -/
theorem nonempty_iso_unit_residueField {P : Scheme.{u}} (y : P) (M : (Spec (P.residueField y)).Modules)
    [IsInvertibleModule _ M] : Nonempty (M ≅ unitModule (Spec (P.residueField y))) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Spec (CommRingCat.of (P.residueField y))).presheaf
      (Spec (CommRingCat.of (P.residueField y))).ringCatSheaf.2 M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 ‹_›
  refine @AlgebraicGeometry.nonempty_iso_unit_of_isInvertible_spec_isLocalRing
    (P.residueField y) _ ?_ M ?_
  · exact inferInstanceAs (IsLocalRing (IsLocalRing.ResidueField (P.presheaf.stalk y)))
  · exact this

variable {Y P : Scheme.{u}} (ψ : Y ⟶ P) (y : P)

theorem isAffineHom_fromSpecResidueField [P.IsSeparated] : IsAffineHom (P.fromSpecResidueField y) := by
  have : IsAffineHom (P.fromSpecResidueField y ≫ terminal.from P) := by
    rw [terminal.comp_from]; infer_instance
  exact IsAffineHom.of_comp _ (terminal.from P)

theorem finite_preimage_singleton_of_ample [IsProper ψ] [P.IsSeparated] (N : P.Modules)
    [IsInvertibleModule P N] (L' : Y.Modules) [IsInvertibleModule Y L'] (hL : IsAmple Y L')
    (θ : (Scheme.Modules.pullback ψ).obj N ≅ L') : (ψ ⁻¹' {y}).Finite := by
  set F := ψ.fiber y with hF
  set ι := ψ.fiberι y with hι
  set g := ψ.fiberToSpecResidueField y with hg
  set c := P.fromSpecResidueField y with hc
  haveI : IsAffineHom c := isAffineHom_fromSpecResidueField y
  haveI : IsAffineHom ι := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback ψ c).flip ‹IsAffineHom c›
  haveI : IsProper g := inferInstanceAs (IsProper (pullback.snd ψ c))
  haveI : IsInvertibleModule F ((modulePullback ι.toLRSHom.toShHom).obj L') :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι L'
  have hAmp : IsAmple F ((modulePullback ι.toLRSHom.toShHom).obj L') :=
    Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom ι L' hL
  haveI : IsInvertibleModule (Spec (P.residueField y)) ((Scheme.Modules.pullback c).obj N) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback c N
  obtain ⟨e0⟩ := nonempty_iso_unit_residueField y ((Scheme.Modules.pullback c).obj N)
  let e : (modulePullback ι.toLRSHom.toShHom).obj L' ≅ unitModule F :=
    ((Scheme.Modules.pullback ι).mapIso θ.symm ≪≫ (Scheme.Modules.pullbackComp ι ψ).app N ≪≫
      (Scheme.Modules.pullbackCongr (ψ.fiber_fac y)).app N ≪≫
      ((Scheme.Modules.pullbackComp g c).app N).symm) ≪≫
    Stacks.AmplePullback.modulePullbackIsoUnitModule g _ e0
  have hU : IsAmple F (unitModule F) := (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp hAmp
  haveI : F.IsQuasiAffine := isQuasiAffine_of_isAmple_unitModule F hU
  haveI : IsProper (show F ⟶ Spec (.of (P.residueField y)) from g) := ‹IsProper g›
  haveI : Finite F := finite_of_quasiAffine_proper (K := P.residueField y) g
  haveI : Finite (ψ ⁻¹' {y}) := Finite.of_equiv _ (ψ.fiberHomeo y).toEquiv
  exact Set.toFinite _

end KLOS.Ji.GFD

end
