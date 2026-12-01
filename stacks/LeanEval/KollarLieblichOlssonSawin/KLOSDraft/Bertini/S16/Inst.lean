module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts

set_option maxSynthPendingDepth 3

/-!
# Invertible modules are finite locally free of rank one

Instance-style helpers for section 16 of the Bertini chain: the typeclass `IsInvertibleModule` is
unfolded to `SheafOfModules.IsInvertible` and shown to give finite local freeness of rank `1`.

## Main results
* `KLOS.Bertini.S16.isInvertible_of_module` : `IsInvertibleModule X M` gives
  `SheafOfModules.IsInvertible`.
* `KLOS.Bertini.S16.flf_one` : an invertible module is finite locally free of rank one.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Ample
universe u
namespace KLOS.Bertini.S16
variable {X : Scheme.{u}} (M : X.Modules) [IsInvertibleModule X M]


theorem isInvertible_of_module : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
  ‹IsInvertibleModule X M›
theorem flf_one : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M 1 := by
  haveI := isInvertible_of_module M
  exact Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_one_of_isInvertible M
end KLOS.Bertini.S16
end
