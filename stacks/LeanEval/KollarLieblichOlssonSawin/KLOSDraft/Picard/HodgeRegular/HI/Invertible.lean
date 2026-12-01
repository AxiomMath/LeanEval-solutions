module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Intersect2
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree

set_option maxSynthPendingDepth 3

/-!
# Twists of invertible sheaves are invertible (cluster `HI`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

variable {Y : Scheme.{u}}

theorem isInvertible_twistList {r : ℕ} (L : Fin r → Y.Modules)
    [∀ i, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L i)] (e : Fin r → ℤ)
    (l : List (Fin r)) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (twistList L e l M) := by
  induction l generalizing M with
  | nil => exact ‹_›
  | cons i t ih =>
    have hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L i) :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
    have hp : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
        (Stacks.SheafOfModules.Invertible.tensorPower Y.presheaf Y.ringCatSheaf.2 (L i) (e i)) :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
        (Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _)
    have hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
    exact @ih _ ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _))

theorem isInvertible_twistedSheaf_unit {r : ℕ} (L : Fin r → Y.Modules)
    [∀ i, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (L i)] (e : Fin r → ℤ) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (twistedSheaf (SheafOfModules.unit Y.ringCatSheaf) L e) := by
  have hu : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      (SheafOfModules.unit Y.ringCatSheaf) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
      (Stacks.SheafOfModules.isInvertible_unit _ _)
  exact isInvertible_twistList L e (List.finRange r) _

instance isInvertible_unit_mod :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (SheafOfModules.unit Y.ringCatSheaf) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_unit _ _)

instance isInvertible_dualModule (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Duality.dualModule L) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf _ _ _)

instance isInvertible_tensorModule (L N : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N] :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Duality.tensorModule L N) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ _)

end KLOS.HI

end
