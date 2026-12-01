module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBoundOfOpenAffineLine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroFirstProjectionProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFamilyNoPunctualSectionsCharNe

set_option maxSynthPendingDepth 3

/-!
# Unconditional Weil II on curves (Deligne 3.2.3), assembled from the closed inputs
used in `LAdicSheaf.weightBound`.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology

namespace RamanujanPetersson

theorem weilIICurveBoundOpenAffineLine_zero : WeilIICurveBoundOpenAffineLine.{0} :=
  weilIICurveBoundOpenAffineLine_of_laumonInputs
    (laumonFibrePurityInput_of_absIrr' laumonFourierLineAbsIrrInput' laumonFourierLineLatticeInput)
    (laumonDegenerationFamilyInput_of_noPunctualSections
      (laumonFamilyNoPunctualSectionsInput'_of_levelZero'
        (laumonFamilyFlatLevelZeroVanishingInput'_of_firstProjection
          laumonFamilyFirstProjectionVanishingInput')))

theorem weilIICurveBound_zero : WeilIICurveBound.{0} :=
  weilIICurveBound_of_openAffineLine weilIICurveBoundOpenAffineLine_zero

end RamanujanPetersson
