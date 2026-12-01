module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.TrialityD4.GaussFinal

/-!
# Ellers–Gordeev data for `³D₄(q)`, `q ≥ 4`

Transports the Steinberg-model Gauss decomposition of `TrialityD4.GaussFinal` to the TauCeti carrier:
unipotent subgroups `U`, `V` and an element `h` such that every conjugacy class meets `U * V` and
`h` is conjugate to `x * h`, `h⁻¹ * z` (`trialityD4_gauss_regular`).
-/

public section

namespace CFSG.LeanEval.Ore

set_option synthInstance.maxHeartbeats 200000 in
open TauCeti in
/-- Ellers–Gordeev data on `³D₄(q)`, `q ≥ 4`, from the Steinberg-model Gauss step
(`TrialityD4/GaussFinal.lean`; sorried only through `d4t_inv0`, item I3). -/
theorem trialityD4_gauss_regular (q : TauCeti.PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    (hq : 4 ≤ q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)) :
    ∃ (U V : Subgroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩))
      (h : ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩),
      (∀ x ∈ U, IsConj (x * h) h) ∧ (∀ z ∈ V, IsConj (h⁻¹ * z) h⁻¹) ∧
      ∀ g : ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩, ∃ x ∈ U, ∃ z ∈ V, IsConj g (x * z) :=
  TrialityD4Core.trialityD4_gauss_regular_tw q hv hq

end CFSG.LeanEval.Ore
