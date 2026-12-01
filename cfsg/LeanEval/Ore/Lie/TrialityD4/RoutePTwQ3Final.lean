module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Deg
public import LeanEval.Ore.Lie.TrialityD4.ThreeBit10
public import LeanEval.Ore.Lie.TrialityD4.HCover.Final

/-!
# ³D₄(3): Ore, from `d4_levi_bit` (proved), `h_cover` (proved) and `deg_witness` (W2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open TauCeti

theorem bit_hyp : BitHyp := fun _ _ _ _ hσ h1 h2 h3 g => d4_levi_bit hσ h1 h2 h3 g

theorem hcover_all : HCoverAll := fun _ _ _ σ hK hσ S hS hS' =>
  CFSG.LeanEval.Ore.HCover.h_cover σ hK hσ S hS hS'

/-- **³D₄(3) is an Ore group** (modulo `deg_witness`). -/
theorem trialityD4_three (q : PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    (hq3 : q.card = 3) [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ :=
  trialityD4_three_of_bit q hv hq3 bit_hyp hcover_all deg_witness

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
