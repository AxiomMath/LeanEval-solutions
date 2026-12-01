module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Bridge
public import LeanEval.Ore.Lie.TrialityD4.Cert2.CertOre
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Final

/-!
# Ore's conjecture for `³D₄(q)`, `q < 4`

The small cases: `q = 2` by the kernel-checked 819-point permutation certificate of `TrialityD4.Cert2`,
`q = 3` by the twisted parabolic route (`TrialityD4.RoutePTwQ3Final`).
-/

public section

namespace CFSG.LeanEval.Ore

open TauCeti in
/-- Sub-lemma for `trialityD4`: the small cases `q < 4`. `q = 2` (`³D₄(2)`, order 211341312) reduces to the
819-point certificate `TrialityD4Cert2.cert_ore_AB`; `q = 3` is twisted route P
(`TrialityD4Core.Q3.trialityD4_three`, open only through `deg_witness` (W2)).
Intended route: kernel-checked certificate in a concrete model, or Ellers–Gordeev with a
Singer-type regular element of a non-split torus. -/
theorem trialityD4_small (q : TauCeti.PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hnc : ¬ IsMulCommutative (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩))
    (hq : q.card < 4) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ := by
  have h2 : 2 ≤ q.card := by
    rw [PrimePower.card_def]
    exact (Nat.one_lt_pow q.exponent_pos.ne' q.prime_p.one_lt)
  rcases (by omega : q.card = 2 ∨ q.card = 3) with hq2 | hq3
  · -- `³D₄(2)`: the 819-point certificate (`Cert2/Bridge.lean`).
    exact TrialityD4Cert2.trialityD4_two_of_AB q hq2 hv (TrialityD4Cert2.cert_ore_AB q hq2 hv)
  · -- `³D₄(3)`: twisted route P (`RoutePTwQ3*.lean`); open only through `deg_witness` (W2).
    exact TrialityD4Core.Q3.trialityD4_three q hv hq3

end CFSG.LeanEval.Ore
