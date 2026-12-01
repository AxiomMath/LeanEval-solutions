module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.TrialityD4.FixedCard
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Steinberg.CentralExt.TrialityClosed
public import CFSG.LieType.Steinberg.TwistedD4.Quasisimple

/-!
# ³D₄(2): the carrier is `twistedGroup σ` over any `K` with `|K| = 8`, `σ = Frob₂`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedD4 TauCeti
  CFSG.LeanEval.Ore.TrialityD4Core

theorem carrier_equiv_of_card2 (q : PrimePower) (hq : q.card = 2)
    (hv : (.trialityD4 q : LieTypeIndex).Valid)
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 8) (σ : K →+* K) (hσ : ∀ c, σ c = c ^ 2) :
    Nonempty (twistedGroup σ ≃* ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) := by
  have hQ : q.card = q.p ^ q.exponent := PrimePower.card_def q
  have hQ2' : q.p ^ q.exponent = 2 := hQ ▸ hq
  have hQ2 : 2 ≤ q.p ^ q.exponent := hQ2'.ge
  have hKq : Nat.card K = q.card ^ TwistTag.D4.order := by
    rw [hK, hq]; show 8 = 2 ^ 3; norm_num
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ 3 := by rw [hK, hQ2']; norm_num
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv K hKq σ
    (fun x => by rw [hQ, hQ2']; exact hσ x)
  set eT := twistedGroupEquivDerived σ (q := q.p ^ q.exponent) hQ2 hK' (fun c => by rw [hQ2']; exact hσ c)
  have hZtw := CFSG.LieType.Steinberg.CentralExt.TrialityClosed.twistedGroup_center_eq_bot_of_card
    (σ := σ) (q := q.p ^ q.exponent) hQ2 hK' (fun c => by rw [hQ2']; exact hσ c)
  have hZ : Subgroup.center ↥⁅twistedFixedGroup .D4 K σ, twistedFixedGroup .D4 K σ⁆ = ⊥ :=
    CFSG.SectionRank.center_eq_bot_of_mulEquiv' eT hZtw
  exact ⟨((((QuotientGroup.quotientMulEquivOfEq hZ).trans
      (QuotientGroup.quotientBot (G := ↥⁅twistedFixedGroup .D4 K σ,
        twistedFixedGroup .D4 K σ⁆))).trans eT.symm).symm).trans b⟩

theorem isSimple_twisted_of_carrier (q : PrimePower) (hq : q.card = 2)
    (hv : (.trialityD4 q : LieTypeIndex).Valid)
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (K : Type) [Field K] [Finite K] (hK : Nat.card K = 8) (σ : K →+* K) (hσ : ∀ c, σ c = c ^ 2) :
    IsSimpleGroup (twistedGroup σ) := by
  obtain ⟨Φ⟩ := carrier_equiv_of_card2 q hq hv K hK σ hσ
  exact Φ.isSimpleGroup

end CFSG.LeanEval.Ore.TrialityD4Cert2
