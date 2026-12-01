module

public import CFSG.LieType.Steinberg.Isogeny.TwistedE6
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeTwistedE6
public import CFSG.Adapters.TauCetiExceptional.TwistedE6Push
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType

/-!
# ²E₆(q): surjection from the Steinberg fixed group onto the TauCeti carrier
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.E6T

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Isogeny CFSG.LieType.Steinberg.Exceptional TauCeti

theorem e6t_bridge (q : TauCeti.PrimePower) (hv : (.twistedE6 q : LieTypeIndex).Valid) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (θ : k →+* k),
      (∀ c, θ (θ c) = c) ∧ Nat.card k = q.card ^ 2 ∧ (∀ c, θ c = c ^ q.card) ∧
      ∃ π : fixedGroup k θ →* ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩,
        Function.Surjective π := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hf : 1 ≤ q.exponent := q.exponent_pos
  have hqc : q.card = q.p ^ q.exponent := TauCeti.PrimePower.card_def q
  have hK2 : Nat.card (GaloisField q.p (2 * q.exponent)) = (q.p ^ q.exponent) ^ 2 := by
    rw [GaloisField.card _ _ (by omega), ← pow_mul, mul_comm]
  have hσ : ∀ x, frobQ q.p q.exponent x = x ^ (q.p ^ q.exponent) := frobQ_apply q.p q.exponent
  obtain ⟨eB⟩ : Nonempty (Blueprint.DerivedCentralQuotient
      (twistedFixedGroup TwistTag.E6 (GaloisField q.p (2 * q.exponent)) (frobQ q.p q.exponent)) ≃*
      TauCeti.ValidLieTypeIndex.Group ⟨.twistedE6 q, hv⟩) := by
    by_cases hq2 : q.p = 2
    · exact CFSG.TauCetiBridge.Even.twistedBridgeEven_twistedE6 q hv hq2 _
        (by rw [hqc]; exact hK2) _ (fun x => by rw [hqc]; exact hσ x)
    · exact CFSG.TauCetiBridge.Twisted.twistedBridge_twistedE6 q hv hq2 _
        (by rw [hqc]; exact hK2) _ (fun x => by rw [hqc]; exact hσ x)
  refine ⟨GaloisField q.p (2 * q.exponent), inferInstance, inferInstance, frobQ q.p q.exponent,
    frobQ_frobQ q.p q.exponent hf, by rw [hK2, hqc], fun c => by rw [hqc]; exact hσ c, ?_⟩
  refine ⟨eB.toMonoidHom.comp ((QuotientGroup.mk' _).comp
    (twistedE6Isogeny q.p q.exponent hf)), ?_⟩
  exact eB.surjective.comp ((QuotientGroup.mk'_surjective _).comp
    (twistedE6Isogeny_surjective q.p q.exponent hf))

end CFSG.LeanEval.Ore.E6T
