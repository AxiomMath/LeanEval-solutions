module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Lie.TrialityD4.GaussTwSwap
public import LeanEval.Ore.Lie.TrialityD4.RegTw2
public import LeanEval.Ore.Lie.TrialityD4.FixedCard
public import LeanEval.Ore.Lie.G2.Regular
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Steinberg.CentralExt.TrialityClosed
public import CFSG.LieType.Steinberg.TwistedD4.Quasisimple

/-!
# ³D₄(q), `q ≥ q0D4`: Ellers–Gordeev data from the Steinberg model

`U`, `V`, `h` are the images of `Pos`, `Neg`, `h0` under an isomorphism `twistedGroup σ ≃* G`
(`TwistedBridgeAll` for all `q`, centre of `twistedGroup σ` trivial).  The Gauss decomposition is
`d4t_gauss_twisted` (items I2, I3), regularity is `exists_regular_tw` (item I4).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedD4 TauCeti

theorem exists_frobenius_field' (q : PrimePower) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K →+* K),
      Nat.card K = (q.p ^ q.exponent) ^ 3 ∧ (∀ c, σ c = c ^ (q.p ^ q.exponent)) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  refine ⟨GaloisField q.p (q.exponent * 3), inferInstance, inferInstance,
    iterateFrobenius (GaloisField q.p (q.exponent * 3)) q.p q.exponent, ?_, ?_⟩
  · rw [GaloisField.card _ _ (Nat.mul_ne_zero q.exponent_pos.ne' (by norm_num)), pow_mul]
  · intro c
    exact iterateFrobenius_def q.p q.exponent c

/-- **Gauss data on ³D₄(q), `q ≥ 4`** (existential `U V h`; sorried only through I2, I3). -/
theorem trialityD4_gauss_regular_tw (q : PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    (h4 : 4 ≤ q.card)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)] :
    ∃ (U V : Subgroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩))
      (h : ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩),
      (∀ x ∈ U, IsConj (x * h) h) ∧ (∀ z ∈ V, IsConj (h⁻¹ * z) h⁻¹) ∧
      ∀ g : ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩, ∃ x ∈ U, ∃ z ∈ V, IsConj g (x * z) := by
  have hq : q0D4 ≤ q.card := by unfold q0D4; omega
  obtain ⟨K, hKf, hKfin, σ, hK, hσ⟩ := exists_frobenius_field' q
  have hQ : q.card = q.p ^ q.exponent := PrimePower.card_def q
  have hQ2 : 2 ≤ q.p ^ q.exponent := by have := hQ ▸ h4; omega
  have hKq : Nat.card K = q.card ^ TwistTag.D4.order := by
    rw [hK, hQ]; rfl
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv K hKq σ
    (fun x => by rw [hQ]; exact hσ x)
  have hσ3 : ∀ c, σ (σ (σ c)) = c := sigma_three_of_card hK hσ
  set eT := twistedGroupEquivDerived σ (q := q.p ^ q.exponent) hQ2 hK hσ
  have hZtw := CFSG.LieType.Steinberg.CentralExt.TrialityClosed.twistedGroup_center_eq_bot_of_card
    (σ := σ) (q := q.p ^ q.exponent) hQ2 hK hσ
  have hZ : Subgroup.center ↥⁅twistedFixedGroup .D4 K σ, twistedFixedGroup .D4 K σ⁆ = ⊥ :=
    CFSG.SectionRank.center_eq_bot_of_mulEquiv' eT hZtw
  let Φ : twistedGroup σ ≃* ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩ :=
    ((((QuotientGroup.quotientMulEquivOfEq hZ).trans
      (QuotientGroup.quotientBot (G := ↥⁅twistedFixedGroup .D4 K σ,
        twistedFixedGroup .D4 K σ⁆))).trans eT.symm).symm).trans b
  have hcard : Nat.card (fixedField σ) = q.p ^ q.exponent :=
    card_fixedField_eq hQ2 hK hσ
  have hq12 : q0D4 ≤ Nat.card (fixedField σ) := by rw [hcard, ← hQ]; exact hq
  have hq' : q0D4 ≤ Nat.card (fixedField σ) := by unfold q0D4; omega
  have hKc : Nat.card K = Nat.card (fixedField σ) ^ 3 := by rw [hcard, hK]
  have hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ) := fun c => by rw [hcard]; exact hσ c
  have : Finite (fixedField σ) := inferInstance
  have h4' : 4 ≤ q.p ^ q.exponent := hQ ▸ h4
  obtain ⟨h0, hn1, hc1, hn2, hc2⟩ : ∃ h : twistedGroup σ,
      (∀ p ∈ Pos (σ := σ), h * p * h⁻¹ ∈ Pos (σ := σ)) ∧
      (∀ p ∈ Pos (σ := σ), h * p = p * h → p = 1) ∧
      (∀ p ∈ Neg (σ := σ), h * p * h⁻¹ ∈ Neg (σ := σ)) ∧
      (∀ p ∈ Neg (σ := σ), h * p = p * h → p = 1) := by
    rcases (by omega : q.p ^ q.exponent = 4 ∨ 5 ≤ q.p ^ q.exponent) with h | h
    · exact exists_regular_tw4 (fun c => by rw [hσ c, h]) (by rw [hK, h])
    · exact exists_regular_tw' hσ hK h
  have : Finite (twistedGroup σ) := Finite.of_equiv _ Φ.symm.toEquiv
  set G := ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩
  let U : Subgroup G := (Pos (σ := σ)).map Φ.toMonoidHom
  let V : Subgroup G := (Neg (σ := σ)).map Φ.toMonoidHom
  let h : G := Φ h0
  have hUn : ∀ u ∈ U, h * u * h⁻¹ ∈ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨h0 * p * h0⁻¹, hn1 p hp, by simp [h]⟩
  have hUc : ∀ u ∈ U, h * u = u * h → u = 1 := by
    rintro _ ⟨p, hp, rfl⟩ hc
    have : Φ (h0 * p) = Φ (p * h0) := by simpa [h] using hc
    have := hc1 p hp (Φ.injective this)
    simp [this]
  have hVn : ∀ u ∈ V, h * u * h⁻¹ ∈ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨h0 * p * h0⁻¹, hn2 p hp, by simp [h]⟩
  have hVc : ∀ u ∈ V, h * u = u * h → u = 1 := by
    rintro _ ⟨p, hp, rfl⟩ hc
    have : Φ (h0 * p) = Φ (p * h0) := by simpa [h] using hc
    have := hc2 p hp (Φ.injective this)
    simp [this]
  refine ⟨U, V, h, fun x hx => ?_, fun z hz => ?_, fun g => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_regU U h hUn hUc x hx
    exact isConj_iff.2 ⟨y, by group⟩
  · obtain ⟨w, hw, rfl⟩ := exists_regV V h hVn hVc z hz
    exact isConj_iff.2 ⟨w⁻¹, by group⟩
  · by_cases hg1 : Φ.symm g = 1
    · have hg : g = 1 := by simpa using congrArg Φ hg1
      exact ⟨1, one_mem _, 1, one_mem _, by rw [hg]; simp⟩
    · have hgc : Φ.symm g ∉ Subgroup.center (twistedGroup σ) := by
        rw [hZtw]; simpa using hg1
      obtain ⟨kk, V', U', hV', hU', he⟩ := d4t_gauss_twisted_sw hσ3 hq' hKc hFr (Φ.symm g) hgc
      refine ⟨Φ U', ⟨U', hU', rfl⟩, Φ V', ⟨V', hV', rfl⟩, ?_⟩
      have h1 : IsConj (Φ.symm g) (V' * U') := isConj_iff.2 ⟨kk, he⟩
      have h2 : IsConj (V' * U') (U' * V') := isConj_iff.2 ⟨V'⁻¹, by group⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 (h1.trans h2)
      refine isConj_iff.2 ⟨Φ c, ?_⟩
      have := congrArg Φ hc
      simpa using this

end CFSG.LeanEval.Ore.TrialityD4Core
