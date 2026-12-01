module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Transv
public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Carrier

/-!
# ³D₄(3): Ore from `d4_levi_bit`, the `H`-cover and the two degenerate-core data

`trialityD4_three_of_bit`: case split on the Levi core `S` of the Gauss step `BitHyp`
(statement of `d4_levi_bit`):
* `S` nondegenerate (`S ≠ -1`, `S = 1 ∨ tr S ≠ 2`): the `H`-cover `HCoverAll` (`datum_of_cover`);
* `S = -1`, `S` a transvection: the data `DegHyp` for `-1` and `u(1)` (`datum_transv`).
No `CoreRepair`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedD4
  TauCeti

/-- the statement of `d4_levi_bit` -/
@[expose] def BitHyp : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (σ : K →+* K) (hσ : ∀ c, σ (σ (σ c)) = c),
    Nat.card (fixedField σ) = 3 → (∀ c, σ c = c ^ 3) → Nat.card K = 27 → ∀ g : twistedGroup σ,
    ∃ kk x y : twistedGroup σ, ∃ S : Matrix.SpecialLinearGroup (Fin 2) K,
      x ∈ NegRad (σ := σ) ⟨1, by decide⟩ ∧ y ∈ Rad (σ := σ) ⟨1, by decide⟩ ∧
      kk * g * kk⁻¹ = x * rho hσ ⟨1, by decide⟩ S * y

/-- the degenerate-core data (W2's witnesses: `ω`-fusion) -/
@[expose] def DegHyp : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (σ : K →+* K) (hσ : ∀ c, σ (σ (σ c)) = c),
    Nat.card (fixedField σ) = 3 → (∀ c, σ c = c ^ 3) → Nat.card K = 27 →
    CoverDatum hσ (-1) ∧ CoverDatum hσ (uSL (1 : K))

theorem trialityD4_three_of_pointwise (q : PrimePower)
    (hv : (.trialityD4 q : LieTypeIndex).Valid) (hq3 : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hpt0 : ∀ (K : Type) [Field K] [Finite K] (σ : K →+* K) (hσ : ∀ c, σ (σ (σ c)) = c),
      Nat.card (fixedField σ) = 3 → (∀ c, σ c = c ^ 3) → Nat.card K = 27 →
      ∀ g : twistedGroup σ, g ∈ commutatorSet (twistedGroup σ)) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ := by
  obtain ⟨K, hKf, hKfin, σ, hK, hσ⟩ := exists_frobenius_field' q
  have hQ : q.card = q.p ^ q.exponent := PrimePower.card_def q
  have hQ3 : q.p ^ q.exponent = 3 := hQ ▸ hq3
  have hQ2 : 2 ≤ q.p ^ q.exponent := by omega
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
  have hcard : Nat.card (fixedField σ) = q.p ^ q.exponent := card_fixedField_eq hQ2 hK hσ
  have hK27 : Nat.card K = 27 := by rw [hK, hQ3]; norm_num
  have hσ' : ∀ c, σ c = c ^ 3 := fun c => by rw [hσ c, hQ3]
  have hneg := neg_one_not_square_27 hK27
  have hpt := hpt0 K σ hσ3 (by rw [hcard, hQ3]) hσ' hK27
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨a, c, hac⟩ := hpt (Φ.symm g)
  refine ⟨Φ a, Φ c, ?_⟩
  rw [← map_commutatorElement, hac, MulEquiv.apply_symm_apply]


/-- **³D₄(3) from the Gauss bit, the `H`-cover and the degenerate data.** -/
theorem trialityD4_three_of_bit (q : PrimePower) (hv : (.trialityD4 q : LieTypeIndex).Valid)
    (hq3 : q.card = 3) [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hB : BitHyp) (hC : HCoverAll) (hD : DegHyp) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ := by
  refine trialityD4_three_of_pointwise q hv hq3 fun K _ _ σ hσ h1 h2 h3 g => ?_
  have hneg := neg_one_not_square_27 h3
  have h2K := two_ne_zero_of_not_square hneg
  obtain ⟨kk, x, y, S, hx, hy, he⟩ := hB K σ hσ h1 h2 h3 g
  obtain ⟨hm1, hu1⟩ := hD K σ hσ h1 h2 h3
  refine datum_mem hσ ?_ hx hy he
  by_cases hS : S = -1
  · rw [hS]; exact hm1
  by_cases hS' : S = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 2
  · obtain ⟨M, N, hM, hN, hF, hSM⟩ := hC K σ h3 h2 S hS hS'
    exact datum_of_cover hσ hneg h2K hM hN hF hSM
  · push Not at hS'
    exact datum_transv hσ hu1 hS'.1 hS'.2

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
