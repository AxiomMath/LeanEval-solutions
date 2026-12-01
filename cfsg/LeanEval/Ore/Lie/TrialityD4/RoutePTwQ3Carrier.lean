module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Assembly
public import LeanEval.Ore.Lie.TrialityD4.GaussFinal

/-!
# ³D₄(3): Ore from the `q = 3` Gauss step and the `H`-cover

`trialityD4_three_of_gaussQ3_and_cover`: if the Gauss step `GaussQ3Hyp` (statement of
`gaussQ3_levi`) and the `H`-cover `HCoverAll` (statement of `h_cover`) hold, every element of the
carrier group of `³D₄(3)` is a commutator.  Transfer from `twistedGroup σ` as in `GaussFinal.lean`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedD4
  TauCeti

/-- the statement of `gaussQ3_levi` -/
@[expose] def GaussQ3Hyp : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (σ : K →+* K) (hσ : ∀ c, σ (σ (σ c)) = c),
    Nat.card (fixedField σ) = 3 → (∀ c, σ c = c ^ Nat.card (fixedField σ)) →
    Nat.card K = Nat.card (fixedField σ) ^ 3 → ∀ g : twistedGroup σ,
    g ∉ Subgroup.center (twistedGroup σ) →
    (∃ kk x ℓ y : twistedGroup σ, ∃ S : Matrix.SpecialLinearGroup (Fin 2) K,
      x ∈ NegRad (σ := σ) ⟨1, by decide⟩ ∧ y ∈ Rad (σ := σ) ⟨1, by decide⟩ ∧
      ℓ = rho hσ ⟨1, by decide⟩ S ∧ S ≠ -1 ∧
      (S = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 2) ∧
      kk * g * kk⁻¹ = x * ℓ * y) ∨ g ∈ commutatorSet (twistedGroup σ)

/-- the statement of `h_cover` -/
@[expose] def HCoverAll : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (σ : K →+* K), Nat.card K = 27 → (∀ c, σ c = c ^ 3) →
    HCoverHyp σ

theorem neg_one_not_square_27 {K : Type} [Field K] [Finite K] (hK : Nat.card K = 27) :
    ¬ IsSquare (-1 : K) := by
  classical
  haveI := Fintype.ofFinite K
  rw [FiniteField.isSquare_neg_one_iff, ← Nat.card_eq_fintype_card, hK]
  decide

theorem two_ne_zero_of_not_square {K : Type} [Field K] (h : ¬ IsSquare (-1 : K)) : (2 : K) ≠ 0 :=
  fun h2 => h ⟨1, by linear_combination -h2⟩

/-- **³D₄(3) from the Gauss step and the `H`-cover.** -/
theorem trialityD4_three_of_gaussQ3_and_cover (q : PrimePower)
    (hv : (.trialityD4 q : LieTypeIndex).Valid) (hq3 : q.card = 3)
    [Finite (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hG : GaussQ3Hyp) (hC : HCoverAll) :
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
  have hpt : ∀ g : twistedGroup σ, g ∈ commutatorSet (twistedGroup σ) := by
    intro g
    by_cases hgc : g ∈ Subgroup.center (twistedGroup σ)
    · rw [hZtw, Subgroup.mem_bot] at hgc
      exact ⟨1, 1, by rw [hgc, commutatorElement_one_left]⟩
    · exact q3_mem_commutatorSet hσ3 hneg (two_ne_zero_of_not_square hneg) (hC K σ hK27 hσ') g
        (hG K σ hσ3 (by rw [hcard, hQ3]) (fun c => by rw [hcard]; exact hσ c)
          (by rw [hcard, hK]) g hgc)
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨a, c, hac⟩ := hpt (Φ.symm g)
  refine ⟨Φ a, Φ c, ?_⟩
  rw [← map_commutatorElement, hac, MulEquiv.apply_symm_apply]

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
