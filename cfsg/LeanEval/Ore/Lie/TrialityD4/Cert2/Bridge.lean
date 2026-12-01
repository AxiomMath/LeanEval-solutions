module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Rho
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Glue
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Carrier
public import CFSG.HardMathSupport.Seitz.TrialityEven.TwoThree

/-! **The ³D₄(2) bridge.** The carrier `³D₄(2)` is Ore as soon as the explicit permutation group
`⟨permA, permB⟩ ≤ Perm (Fin 819)` is; and that group has order at most `211341312`
(the hypothesis `hle` of CertKit's `GpFacts.ofDecomp`). -/

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open TauCeti CFSG.Quasithin CFSG.LieType.Steinberg.TwistedD4
open scoped commutatorElement

theorem image_gens8 (ρ : twistedGroup σ8 →* Equiv.Perm (Fin 819))
    (hρ : ∀ k, ρ (gens8 k) = permOf k) : ρ '' Set.range gens8 = Set.range permOf := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hρ)

theorem p_e_of_card {q : PrimePower} (hq : q.card = 2) : q.p = 2 ∧ q.exponent = 1 := by
  have h : q.p ^ q.exponent = 2 := (PrimePower.card_def q) ▸ hq
  exact (Nat.prime_two.pow_eq_iff).1 h

/-- `|⟨permA, permB⟩| ≤ |³D₄(2)| = 211341312`. -/
theorem card_closure_AB_le (q : PrimePower) (hq : q.card = 2)
    (hv : (LieTypeIndex.trialityD4 q).Valid) :
    Nat.card (Subgroup.closure {permA, permB}) ≤ 211341312 := by
  obtain ⟨ρ, hρ⟩ := exists_rho
  obtain ⟨Φ⟩ := carrier_equiv_of_card2 q hq hv GF8 card_GF8 σ8 σ8_apply
  obtain ⟨hp, he⟩ := p_e_of_card hq
  obtain ⟨Ψ, hcard⟩ := CFSG.HardMathSupport.Seitz.TrialityEven.exists_equiv_trialityGroup8 hp he hv
  have : Finite trialityGroup8 := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have : Finite (twistedGroup σ8) := Finite.of_equiv _ (Φ.trans Ψ).symm.toEquiv
  have hcl : Subgroup.closure {permA, permB} = ρ.range := by
    rw [← closure_permOf_eq, ← image_gens8 ρ hρ, ← MonoidHom.map_closure, closure_gens8,
      ← MonoidHom.range_eq_map]
  rw [hcl, ← hcard, ← Nat.card_congr (Φ.trans Ψ).toEquiv]
  exact Nat.card_le_card_of_surjective _ ρ.rangeRestrict_surjective

/-- **Bridge.** `³D₄(2)` is Ore if the permutation group `⟨permA, permB⟩` is. -/
theorem trialityD4_two_of_AB (q : PrimePower) (hq : q.card = 2)
    (hv : (LieTypeIndex.trialityD4 q).Valid)
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩)]
    (hOre : commutatorSet (Subgroup.closure {permA, permB}) = Set.univ) :
    commutatorSet (ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) = Set.univ := by
  obtain ⟨ρ, hρ⟩ := exists_rho
  have := isSimple_twisted_of_carrier q hq hv GF8 card_GF8 σ8 σ8_apply
  have hT : commutatorSet (twistedGroup σ8) = Set.univ :=
    ore_of_perm_model (Set.range gens8) closure_gens8 ρ
      ⟨gens8 0, ⟨0, rfl⟩, by rw [hρ]; exact permOf_zero_ne_one⟩ _
      (by rw [image_gens8 ρ hρ, closure_permOf_eq]) hOre
  obtain ⟨Φ⟩ := carrier_equiv_of_card2 q hq hv GF8 card_GF8 σ8 σ8_apply
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 (hT ▸ Set.mem_univ (Φ.symm g))
  refine mem_commutatorSet_iff.2 ⟨Φ a, Φ b, ?_⟩
  rw [← map_commutatorElement, hab, MulEquiv.apply_symm_apply]

end CFSG.LeanEval.Ore.TrialityD4Cert2
