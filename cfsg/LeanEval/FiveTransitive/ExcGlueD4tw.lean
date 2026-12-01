module

public import LeanEval.FiveTransitive.ExcGlueG2
public import LeanEval.FiveTransitive.D4TwRadFinal
public import CFSG.Adapters.CatalogueFieldBridges.Exceptional
public import CFSG.LieType.Chevalley.GraphFixedParameterFields

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem exists_graphFixed_equiv_trialityD4 (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K), Nat.card K = q.card ^ 3 ∧
      (∀ c, σ c = c ^ q.card) ∧
      Nonempty (↥(graphFixedRootGroup TwistTag.D4 K σ.toRingHom) ≃*
        (TauCeti.CFSGIndex.lie ⟨.trialityD4 q, hv⟩).Group) := by
  obtain ⟨K, _, _, hK, -⟩ := CFSG.LieType.SeitzGeneration.exists_field_pow q (m := 3) (by norm_num)
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ TwistTag.D4.order := by
    rw [hK, TauCeti.PrimePower.card_def, show TwistTag.D4.order = 3 by decide]
  obtain ⟨σ, hσ, -⟩ := finite_graph_field_parameter_fields TwistTag.D4 q.prime_p q.exponent_pos K hK'
  have hσ' : ∀ c, σ c = c ^ q.card := fun c => by
    rw [TauCeti.PrimePower.card_def]; exact hσ c
  obtain ⟨e⟩ := CFSG.Adapters.CatalogueFieldBridges.nonempty_catEquiv_graphFixedRootGroup_trialityD4 hv hK σ hσ'
  exact ⟨K, inferInstance, inferInstance, σ, hK, hσ', ⟨e.symm⟩⟩

theorem card_ge_of_d4tw_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 3) (hσ : ∀ c, σ c = c ^ q)
    (ψ : graphFixedRootGroup TwistTag.D4 K σ.toRingHom →* Perm X) (hinj : Function.Injective ψ) :
    q ^ 5 ≤ Fintype.card X := by
  classical
  letI : MulAction (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := d4tw_orbit_ge σ hq hK hσ (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) y).ncard
      ≤ (Set.univ : Set X).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`³D4(q)` is not the socle.** -/
theorem SocleSetup.not_lie_D4tw {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .trialityD4 q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hqq⟩ := hd
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .trialityD4 q := hqq
  obtain ⟨K, _, _, σ, hK, hσ, ⟨ADJ⟩⟩ := exists_graphFixed_equiv_trialityD4 q hv
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : graphFixedRootGroup TwistTag.D4 K σ.toRingHom ≃* N := ADJ.trans e.symm
  let ψ : graphFixedRootGroup TwistTag.D4 K σ.toRingHom →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hq2 : 2 ≤ q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact (q.prime_p.two_le).trans (Nat.le_self_pow q.exponent_pos.ne' _)
  have hcard := card_ge_of_d4tw_equiv σ hq2 hK hσ ψ hinj
  rw [TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.trialityD4 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.trialityD4 q) := by
    simp only [CFSG.StandardType.FrameRoute.tmLieOut]
    exact Nat.mul_pos (by norm_num) q.exponent_pos
  have hR := h.four_le_pPart ⟨.trialityD4 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderTrialityD4, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  exact ExcNumeric.trialityD4_numeric q.prime_p q.exponent_pos h.card_ge hcard hR

end CFSG.Applications.LeanEval.FiveTransitive
