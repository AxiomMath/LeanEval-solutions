module

public import LeanEval.FiveTransitive.ExcGlueG2
public import LeanEval.FiveTransitive.E6TwRadFinal
public import LeanEval.FiveTransitive.ExcNumericSmall
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeTwistedE6
public import CFSG.Adapters.TauCetiExceptional.TwistedE6Push
public import CFSG.Adapters.CatalogueFieldBridges.Exceptional
public import CFSG.LieType.Chevalley.GraphFixedParameterFields

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem nonempty_catEquiv_graphFixedRootGroup_twistedE6
    {q : TauCeti.PrimePower} (hv : (TauCeti.LieTypeIndex.twistedE6 q).Valid)
    {K : Type} [Field K] [Finite K] (hK : Nat.card K = q.card ^ 2) (σ : K ≃+* K)
    (hσ : ∀ c, σ c = c ^ q.card) :
    Nonempty ((TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.twistedE6 q, hv⟩).Group ≃*
      ↥(graphFixedRootGroup TwistTag.E6 K σ.toRingHom)) := by
  have hσ' : ∀ c, σ.toRingHom c = c ^ q.card := fun c => hσ c
  have hσ'' : ∀ c, σ.toRingHom c = c ^ (q.p ^ q.exponent) := fun c => by
    rw [hσ' c, TauCeti.PrimePower.card_def]
  have hord : TwistTag.E6.order = 2 := by decide
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ TwistTag.E6.order := by
    rw [hK, TauCeti.PrimePower.card_def, hord]
  have hK2 : Nat.card K = q.card ^ TwistTag.E6.order := by rw [hK, hord]
  obtain ⟨φ⟩ : Nonempty (CFSG.Blueprint.DerivedCentralQuotient
      (twistedFixedGroup TwistTag.E6 K σ.toRingHom) ≃*
      (TauCeti.CFSGIndex.lie ⟨TauCeti.LieTypeIndex.twistedE6 q, hv⟩).Group) := by
    by_cases h2 : q.p = 2
    · exact CFSG.TauCetiBridge.Even.twistedBridgeEven_twistedE6 q hv h2 K hK2 σ.toRingHom hσ'
    · exact CFSG.TauCetiBridge.Twisted.twistedBridge_twistedE6 q hv h2 K hK2 σ.toRingHom hσ'
  have hperf := finite_fixed_root_group_perfect TwistTag.E6 q.prime_p q.exponent_pos K hK'
    σ.toRingHom hσ''
  have hZ := CFSG.LieType.Chevalley.center_graphFixedRootGroup_eq_bot (t := TwistTag.E6) (K := K)
    (σ := (σ : K →+* K)) (σ : K →+* K).surjective
  obtain ⟨ψ⟩ := CFSG.LieType.SeitzGeneration.nonempty_derivedCentralQuotient_equiv
    (twistedFixedGroup TwistTag.E6 K σ.toRingHom) (graphFixedRootGroup TwistTag.E6 K σ.toRingHom)
    hperf.2.2.1 hZ
  exact ⟨φ.symm.trans ψ⟩

theorem exists_graphFixed_equiv_twistedE6 (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedE6 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K), Nat.card K = q.card ^ 2 ∧
      (∀ c, σ c = c ^ q.card) ∧
      Nonempty (↥(graphFixedRootGroup TwistTag.E6 K σ.toRingHom) ≃*
        (TauCeti.CFSGIndex.lie ⟨.twistedE6 q, hv⟩).Group) := by
  obtain ⟨K, _, _, hK, -⟩ := CFSG.LieType.SeitzGeneration.exists_field_pow q (m := 2) (by norm_num)
  have hK' : Nat.card K = (q.p ^ q.exponent) ^ TwistTag.E6.order := by
    rw [hK, TauCeti.PrimePower.card_def, show TwistTag.E6.order = 2 by decide]
  obtain ⟨σ, hσ, -⟩ := finite_graph_field_parameter_fields TwistTag.E6 q.prime_p q.exponent_pos K hK'
  have hσ' : ∀ c, σ c = c ^ q.card := fun c => by
    rw [TauCeti.PrimePower.card_def]; exact hσ c
  obtain ⟨e⟩ := nonempty_catEquiv_graphFixedRootGroup_twistedE6 hv hK σ hσ'
  exact ⟨K, inferInstance, inferInstance, σ, hK, hσ', ⟨e.symm⟩⟩

theorem card_ge_of_e6tw_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Finite K] (σ : K ≃+* K) {q : ℕ} (hq : 2 ≤ q)
    (hK : Nat.card K = q ^ 2) (hσ : ∀ c, σ c = c ^ q)
    (ψ : graphFixedRootGroup TwistTag.E6 K σ.toRingHom →* Perm X) (hinj : Function.Injective ψ) :
    q ^ 11 ≤ Fintype.card X := by
  classical
  letI : MulAction (graphFixedRootGroup TwistTag.E6 K σ.toRingHom) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := e6tw_orbit_ge σ hq hK hσ (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (graphFixedRootGroup TwistTag.E6 K σ.toRingHom) y).ncard
      ≤ (Set.univ : Set X).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`²E6(q)` is not the socle.** -/
theorem SocleSetup.not_lie_E6tw {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .twistedE6 q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hqq⟩ := hd
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .twistedE6 q := hqq
  obtain ⟨K, _, _, σ, hK, hσ, ⟨ADJ⟩⟩ := exists_graphFixed_equiv_twistedE6 q hv
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : graphFixedRootGroup TwistTag.E6 K σ.toRingHom ≃* N := ADJ.trans e.symm
  let ψ : graphFixedRootGroup TwistTag.E6 K σ.toRingHom →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hq2 : 2 ≤ q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact (q.prime_p.two_le).trans (Nat.le_self_pow q.exponent_pos.ne' _)
  have hcard := card_ge_of_e6tw_equiv σ hq2 hK hσ ψ hinj
  rw [TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.twistedE6 q) ≠ .tits := by simp
  by_cases hbig : q.p ≠ 2 ∨ 3 ≤ q.exponent
  · have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.twistedE6 q) := by
      simp only [CFSG.StandardType.FrameRoute.tmLieOut]
      have : 0 < Nat.gcd 3 (q.card + 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
      positivity [q.exponent_pos]
    have hR := h.four_le_pPart ⟨.twistedE6 q, hv⟩ hne hOpos e q.prime_p
    simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
      CFSG.Open.orderTwistedE6, TauCeti.PrimePower.card_def,
      CFSG.StandardType.FrameRoute.tmLieOut] at hR
    exact ExcNumeric.twistedE6_numeric q.prime_p q.exponent_pos hbig h.card_ge hcard hR
  · have hp2 : q.p = 2 := by omega
    have hf : q.exponent = 1 ∨ q.exponent = 2 := by have := q.exponent_pos; omega
    rw [hp2] at hcard
    have hdvd := h.descFactorial_dvd_lie ⟨.twistedE6 q, hv⟩ hne e
    simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
      CFSG.Open.orderTwistedE6, TauCeti.PrimePower.card_def,
      CFSG.StandardType.FrameRoute.tmLieOut, hp2] at hdvd
    exact ExcNumericSmall.twistedE6_small_numeric hf hcard hdvd

end CFSG.Applications.LeanEval.FiveTransitive
