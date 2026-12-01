module

public import LeanEval.FiveTransitive.ExcGlueG2
public import LeanEval.FiveTransitive.E6RadData
public import LeanEval.FiveTransitive.ExcNumericSmall

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem exists_adjoint_equiv_E6 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.E6 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧ CharP K q.p ∧
      Nonempty (↥(adjointGroup Tag.E6 K) ≃*
        (TauCeti.CFSGIndex.lie ⟨.E6 q, hv⟩).Group) :=
  exists_adjoint_equiv CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv

/-- Orbit-size bound transported to a faithful action of a group isomorphic to
`adjointGroup Tag.E6 K`. -/
theorem card_ge_of_e6_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Fintype K]
    (ψ : adjointGroup Tag.E6 K →* Perm X) (hinj : Function.Injective ψ) :
    Fintype.card K ^ 11 ≤ Fintype.card X := by
  classical
  letI : MulAction (adjointGroup Tag.E6 K) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := e6_orbit_ge (F := K) (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (adjointGroup Tag.E6 K) y).ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`E6(q)`, `q ∉ {2, 4}`, is not the socle.** -/
theorem SocleSetup.not_lie_E6_big {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .E6 q)
    (hq : ∀ q, d.1 = .E6 q → q.p ≠ 2 ∨ 3 ≤ q.exponent)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hqq⟩ := hd
  have hq' := hq q hqq
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .E6 q := hqq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_E6 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.E6 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.E6 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hcard := card_ge_of_e6_equiv ψ hinj
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.E6 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.E6 q) := by
    simp only [CFSG.StandardType.FrameRoute.tmLieOut]
    have : 0 < Nat.gcd 3 (q.card - 1) := Nat.gcd_pos_of_pos_left _ (by norm_num)
    positivity [q.exponent_pos]
  have hR := h.four_le_pPart ⟨.E6 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderE6, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  exact ExcNumeric.e6_numeric q.prime_p q.exponent_pos hq' h.card_ge hcard hR

/-- **`E6(q)` is not the socle, any `q`.** -/
theorem SocleSetup.not_lie_E6 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .E6 q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hqq⟩ := hd
  by_cases hbig : q.p ≠ 2 ∨ 3 ≤ q.exponent
  · exact h.not_lie_E6_big d ⟨q, hqq⟩ (fun q' hq' => by
      have : q' = q := by
        have := hqq.symm.trans hq'; injection this with h; exact h.symm
      subst this; exact hbig) e
  have hp2 : q.p = 2 := by omega
  have hf : q.exponent = 1 ∨ q.exponent = 2 := by have := q.exponent_pos; omega
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .E6 q := hqq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_E6 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.E6 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.E6 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hcard := card_ge_of_e6_equiv ψ hinj
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def, hp2] at hcard
  have hne : (TauCeti.LieTypeIndex.E6 q) ≠ .tits := by simp
  have hdvd := h.descFactorial_dvd_lie ⟨.E6 q, hv⟩ hne e
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderE6, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut, hp2] at hdvd
  exact ExcNumericSmall.e6_small_numeric hf hcard hdvd

end CFSG.Applications.LeanEval.FiveTransitive
