module

public import LeanEval.FiveTransitive.ExcGlueG2
public import LeanEval.FiveTransitive.E8Full
public import LeanEval.FiveTransitive.E8Numeric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem exists_adjoint_equiv_E8 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.E8 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧ CharP K q.p ∧
      Nonempty (↥(adjointGroup Tag.E8 K) ≃*
        (TauCeti.CFSGIndex.lie ⟨.E8 q, hv⟩).Group) :=
  exists_adjoint_equiv CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv

/-- Orbit-size bound transported to a faithful action of a group isomorphic to
`adjointGroup Tag.E8 K`. -/
theorem card_ge_of_e8_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Fintype K]
    (ψ : adjointGroup Tag.E8 K →* Perm X) (hinj : Function.Injective ψ) :
    2 * Fintype.card K ^ 45 ≤ Fintype.card X := by
  classical
  letI : MulAction (adjointGroup Tag.E8 K) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := e8_full_orbit_ge (F := K) (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (adjointGroup Tag.E8 K) y).ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`E8(q)` is not the socle.** -/
theorem SocleSetup.not_lie_E8 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .E8 q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hqq⟩ := hd
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .E8 q := hqq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_E8 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.E8 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.E8 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hcard := card_ge_of_e8_equiv ψ hinj
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.E8 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.E8 q) := by
    simp only [CFSG.StandardType.FrameRoute.tmLieOut]
    exact q.exponent_pos
  have hR := h.four_le_pPart ⟨.E8 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderE8, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  exact ExcNumeric.e8_numeric q.prime_p q.exponent_pos h.card_ge
    (by omega) hR

end CFSG.Applications.LeanEval.FiveTransitive
