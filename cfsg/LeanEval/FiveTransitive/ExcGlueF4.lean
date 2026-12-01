module

public import LeanEval.FiveTransitive.ExcGlueG2
public import LeanEval.FiveTransitive.F4RadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem exists_adjoint_equiv_F4 (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.F4 q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧ CharP K q.p ∧
      Nonempty (↥(adjointGroup Tag.F4 K) ≃*
        (TauCeti.CFSGIndex.lie ⟨.F4 q, hv⟩).Group) :=
  exists_adjoint_equiv CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv

/-- Orbit-size bound transported to a transitive faithful action of a group isomorphic to
`adjointGroup Tag.F4 K`, `char K ≠ 2`. -/
theorem card_ge_of_f4_equiv {X : Type} [Fintype X] [Nonempty X]
    {K : Type} [Field K] [Fintype K] (h2 : ringChar K ≠ 2)
    (ψ : adjointGroup Tag.F4 K →* Perm X) (hinj : Function.Injective ψ) :
    Fintype.card K ^ 8 ≤ Fintype.card X := by
  classical
  letI : MulAction (adjointGroup Tag.F4 K) X := MulAction.compHom X ψ
  obtain ⟨y, hy⟩ := f4_orbit_ge (F := K) h2 (Ω := X) (fun g hg =>
    hinj (by rw [map_one]; ext z; exact hg z))
  refine hy.trans ?_
  calc (MulAction.orbit (adjointGroup Tag.F4 K) y).ncard ≤ (Set.univ : Set X).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **`F4(q)`, `p` odd, is not the socle.** -/
theorem SocleSetup.not_lie_F4_odd {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ q, d.1 = .F4 q)
    (hodd : ∀ q, d.1 = .F4 q → q.p ≠ 2)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  obtain ⟨q, hq⟩ := hd
  have hodd' := hodd q hq
  obtain ⟨idx, hv⟩ := d
  obtain rfl : idx = .F4 q := hq
  obtain ⟨K, _, _, hK, hc, ⟨ADJ⟩⟩ := exists_adjoint_equiv_F4 q hv
  haveI : Fintype K := Fintype.ofFinite K
  have hch : ringChar K = q.p := ringChar.eq K q.p
  have h2 : ringChar K ≠ 2 := by omega
  have hX0 : 0 < Fintype.card X := by have := h.card_ge; omega
  haveI : Nonempty X := Fintype.card_pos_iff.mp hX0
  let φ : adjointGroup Tag.F4 K ≃* N := ADJ.trans e.symm
  let ψ : adjointGroup Tag.F4 K →* Perm X :=
    P.subtype.comp (N.subtype.comp φ.toMonoidHom)
  have hinj : Function.Injective ψ :=
    Subtype.val_injective.comp (Subtype.val_injective.comp φ.injective)
  have hcard := card_ge_of_f4_equiv h2 ψ hinj
  have hKc : Fintype.card K = q.card := by rw [← Nat.card_eq_fintype_card]; exact hK
  rw [hKc, TauCeti.PrimePower.card_def] at hcard
  have hne : (TauCeti.LieTypeIndex.F4 q) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.F4 q) :=
    by simp only [CFSG.StandardType.FrameRoute.tmLieOut]; split <;> simp [q.exponent_pos]
  have hR := h.four_le_pPart ⟨.F4 q, hv⟩ hne hOpos e q.prime_p
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderF4, TauCeti.PrimePower.card_def,
    CFSG.StandardType.FrameRoute.tmLieOut] at hR
  exact ExcNumeric.f4_numeric q.prime_p q.exponent_pos h.card_ge hcard hR

end CFSG.Applications.LeanEval.FiveTransitive
