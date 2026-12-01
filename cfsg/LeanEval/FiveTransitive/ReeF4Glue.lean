module

public import LeanEval.FiveTransitive.F4R12
public import LeanEval.FiveTransitive.ReeF4Num
public import LeanEval.FiveTransitive.LiePPrime
public import LeanEval.FiveTransitive.Hyp
public import CFSG.RankThree.PartTwo.Census.Carrier.ReeF4Catalog
public import CFSG.LieType.Ree.LargeReeModelSchreier
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.AmbientGroup
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Ree CFSG.TauCetiBridge CFSG.TauCetiBridge.ReeF4 TauCeti

-- The transport of the action along the chain of equivalences `N ≃* ²F₄ ≃* native model`
-- (large instance terms for the Ree model) needs more than the default 200000 heartbeats.
set_option maxHeartbeats 2000000 in
/-- **`²F₄(2^(2m+1))`, `m ≥ 1`, is not the socle.** -/
theorem SocleSetup.not_lie_reeF4 {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) (m : ℕ) (hm : 1 ≤ m)
    (hv : (TauCeti.LieTypeIndex.reeF4 m).Valid)
    (e : N ≃* (TauCeti.CFSGIndex.lie ⟨.reeF4 m, hv⟩).Group) : False := by
  classical
  have hfin : ∀ d : ReeF4LieIndex, Finite d.1.fixedField := fun _ => inferInstance
  have hchar : ∀ d : ReeF4LieIndex, CharP d.1.fixedField 2 := fun _ => inferInstance
  have := hfin (ReeF4LieIndex.of m hv)
  have := hchar (ReeF4LieIndex.of m hv)
  have hhalf : (ReeF4LieIndex.of m hv).toSuzukiReeIndex.halfExponent = m :=
    SuzukiReeIndex.halfExponent_reeF4 m hv
  obtain ⟨e₁⟩ := nonempty_candidate_equiv_reeF4 (ReeF4LieIndex.of m hv)
  rw [hhalf] at e₁
  have hK := card_fixedField_reeF4 (ReeF4LieIndex.of m hv)
  rw [hhalf] at hK
  set K := (ReeF4LieIndex.of m hv).1.fixedField with hKdef
  haveI : CharP K ReeTag.F4.prime := ‹CharP K 2›
  let e' := (e.trans e₁).trans (nativeModelEquiv m).symm
  obtain ⟨E⟩ := ReeTag.nonempty_derivedCentralQuotient_mulEquiv_reeGamma (K := K) (a := m) hm hK
  let Eg : N ≃* ReeTag.F4.reeGamma K m :=
    (e'.trans (by rw [ReeTag.reeGamma_eq_reeFixedGroup]; exact MulEquiv.refl _)).trans E
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite (ReeTag.F4.reeGamma K m) := Finite.of_equiv N Eg.toEquiv
  letI : MulAction (ReeTag.F4.reeGamma K m) X := MulAction.compHom X Eg.symm.toMonoidHom
  have hfaith : ∀ g : ReeTag.F4.reeGamma K m, (∀ y : X, g • y = y) → g = 1 := by
    intro g hg
    apply Eg.symm.injective
    rw [map_one]
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact hg x
  obtain ⟨y, hy⟩ := F4Ree.reeF4_orbit_ge (a := m) hK hfaith (Ω := X)
  have hX : Nat.card K ^ 4 * 2 ≤ Fintype.card X := by
    have h1 : (orbit (ReeTag.F4.reeGamma K m) y).ncard ≤ Fintype.card X := by
      calc (orbit (ReeTag.F4.reeGamma K m) y).ncard ≤ (Set.univ : Set X).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
        _ = Fintype.card X := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  have hne : (TauCeti.LieTypeIndex.reeF4 m) ≠ .tits := by simp
  have hOpos : 0 < CFSG.StandardType.FrameRoute.tmLieOut (TauCeti.LieTypeIndex.reeF4 m) := by
    simp [CFSG.StandardType.FrameRoute.tmLieOut]
  have hR := h.four_le_pPart ⟨.reeF4 m, hv⟩ hne hOpos e Nat.prime_two
  simp only [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.Open.orderTwistedF4, CFSG.StandardType.FrameRoute.tmLieOut] at hR
  rw [hK] at hX
  exact ExcNumeric.reeF4_numeric (f := 2 * m + 1) (by omega) h.card_ge (by omega) hR

end CFSG.Applications.LeanEval.FiveTransitive
