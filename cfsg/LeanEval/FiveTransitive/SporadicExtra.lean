module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.ExtraspecialOrbit
public import CFSG.Sporadic.Bridge.Catalogue
public import CFSG.RankThree.PartOne.SPOR.OuterM
public import CFSG.Monster.Existence.GMSBridge
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BTwoBLocal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- A faithful copy of an extraspecial 2-group inside `N` forces large degree. -/
theorem SocleSetup.large_degree_of_extraspecial {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (_h : SocleSetup P N)
    {E : Type} [Group E] [Finite E] (ψ : E →* N) (hψ : Function.Injective ψ)
    (hE : CFSG.IsExtraspecialPGroup 2 E) {m : ℕ} (hcard : Nat.card E = 2 ^ (2 * m + 1)) :
    2 ^ (m + 1) ≤ Fintype.card X := by
  let φ : E →* Perm X := P.subtype.comp (N.subtype.comp ψ)
  have hφ : Function.Injective φ := fun a b hab =>
    hψ (Subtype.ext (Subtype.ext hab))
  letI : MulAction E X := MulAction.compHom X φ
  haveI : FaithfulSMul E X := ⟨fun {a b} hab => hφ (Equiv.ext hab)⟩
  obtain ⟨x, hx⟩ := exists_large_orbit_of_extraspecial (X := X) hE hcard
  refine hx.trans ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem SocleSetup.two_pow_thirteen_le_of_leech {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    {G : Type} [Group G] {z : G} (hz : CFSG.Monster.GMS.GMSLeechCentralizer z) (ε : G ≃* N) :
    2 ^ 13 ≤ Fintype.card X := by
  obtain ⟨-, hex, hc, -⟩ := hz
  haveI : Finite (CFSG.pCore 2 (Subgroup.centralizer ({z} : Set G))) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let q := (Subgroup.centralizer ({z} : Set G)).subtype.comp
    (CFSG.pCore 2 (Subgroup.centralizer ({z} : Set G))).subtype
  have hq : Function.Injective q := Subtype.val_injective.comp Subtype.val_injective
  exact h.large_degree_of_extraspecial (m := 12) (ε.toMonoidHom.comp q)
    (ε.injective.comp hq) hex (by rw [hc])

theorem SocleSetup.two_pow_thirteen_le_monster {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (e : N ≃* (TauCeti.CFSGIndex.sporadic .M).Group) : 2 ^ 13 ≤ Fintype.card X := by
  haveI := h.simple
  have e1 : N ≃* CFSG.Blueprint.NativeSporadic.Carrier .M :=
    e.trans (CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .M).some.symm
  obtain ⟨ε⟩ := CFSG.RankThree.PartOne.SPOR.mulEquiv_Gmat_of_simple e1
  exact h.two_pow_thirteen_le_of_leech CFSG.Monster.Existence.gmsLeechCentralizer_xGmat ε.symm

theorem SocleSetup.two_pow_twelve_le_of_pullback {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    {G C : Type} [Group G] [Group C] (f : G →* C) (hf : Function.Injective f) (ε : G ≃* N)
    (E : Subgroup C) [Finite E] (hle : E ≤ f.range) (hE : CFSG.IsExtraspecialPGroup 2 E)
    (hc : Nat.card E = 2 ^ 23) : 2 ^ 12 ≤ Fintype.card X := by
  let ψ0 : (E.comap f) →* E := f.subgroupComap _
  have hb : Function.Bijective ψ0 := by
    refine ⟨fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab)), fun y => ?_⟩
    obtain ⟨b, hb⟩ := hle y.2
    exact ⟨⟨b, by simp [Subgroup.mem_comap, hb]⟩, Subtype.ext hb⟩
  let eqv := MulEquiv.ofBijective ψ0 hb
  haveI : Finite (E.comap f) := Finite.of_injective ψ0 hb.1
  exact h.large_degree_of_extraspecial (m := 11) (ε.toMonoidHom.comp (Subgroup.subtype _))
    (ε.injective.comp Subtype.val_injective)
    (CFSG.Monster.Existence.IsExtraspecialPGroup.of_mulEquiv eqv.symm hE)
    (by rw [Nat.card_congr eqv.toEquiv, hc])

theorem SocleSetup.two_pow_twelve_le_baby {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (e : N ≃* (TauCeti.CFSGIndex.sporadic .B).Group) : 2 ^ 12 ≤ Fintype.card X := by
  have e1 : N ≃* CFSG.Blueprint.NativeSporadic.B :=
    e.trans (CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group .B).some.symm
  have hle : CFSG.Monster.B.Ebar ≤
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.bCbarHom.range := by
    intro x hx
    have hJ := CFSG.Monster.B.Ebar_le_Jbar hx
    rw [← CFSG.HardMathSupport.Timmesfeld.SporadicBalance.map_centralizer_xB] at hJ
    obtain ⟨y, -, rfl⟩ := hJ
    exact ⟨y, rfl⟩
  obtain ⟨hex, hc⟩ := CFSG.Monster.B.Ebar_extraspecial
  haveI : Finite CFSG.Monster.B.Ebar := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  exact h.two_pow_twelve_le_of_pullback _
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.bCbarHom_injective e1.symm _ hle hex hc

end CFSG.Applications.LeanEval.FiveTransitive
