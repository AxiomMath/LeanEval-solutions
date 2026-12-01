module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.LieSzFrob
public import LeanEval.FiveTransitive.LieSzArith
public import CFSG.RankThree.PartTwo.Sec4.Census.BridgeSuzuki
public import CFSG.LocalAnalysis.StandardType.GGTorusMaxOutProved
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import CFSG.Permutation.FiveTransitive.Reduction

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Blueprint CFSG.LieType.Ree

/-- **Suzuki groups.** `Sz(2^(2m+1))`, `m ≥ 1`, is not the socle: the `Z₀ ⋊ T`-orbit bound gives
`n ≥ q`, and the odd part of `(n)_5 ∣ |Aut N|` is too small. -/
theorem SocleSetup.not_lie_suzuki {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) (m : ℕ) (hm : 1 ≤ m)
    (hv : (TauCeti.LieTypeIndex.suzuki m).Valid)
    (e : N ≃* (TauCeti.CFSGIndex.lie ⟨.suzuki m, hv⟩).Group) : False := by
  classical
  obtain ⟨-, a, ha, K, instF, instFin, hf, hK, ⟨eG⟩⟩ :=
    CFSG.RankThree.PartTwo.Sec4.Census.suzukiModel_of_index m hv
  have hma : a = m := by omega
  subst hma
  have hK' : Nat.card K = 2 ^ (2 * a + 1) := hK
  let e2 : N ≃* suzukiGroup a K := e.trans eG
  -- the action of the Suzuki group on `X`
  let φ : suzukiGroup a K →* Perm X :=
    (P.subtype.comp N.subtype).comp e2.symm.toMonoidHom
  have hφ : Function.Injective φ := by
    intro x y hxy
    have h1 : (e2.symm x : N) = e2.symm y := by
      apply Subtype.ext
      apply Subtype.ext
      exact hxy
    exact e2.symm.injective h1
  letI : MulAction (suzukiGroup a K) X := MulAction.compHom X φ
  have hS1 : suzukiSElt a K 0 1 ≠ 1 := by
    intro h1
    have h0 : suzukiSElt a K 0 1 = suzukiSElt a K 0 0 := by
      rw [h1, suzukiSElt_zero_zero hK']
    have := (suzukiSElt_inj.1 h0).2
    exact one_ne_zero this
  obtain ⟨y, hy⟩ : ∃ y : X, suzukiSElt a K 0 1 • y ≠ y := by
    by_contra hcon
    push Not at hcon
    apply hS1
    apply hφ
    ext y
    have h1 := hcon y
    change φ (suzukiSElt a K 0 1) y = y at h1
    simpa using h1
  have hn : Nat.card K ≤ Nat.card X :=
    szFrob_orbit hK' y ⟨1, hy⟩
  rw [Nat.card_eq_fintype_card (α := X)] at hn
  have h81 := h.card_ge
  -- divisibility
  have h5 : (Fintype.card X).descFactorial 5 ∣ Nat.card P :=
    CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive P X 5 (by omega) h.five
  have hPA : Nat.card P ∣ Nat.card (MulAut N) :=
    Subgroup.card_dvd_of_injective (@MulAut.conjNormal P _ N h.normal) h.conj_injective
  have hA : Nat.card (MulAut N) ∣ Nat.card N * (2 * a + 1) := by
    have := CFSG.StandardType.FrameRoute.tmOut_of_ne_tits ⟨.suzuki a, hv⟩ (by simp) N ⟨e⟩
    exact this
  have hord : Nat.card N = CFSG.Open.orderSuzuki (2 ^ (2 * a + 1)) := by
    have := CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds ⟨.suzuki a, hv⟩ N ⟨e⟩
    simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula] using this
  have hdvd := h5.trans (hPA.trans hA)
  rw [hord] at hdvd
  refine suz_arith (2 * a + 1) (Fintype.card X) (by omega) (hK' ▸ hn) h81 ?_
  refine hdvd.trans (Dvd.intro 1 ?_)
  simp only [CFSG.Open.orderSuzuki]
  ring

end CFSG.Applications.LeanEval.FiveTransitive
