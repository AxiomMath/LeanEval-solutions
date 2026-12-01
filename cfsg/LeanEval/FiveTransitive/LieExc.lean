module

public import LeanEval.FiveTransitive.Hyp
public import CFSG.Permutation.FiveTransitive.Reduction
public import CFSG.HardMathSupport.Solomon.Coordinator.I14_20LieOrd
public import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
public import CFSG.LocalAnalysis.StandardType.GGTorusMaxOutProved

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- The exceptional families handled by node `Exc`: `E6, E7, E8, F4, G2, ²E6, ³D4`. -/
@[expose] def ExcFamily : TauCeti.LieTypeIndex → Prop
  | .E6 _ | .E7 _ | .E8 _ | .F4 _ | .G2 _ | .twistedE6 _ | .trialityD4 _ => True
  | _ => False

/-- Order/outer-automorphism bound, valid for every Lie family except the Tits group:
`(n)_5 ∣ |N| * tmLieOut`. -/
theorem SocleSetup.descFactorial_dvd_lie {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hne : d.1 ≠ .tits)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) :
    (Fintype.card X).descFactorial 5 ∣
      CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 *
        CFSG.StandardType.FrameRoute.tmLieOut d.1 := by
  have hcard : Nat.card N = CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 :=
    CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds d N ⟨e⟩
  have hout := CFSG.StandardType.FrameRoute.tmOut_of_ne_tits d hne N ⟨e⟩
  have hP : (Fintype.card X).descFactorial 5 ∣ Nat.card P :=
    CFSG.FiveTransitive.descFactorial_dvd_card_of_isMultiplyPretransitive P X 5
      (by have := h.card_ge; omega) h.five
  have hPA : Nat.card P ∣ Nat.card (MulAut N) := by
    have hinj := h.conj_injective
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  rw [hcard] at hout
  exact hP.trans (hPA.trans hout)

theorem tmLieOut_pos_exc {d : TauCeti.LieTypeIndex} (hd : ExcFamily d) :
    0 < CFSG.StandardType.FrameRoute.tmLieOut d := by
  have hg : ∀ (a b : ℕ), 0 < a → 0 < Nat.gcd a b := fun a b ha => Nat.gcd_pos_of_pos_left _ ha
  cases d with
  | E6 q => exact Nat.mul_pos (Nat.mul_pos (by norm_num) (hg _ _ (by norm_num))) q.exponent_pos
  | E7 q => exact Nat.mul_pos (hg _ _ (by norm_num)) q.exponent_pos
  | E8 q => exact q.exponent_pos
  | F4 q => simp only [CFSG.StandardType.FrameRoute.tmLieOut]; split <;> simp [q.exponent_pos]
  | G2 q => simp only [CFSG.StandardType.FrameRoute.tmLieOut]; split <;> simp [q.exponent_pos]
  | twistedE6 q =>
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (hg _ _ (by norm_num))) q.exponent_pos
  | trialityD4 q => exact Nat.mul_pos (by norm_num) q.exponent_pos
  | _ => exact absurd hd id

end CFSG.Applications.LeanEval.FiveTransitive
