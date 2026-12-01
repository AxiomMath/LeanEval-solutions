module

public import LeanEval.FiveTransitive.LieExc
public import LeanEval.FiveTransitive.PPrime

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- **p′-trick, generic over Lie families (any prime `p`, in practice the characteristic).**
`(n-1)(n-2)(n-3)(n-4) ≤ p^{v_p 120} * |N|_{p′} * out`, where `p^{v_p 120} ∈ {8,3,5,1}`. -/
theorem SocleSetup.four_le_pPart {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hne : d.1 ≠ .tits)
    (hOpos0 : 0 < CFSG.StandardType.FrameRoute.tmLieOut d.1)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) {p : ℕ} (hp : p.Prime) :
    (Fintype.card X - 1) * (Fintype.card X - 2) * (Fintype.card X - 3) * (Fintype.card X - 4) ≤
      p ^ (120).factorization p *
        ((CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 /
          p ^ (CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1).factorization p) *
          CFSG.StandardType.FrameRoute.tmLieOut d.1) := by
  have hdvd := h.descFactorial_dvd_lie d hne e
  set L := CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula d.1 with hL
  set O := CFSG.StandardType.FrameRoute.tmLieOut d.1 with hO
  have hLpos : 0 < L := by
    rw [hL, ← CFSG.HardMathSupport.Solomon.Coordinator.lieOrderBridge_holds d N ⟨e⟩]
    exact Nat.card_pos
  have hOpos := hOpos0
  have key := four_descFactorial_le_pPart hp (by have := h.card_ge; omega) (Nat.mul_pos hLpos hOpos)
    hdvd
  refine key.trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.ordCompl_mul]
  exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)

end CFSG.Applications.LeanEval.FiveTransitive
