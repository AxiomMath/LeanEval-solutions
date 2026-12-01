module

public import LeanEval.FiveTransitive.LieA
public import LeanEval.FiveTransitive.LieExc

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- **Node LIE-A.** The socle cannot be `PSL(r+1,q)` with `r ≥ 2`: the order/outer-automorphism
divisibility is supplied by `descFactorial_dvd_lie`. -/
theorem SocleSetup.not_lie_A {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N)
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ r q, d.1 = .A r q ∧ 2 ≤ r)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  refine h.not_lie_A_of_dvd d hd e (fun s q hv hd' => ?_)
  subst hd'
  have h1 := h.descFactorial_dvd_lie ⟨TauCeti.LieTypeIndex.A (s + 2) q, hv⟩ (by intro h'; cases h') e
  simpa [CFSG.HardMathSupport.Solomon.Coordinator.I1420.lieOrderFormula,
    CFSG.StandardType.FrameRoute.tmLieOut] using h1

end CFSG.Applications.LeanEval.FiveTransitive
