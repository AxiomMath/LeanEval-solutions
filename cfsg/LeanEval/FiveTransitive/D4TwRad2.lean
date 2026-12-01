module

public import LeanEval.FiveTransitive.D4TwRad1
public import CFSG.LieType.Chevalley.E6GraphInvertedRootRotation

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Big

variable (K : Type) [Field K]

/-- The Heisenberg radical of the highest root of `D4` over `K`, as an `HRV` datum over `K` itself
(one-dimensional root groups); it computes all commutators of the twisted data. -/
@[expose] noncomputable def big : HRV (ModGL TwistTag.D4.tag K) K (Fin 8) (fun _ => K) where
  par := par
  hpar := par_par
  x i := pinnedHom TwistTag.D4.tag K (rad i)
  z := pinnedHom TwistTag.D4.tag K theta
  hz := pinnedHom_injective _ _ _
  b i := (cst i : K) • LinearMap.mul K K
  hcomm i a c := by
    change ⁅pinnedX TwistTag.D4.tag K (rad i) a, pinnedX TwistTag.D4.tag K (rad (par i)) c⁆ =
      pinnedX TwistTag.D4.tag K theta _
    rw [comm_pinnedX_rad_par]
    congr 1
    simp [mul_assoc]
  hcomm' i j h a c :=
    commutatorElement_eq_one_iff_commute.2 (commute_pinnedX_rad h a c)
  hzc i a c := commute_pinnedX_rad_theta i _ _

theorem big_nd (i : Fin 8) (v : K) (hv : v ≠ 0) : ∃ w : K, (big K).b i v w ≠ 0 := by
  refine ⟨1, ?_⟩
  change (cst i : K) • (v * 1) ≠ 0
  rcases cst_unit i with h | h <;> rw [h] <;> simpa using hv

end Big

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
