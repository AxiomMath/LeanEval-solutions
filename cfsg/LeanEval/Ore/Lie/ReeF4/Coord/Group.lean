module

public import LeanEval.Ore.Lie.ReeF4.Coord.MulMain

/-!
# The coordinate map `ucElt` is a group law on `K¹²`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.LieType.Ree CFSG.LieType.Ree.LargeReeInvolution CFSG.Blueprint.Chevalley
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Simplicity

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem sylowVec_zero : sylowVec m K (0 : Fin 12 → K) = 1 := by
  simp [sylowVec, sylowV, sylowA, sylowB, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL, sylowX,
    pinnedX_zero, largeReeSigma, zero_pow]

theorem ucElt_mul (x y : Fin 12 → K) :
    ucElt hK x * ucElt hK y = ucElt hK (mulCoord m x y) := by
  refine Subtype.ext (Subtype.ext ?_)
  show ((ucElt hK x : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) *
    ((ucElt hK y : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) = _
  rw [ucElt_val hK, ucElt_val hK]
  rw [sylowVec_mul hK x y]
  exact (ucElt_val hK _).symm

theorem ucElt_zero : ucElt hK (0 : Fin 12 → K) = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [ucElt_val hK, sylowVec_zero hK]
  rfl

end CFSG.LeanEval.Ore.Ree4
