module

/-!
# J4, `p = 11` (class 11A): words in `nrm₁` (letters `±1`) and `nrm₂` (letters `±2`)

From GAP (`numerics/spor-J4-P/c11*.g`): `zW = qz`; `iW`, `jW` generate a quaternion Sylow 2-subgroup `Q₈` of `C(qz)`;
`uW k` conjugates `i` to the `k`-th element `i^a j^b` of `Q₈`; `(xW, yW)` are commutator witnesses.
-/

public section

namespace CFSG.LeanEval.Ore.J4P11A

@[expose] def zW : List Int := [-1,-2,-2,-1,2,1,2,-1,-2,-2,-1,2,1,2]
@[expose] def iW : List Int := [2,1,2,-1,-2,1,-2,-2,-1,2,2,1,-2]
@[expose] def jW : List Int := [1,2,2,2,2,2,2,1,2,2,2,2,1]
/-- `u * i * u⁻¹ = j, i j, i² j, i³ j` -/
@[expose] def u1W : List Int := [-2,1,-2,1,-2,-1,2,2,-1,2,1,-2,-1,2]
@[expose] def u2W : List Int := [2,2,-1,-2,1,2,2,-1,-2,-1,2,-1,-2,-2,-2]
@[expose] def u3W : List Int := [2,2,2,2,2,2,-1,2,2,2,2,-1]
@[expose] def u4W : List Int := [1,-2,1,-2,-1,2,1,-2,-1,2,2,-1]
/-- witnesses: `[xW, yW] = zW`, `zW * i²`, `zW * i` -/
@[expose] def xzW : List Int := [-2,1,2,1,-2,-1,-2,1,2,1,-2,1]
@[expose] def yzW : List Int := [2,-1,-2,-2,-2,-2,1,-2,-1,2,-1,-2,-2,-2]
@[expose] def x22W : List Int := [1,-2,-2,1,2,2,1,-2,-2,-2,-1,2,2,-1]
@[expose] def y22W : List Int := [2,2,2,2,1,-2,-2,-2,-2,1,2]
@[expose] def x44W : List Int := [-2,-1,-2,-2,-1,2,2,1,-2,-1,-2,-2,1]
@[expose] def y44W : List Int := [2,-1,-2,-1,-2,1,2,-1,-2,-1,-2]

end CFSG.LeanEval.Ore.J4P11A
