module

public import LeanEval.Ore.Sporadic.HNE.E4ChainDefs

set_option maxRecDepth 100000

/-!
# `C(2B)`: the orbital label `lab p q = R0 (τ_p⁻¹ q)` (definitions of the kernel checks)
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open CFSG.LeanEval.Ore.Sporadic CFSG.LeanEval.Ore.CertKitBig

/-- the orbit index of a point under the stabiliser of `0` -/
@[expose] def R0 (T x : ℕ) : ℕ := dg 8 T x

/-- the label of two points: the stabiliser-orbit of `τ_p⁻¹ q` (`τ_p` the level-0 transversal
element sending `0` to `p`) -/
@[expose] def lab4 (LTab ParT LabT PosT R0T p q : ℕ) : ℕ :=
  R0 R0T ((treeD LTab ParT LabT).tinv 0 (posF PosT 0 p) q)

/-- level-0 transversal elements reach every point -/
@[expose] def chkPos0 (LTab ParT LabT PosT : ℕ) : Bool :=
  (List.range 1920).all fun p =>
    decide (posF PosT 0 p < 1920) && ((treeD LTab ParT LabT).tev 0 (posF PosT 0 p) 0 == p)

/-- `R0` is invariant under the letters `4, …, 11` (the generators of the stabiliser of `0`) -/
@[expose] def chkR0 (LTab R0T : ℕ) : Bool :=
  (List.range 8).all fun j => (List.range 1920).all fun x =>
    R0 R0T (Lt4 LTab (4 + j) x) == R0 R0T x

/-- the trees of levels `1, 2` use only the letters `4, …, 11` -/
@[expose] def chkLabs (LabT : ℕ) : Bool :=
  (List.range 2).all fun i' => (List.range (cntT (i' + 1))).all fun k =>
    decide (0 < k) → (decide (4 ≤ dg 4 LabT ((i' + 1) * 1920 + k)) &&
      decide (dg 4 LabT ((i' + 1) * 1920 + k) < 12))

end CFSG.LeanEval.Ore.HNE
