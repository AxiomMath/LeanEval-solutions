module

public import LeanEval.Ore.Sporadic.HNK.AggArch
public import LeanEval.Ore.Sporadic.HNK.AggInv
public import LeanEval.Ore.Sporadic.HNK.AggT0
public import LeanEval.Ore.Sporadic.HNK.AggW4
public import LeanEval.Ore.Sporadic.HNK.AggW6
public import LeanEval.Ore.Sporadic.HNK.AggW8
public import LeanEval.Ore.Sporadic.HNK.AggW10
public import LeanEval.Ore.Sporadic.HNK.AggT1
public import LeanEval.Ore.Sporadic.HNK.AggT2
public import LeanEval.Ore.Sporadic.HNK.AggD1
public import LeanEval.Ore.Sporadic.HNK.AggD2
public import LeanEval.Ore.Sporadic.HNK.AggBnd
public import LeanEval.Ore.Sporadic.HNK.Facts
public import LeanEval.Ore.Sporadic.HNK.Chk.Fix

public section
namespace CFSG.LeanEval.Ore.HNK

theorem facts : Facts where
  arch x hx := aggArch x (Nat.zero_le _) hx
  inv x hx := aggInv x (Nat.zero_le _) hx
  word l hl x hx := by
    rcases hl with rfl | rfl | rfl | rfl
    · exact aggW4 x (Nat.zero_le _) hx
    · exact aggW6 x (Nat.zero_le _) hx
    · exact aggW8 x (Nat.zero_le _) hx
    · exact aggW10 x (Nat.zero_le _) hx
  t0 k hk := aggT0 k (Nat.zero_le _) hk
  t1 j hj := aggT1 j (Nat.zero_le _) hj
  t2 j hj := aggT2 j (Nat.zero_le _) hj
  bnd l hl x hx := aggBnd x (Nat.zero_le _) hx l hl
  d1 j hj := aggD1 j (Nat.zero_le _) hj
  d2 j hj := aggD2 j (Nat.zero_le _) hj
  fix0 := (chkFix_spec chkFix_ok).1
  fix1 := (chkFix_spec chkFix_ok).2

end CFSG.LeanEval.Ore.HNK
