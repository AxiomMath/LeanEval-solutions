module

public import LeanEval.Ore.Sporadic.B3B.Cls
public import LeanEval.Ore.Sporadic.B3B.P2Data
public import LeanEval.Ore.Sporadic.B3B.P2Tab

/-!
# B3B model: table decoders for the Sylow-2 data (light-weight, no kernel checks)
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def shr (t w k : ℕ) : ℕ := (t >>> (w * k)) % 2 ^ w
@[expose] def sht (T : List ℕ) (w k : ℕ) : ℕ := shr (T.getD (k / 64) 0) w (k % 64)
@[expose] def pcode (k : ℕ) : ℕ := sht PCTL 128 k
@[expose] def pnx (k l : ℕ) : ℕ := shr (PNXL.getD (k / 64) 0) 13 (4 * (k % 64) + l)
@[expose] def ppar (k : ℕ) : ℕ := sht PPARL 13 k
@[expose] def plet (k : ℕ) : ℕ := sht PLETL 2 k
@[expose] def pdep (k : ℕ) : ℕ := sht PDEPL 4 k
@[expose] def pjt (k : ℕ) : ℕ := sht PJTL 6 k
@[expose] def prid (k : ℕ) : ℕ := sht PRIDL 2 k
@[expose] def pup (k : ℕ) : ℕ := sht PUPL 11 k

@[expose] def mOf (c : ℕ) : Mat8 :=
  Matrix.of fun (i j : Fin 8) => ((c / 3 ^ (8 * i.val + j.val) % 3 : ℕ) : ZMod 3)

end CFSG.LeanEval.Ore.B3B.H3a
