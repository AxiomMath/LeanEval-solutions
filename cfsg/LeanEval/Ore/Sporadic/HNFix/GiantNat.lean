module

public meta import Lean
public import CFSG.Certificates.Kernel.Common.Harness
meta import all CFSG.Certificates.Kernel.Common.Harness

public meta section
open Lean Elab Command

/-- `#giant_nat name`: define `name : Nat` as the literal packed into `archiveGiantBytes ()`
(the HNPAIR01 archive as one little-endian Nat). -/
elab "#giant_nat " nm:ident : command => do
  let info ← getConstInfo `CFSG.Sporadic.HNSchreier.Native.archiveGiantBytes
  let v := info.value!.betaRev #[mkConst ``Unit.unit]
  let args := v.getAppArgs
  unless v.getAppFn.isConstOf `CFSG.Sporadic.HNSchreier.KernelBytes.packedFast && args.size == 2 do
    throwError "unexpected archive shape"
  let some w := args[0]!.nat? | throwError "width not a literal"
  let some n := args[1]!.nat? | throwError "value not a literal"
  logInfo m!"width {w}, {n.log2} bits"
  CFSG.KC.Load.withSync do
    CFSG.KC.Load.addDef nm.getId CFSG.KC.Load.natE (mkRawNatLit n) true
