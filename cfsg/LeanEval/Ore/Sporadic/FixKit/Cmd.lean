module

public meta import Lean
public import CFSG.Certificates.Kernel.Common.Harness
meta import all CFSG.Certificates.Kernel.Common.Harness

public meta section

/-! # FixKit commands

Meta-level commands used to generate FixKit instances.  `#fixkit_tables Pre arr n cols` packs the
columns of a table held in a meta constant `arr` into big `Nat`s `Pre0, Pre1, …` (32-bit little-endian
entries), and `#fixkit_count arr n [w]` evaluates (outside the kernel) the number of fixed points of a
word in the tabulated permutations, producing the expected value to be re-checked by `fixOKK`/`fixOKP`.
These commands only produce data/statements; soundness is established kernel-side in `FixKit.Sound`.
-/
open Lean Elab Command

namespace FixKit.Cmd

/-- little-endian 32-bit packing of `a[lo:lo+n]`. -/
def pack32 (a : Array Nat) (lo n : Nat) : Nat :=
  let b : ByteArray := Id.run do
    let mut b := ByteArray.empty
    for i in [lo:lo + n] do
      let v := a[i]!
      b := b.push (v &&& 255).toUInt8 |>.push ((v >>> 8) &&& 255).toUInt8
        |>.push ((v >>> 16) &&& 255).toUInt8 |>.push ((v >>> 24) &&& 255).toUInt8
    return b
  CFSG.KC.Load.natLE b 0 b.size

end FixKit.Cmd

/-- `#fixkit_tables Pre arr n cols`: `arr : Array Nat` (meta constant) holds `cols` consecutive tables of
`n` 32-bit entries; defines `Pre0 .. Pre(cols-1) : Nat` (record-major `rec = 32`, one column each). -/
elab "#fixkit_tables " pre:ident arr:ident n:num cols:num : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverload arr
  let a ← liftTermElabM <| unsafe evalConst (Array Nat) nm
  let (n, cols) := (n.getNat, cols.getNat)
  unless a.size == n * cols do throwError "table size {a.size} ≠ {n}·{cols}"
  CFSG.KC.Load.withSync do
    for c in [0:cols] do
      CFSG.KC.Load.addDef (pre.getId.appendAfter s!"{c}") CFSG.KC.Load.natE
        (mkRawNatLit (FixKit.Cmd.pack32 a (c * n) n)) true

/-- `#fixkit_count arr n [w]`: fixed points of the word `w` (letters = table indices, leftmost acts last). -/
elab "#fixkit_count " arr:ident n:num "[" w:num,* "]" : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverload arr
  let a ← liftTermElabM <| unsafe evalConst (Array Nat) nm
  let n := n.getNat
  let w := w.getElems.map (·.getNat)
  let mut cnt : Nat := 0
  for x in [0:n] do
    let mut y := x
    for l in w.reverse do y := a[l * n + y]!
    if y == x then cnt := cnt + 1
  logInfo m!"fixed points: {cnt}"
