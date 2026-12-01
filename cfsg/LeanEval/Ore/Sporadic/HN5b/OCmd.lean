module

public meta import Lean
public import CFSG.Certificates.Kernel.Common.Harness
meta import all CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Certificates.Kernel.Common.Benes
meta import all CFSG.Certificates.Kernel.Common.Benes
public import CFSG.Certificates.Kernel.MonsterConv.Perm

/-! Elaboration-time derivation of the key planes of the orbit `Ω₂` (unverified data: the result is
checked in the kernel by `Om.rowOK`, `Om.sortOK`, `Om.reachOK`). -/

public meta section
open Lean Elab Command

namespace Om.Cmd

def natOfConst (nm : Name) : CoreM Nat := do
  let ci ← getConstInfo nm
  match ci.value? with
  | some (.lit (.natVal v)) => return v
  | _ => throwError "{nm}: not a Nat literal"

def rd32 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! (4 * i)).toNat + 256 * (b.get! (4 * i + 1)).toNat + 65536 * (b.get! (4 * i + 2)).toNat +
    16777216 * (b.get! (4 * i + 3)).toNat

/-- `S = ∑_col colNat[ℓ][col][v col]` etc.; returns the key table `vals` with `vals[j*n + lane]` -/
def derive (alpha beta mats : ByteArray) (n : Nat) : ByteArray := Id.run do
  let d := 133
  -- packed columns: ColNat ℓ col v = ∑_j (v * M_ℓ[j][col]) << (16 j)
  let mut colNat : Array Nat := Array.replicate (2 * d * 5) 0
  for l in [0:2] do
    for col in [0:d] do
      for v in [0:5] do
        let mut s := 0
        for j in [0:d] do
          let m := (mats.get! (l * d * d + j * d + col)).toNat
          s := s + ((v * m) <<< (16 * j))
        colNat := colNat.set! ((l * d + col) * 5 + v) s
  let mut vals := ByteArray.mk (Array.replicate (d * n) 0)
  let mut seen := ByteArray.mk (Array.replicate n 0)
  for j in [0:d] do
    vals := vals.set! (j * n) (mats.get! (2 * d * d + j))
  seen := seen.set! 0 1
  for i in [0:n] do
    let mut v : Array Nat := Array.replicate d 0
    for j in [0:d] do
      v := v.set! j (vals.get! (j * n + i)).toNat
    for l in [0:2] do
      let c := rd32 (if l == 0 then alpha else beta) i
      if seen.get! c == 0 then
        seen := seen.set! c 1
        let mut s := 0
        for col in [0:d] do
          s := s + colNat[(l * d + col) * 5 + v[col]!]!
        for j in [0:d] do
          vals := vals.set! (j * n + c) (((s >>> (16 * j)) % 65536 % 5).toUInt8)
  return vals

end Om.Cmd

/-- `#om_keys Pre alpha beta mats n`: defines `Pre.Kc0 .. Pre.Kc132 : Nat`, the three-plane stacks of the coordinates
of the keys (plane `b` at bit offset `b * 2^21`). -/
elab "#om_keys " pre:ident aN:ident bN:ident mN:ident n:num : command => do
  let n := n.getNat
  let a ← liftCoreM <| Om.Cmd.natOfConst aN.getId
  let b ← liftCoreM <| Om.Cmd.natOfConst bN.getId
  let m ← liftCoreM <| Om.Cmd.natOfConst mN.getId
  let t0 ← IO.monoMsNow
  let alpha := CFSG.KC.Benes.bytesLE a (4 * n)
  let beta := CFSG.KC.Benes.bytesLE b (4 * n)
  let mats := CFSG.KC.Benes.bytesLE m (2 * 133 * 133 + 133)
  let vals := Om.Cmd.derive alpha beta mats n
  logInfo m!"derived keys in {(← IO.monoMsNow) - t0} ms"
  let L : Nat := 2097152
  CFSG.KC.Load.withSync do
    for j in [0:133] do
      let raw := CFSG.KC.Load.natLE (vals.extract (j * n) ((j + 1) * n)) 0 n
      let mut K := 0
      for bit in [0:3] do
        let e := mkApp6 (mkConst ``CFSG.KC.MonsterConv.Perm.rawPlane) (mkRawNatLit raw) (mkRawNatLit 8)
          (mkRawNatLit L) (mkRawNatLit 21) (mkRawNatLit 0) (mkRawNatLit bit)
        let some pl := (Kernel.whnf (← getEnv) {} e).toOption | throwError "whnf failed"
        let some v := pl.rawNatLit? | throwError "plane not a literal"
        K := K ||| (v <<< (bit * L))
      CFSG.KC.Load.addDef (pre.getId.appendAfter s!"{j}") CFSG.KC.Load.natE (mkRawNatLit K) true
