module

public import CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Harness

/-!
# `#kc_chain_gen`: a `#kc_chain` whose plan is computed at elaboration time

The plan files (`*.plan.txt`) of `MLoc/G27/Id` and `MLoc/G27/IdN` were lost.  A plan is only a
*schedule* (it is checked by the kernel via `planOK` / `chunkOK`), so it can be recomputed:
for the `3·k` word pairs `pp` (item `t` uses the words `2t`, `2t+1`, started from the initial
state `t / k`) cut every word into chunks of at most `chunk` letters; word lengths are obtained by
kernel evaluation of `wlen (Y443.words pp σ)`.  The generated text is fed to the usual
`loadPlan` / `addChain`.
-/

open Lean Elab Command

namespace CFSG.KC.Chain

open CFSG.KC.Load

/-- The text of the plan for `nitems` items with chunks of at most `chunk` letters, given the
word lengths `lens σ`; also returns the numbers of chunks and of computed states, and the
ids of the two end states of every item.  `fcs t = (kind, p)` describes the final comparison
chunk of item `t`: kind `0` (the two end states are equal) or kind `1` (their residues mod 5
differ at the position `p`; the item is then flagged as a non-identity by bit 2 of its code). -/
meta def genPlan (lens : Nat → CoreM Nat) (nitems chunk per : Nat)
    (fcs : Array (Nat × Nat) := #[]) : CoreM (String × Nat × Nat × Array (Nat × Nat)) := do
  let mut out := ""
  for i in [0:3] do
    out := out ++ s!"S (CFSG.KC.KDense.mkSt CFSG.KD.KDF.I{i}X CFSG.KD.KDF.I{i}A CFSG.KD.KDF.I{i}W)\n"
  let mut chs : Array Nat := #[]
  let mut its : Array Nat := #[]
  let mut ends' : Array (Nat × Nat) := #[]
  let mut nxt := 3
  for t in [0:nitems] do
    let x := if per == 0 || t ≥ 3 * per then 0 else t / per
    let mut ends : Array Nat := #[]
    let mut starts : Array Nat := #[]
    let mut cnts : Array Nat := #[]
    for s in [0:2] do
      let σ := 2 * t + s
      let len ← lens σ
      let a := chs.size
      let mut cur := x
      let mut acc := 0
      while acc < len do
        let n := min chunk (len - acc)
        chs := chs.push (σ ||| (acc <<< 20) ||| (n <<< 40) ||| (cur <<< 60) ||| (nxt <<< 80))
        cur := nxt
        nxt := nxt + 1
        acc := acc + n
      ends := ends.push cur
      starts := starts.push a
      cnts := cnts.push (chs.size - a)
    let fc := chs.size
    let (kind, p) := fcs.getD t (0, 0)
    chs := chs.push ((ends[0]! <<< 60) ||| (ends[1]! <<< 80) ||| (p <<< 20) ||| (kind <<< 100))
    ends' := ends'.push (ends[0]!, ends[1]!)
    its := its.push (x ||| (kind <<< 2) ||| (starts[0]! <<< 4) ||| (cnts[0]! <<< 24) |||
      (starts[1]! <<< 44) ||| (cnts[1]! <<< 64) ||| (fc <<< 84))
  let hex (n : Nat) : String := (Nat.toDigits 16 n).asString
  for (c, k) in chs.zipIdx do
    out := out ++ s!"N CH{k} {hex c}\n"
  out := out ++ "L IT [" ++ " ".intercalate (its.toList.map fun i => "#" ++ hex i) ++ "]\n"
  return (out, chs.size, nxt - 3, ends')

/-- the first position at which the residues mod 5 of the states `X, X'` differ (`SX = 131072`) -/
meta def firstDiff (X X' : Nat) : Option Nat := Id.run do
  let SX := 131072
  let planes (X : Nat) : Array ByteArray := Id.run do
    let mut r := #[]
    for b in [0:4] do
      let mut x := (X >>> (b * SX)) % 2 ^ SX
      let mut bs := ByteArray.empty
      for _ in [0:SX / 8] do
        bs := bs.push (x % 256).toUInt8
        x := x >>> 8
      r := r.push bs
    return r
  let P := planes X
  let P' := planes X'
  let res (P : Array ByteArray) (p : Nat) : Nat :=
    ((List.range 4).foldl (fun acc b => acc + (((P[b]!.get! (p / 8)).toNat >>> (p % 8)) % 2) <<< b) 0
      % 15) % 5
  for p in [0:SX] do
    if res P p != res P' p then return some p
  return none

/-- Adds the plan and the chain, for the plan with the (kind, position) data `fcs`. -/
meta def loadGen (pre run : Name) (lens : Nat → CoreM Nat) (items chunk per : Nat)
    (fcs : Array (Nat × Nat)) : CoreM (Nat × Nat × Array (Nat × Nat)) := do
  let (txt, nch, nst, ends) ← genPlan lens items chunk per fcs
  let wit ← loadPlan pre txt.toUTF8
  addChain pre run wit
  return (nch, nst, ends)

/-- The generated chain: a first pass (in a scratch environment) computes the end states of all
items, and decides for each whether its two words agree (kind `0`) or give different
residues mod 5 (kind `1`, with the position found); the second pass loads the real plan. -/
meta def genChain (pre run : Name) (lens : Nat → CoreM Nat) (items chunk per : Nat) :
    CoreM (Nat × Nat) := do
  let fcs ← withoutModifyingEnv do
    let (_, _, ends) ← loadGen pre run lens items chunk per #[]
    let stE (id : Nat) : CoreM Expr := do
      if id < 3 then return mkApp (mkConst `CFSG.KD.KDF.I) (mkRawNatLit id)
      else
        let nm (p : String) := pre ++ Name.mkSimple s!"{p}{id - 3}"
        return stOf (mkConst (nm "X")) (mkConst (nm "A")) (mkConst (nm "W"))
    let mut fcs := #[]
    for (a, b) in ends do
      let e := mkApp2 (mkConst `CFSG.KC.KDense.stEq) (← stE a) (← stE b)
      if (← kwhnf e).isConstOf ``Bool.true then fcs := fcs.push (0, 0)
      else
        let X (id : Nat) : CoreM Nat := kNat "state"
          (mkConst (if id < 3 then `CFSG.KD.KDF ++ Name.mkSimple s!"I{id}X"
            else pre ++ Name.mkSimple s!"X{id - 3}"))
        match firstDiff (← X a) (← X b) with
        | some p => fcs := fcs.push (1, p)
        | none => throwError "kc_chain_gen: the two end states of an item agree mod 5 but are not equal"
    return fcs
  let (nch, nst, _) ← loadGen pre run lens items chunk per fcs
  return (nch, nst)

end CFSG.KC.Chain

/-- the number `K` of an optional `per K` clause -/
meta partial def perOfStx (s : Lean.Syntax) : Option Nat :=
  s.isNatLit?.orElse fun _ => s.getArgs.findSome? perOfStx

/-- the number `K` of an optional `per K` clause -/
meta def perOf (pk : Option (Lean.TSyntax Lean.Name.anonymous)) : Option Nat :=
  pk.bind fun s => perOfStx s.raw

open CFSG.KC.Chain CFSG.KC.Load in
/-- `#kc_chain_gen pre run pp items chunk`: like `#kc_chain pre run "file" size hash`, with the plan
generated for the list of word pairs `pp` (`items` = number of items, a multiple of 3).
Items whose two words differ in the dense model are flagged as such (bit 2 of the item code). -/
elab "#kc_chain_gen " pre:ident run:ident pp:ident items:num chunk:num pk:(group(" per " num))? : command => do
  let run ← liftCoreM <| realizeGlobalConstNoOverload run
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let lens (σ : Nat) : CoreM Nat := do
    let w := mkApp2 (mkConst `CFSG.KC.KDense.Y443.words) (mkConst pp) (mkRawNatLit σ)
    kNat "word length" (mkApp (mkConst `CFSG.KC.KDense.wlen) w)
  withSync do
    let (nch, nst) ← genChain pre.getId run lens items.getNat chunk.getNat ((perOf pk).getD (items.getNat / 3))
    logInfo m!"kc_chain_gen: {nch} chunks, {nst} computed states"

open CFSG.KC.Chain CFSG.KC.Load in
/-- `#kc_chain_gen_states pre run pp N`: like `#kc_chain_gen`, but searches the chunk size
(items = `pp.length`) so that exactly `N` states are computed (the downstream files hard-code that
count). -/
elab "#kc_chain_gen_states " pre:ident run:ident pp:ident n:num pk:(group(" per " num))? : command => do
  let run ← liftCoreM <| realizeGlobalConstNoOverload run
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let items ← liftCoreM do
    let ty ← Meta.MetaM.run' (do Meta.whnf (← Meta.inferType (mkConst pp)))
    let .app _ α := ty | throwError "pp is not a list"
    kNat "pairs" (mkApp2 (mkConst ``List.length [levelZero]) α (mkConst pp))
  let cache ← IO.mkRef (({} : Std.HashMap Nat Nat))
  let lens (σ : Nat) : CoreM Nat := do
    if let some l := (← cache.get)[σ]? then return l
    let w := mkApp2 (mkConst `CFSG.KC.KDense.Y443.words) (mkConst pp) (mkRawNatLit σ)
    let l ← kNat "word length" (mkApp (mkConst `CFSG.KC.KDense.wlen) w)
    cache.modify (·.insert σ l)
    return l
  let perV := (perOf pk).getD (items / 3)
  withSync do
    let mut found : Option Nat := none
    for chunk in [1:4096] do
      let (_, _, nst, _) ← genPlan lens items chunk perV
      if nst == n.getNat then
        found := some chunk
        break
    let some chunk := found
      | throwError "kc_chain_gen_states: no chunk size gives {n.getNat} states"
    let (nch, nst) ← genChain pre.getId run lens items chunk perV
    logInfo m!"kc_chain_gen_states: chunk {chunk}, per {perV}, {items} items: {nch} chunks, {nst} computed states"
