module

public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import Certificates.Data.Kernel.KDense.TabRoute
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
meta import all CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Harness

/-!
# `#kc_tab_slice`: regenerate the plan of one file of an extended KDense table

The plan files `tab{x,y,h}K.plan.txt` of `MWord/Tab{X,Y,H}` were lost.  A table plan is
just a list of permutations of `{0..23}`: for each one, the plan has the 7 lines
`L arrI [..]`, `E codeI ..`, `R netXI ..`, `E sgnXI ..`, `R netWI ..`, `E sgnWI ..`, `R netAI ..`
(see the corpus' `Certificates/Kernel/KDense/Data/tab0.plan.txt`), which the loader
checks/computes in the kernel (`entryOK` is then verified by the `Ent*` files).
The extended table is the 72 permutations of `CFSG.KD.KDT.T`, followed by the further
permutations occurring in the words of the given pair lists (in order of first occurrence).
`#kc_tab_slice pre k size pp₁ pp₂ …` adds the `8`-permutation slice `k` of that table, truncated
to `size` permutations (the downstream files hard-code the size; if the words need fewer permutations
than `size`, the table is padded with permutations of the later lists).
-/

public section

namespace CFSG.KC.Chain

open CFSG.Monster.AxisCount

/-- the permutation array of a `perm` letter, as a list (empty for other letters) -/
@[expose] def permOf : Native.Gen → List Nat
  | .perm a => a.toList
  | _ => []

/-- code of a list of numbers `< 32` as a number -/
@[expose] def packList (l : List Nat) : Nat := l.foldr (fun x acc => acc * 32 + x) 0

/-- the codes of the distinct permutation letters of a word, packed in base `2^120` -/
@[expose] def packPerms (w : List Native.Gen) : Nat :=
  (w.foldl (fun acc g => (fun c => if c = 0 ∨ c ∈ acc then acc else acc ++ [c]) (packList (permOf g)))
    ([] : List Nat)).foldr (fun c acc => acc * 1329227995784915872903807060280344576 + c) 0

/-- `packPerms` of the word number `n` of a list of pairs (`n = 2t` left, `2t+1` right) -/
@[expose] def packPermsOf (pp : List (List Native.Gen × List Native.Gen)) (n : Nat) : Nat :=
  packPerms (if n % 2 = 0 then (pp.getD (n / 2) ([], [])).1 else (pp.getD (n / 2) ([], [])).2)

end CFSG.KC.Chain

open Lean Elab Command
open CFSG.KC.Chain CFSG.KC.Load

namespace CFSG.KC.Chain

meta def unpack (n : Nat) : List Nat := Id.run do
  let mut r := #[]
  let mut m := n
  for _ in [0:24] do
    r := r.push (m % 32)
    m := m / 32
  return r.toList

end CFSG.KC.Chain

elab "#kc_tab_slice " pre:ident k:num size:num pps:ident* : command => do
  let pps ← liftCoreM <| pps.mapM fun i => realizeGlobalConstNoOverload i
  let nat (e : Expr) : CoreM Nat := kNat "tab" e
  let (base, extra) ← liftCoreM do
    let mut base : Array (List Nat) := #[]
    for i in [0:72] do
      let arrs := mkApp (mkConst `CFSG.KC.KDense.Tab.arrs) (mkConst `CFSG.KD.KDT.T)
      let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
      let el := mkApp4 (mkConst ``List.getD [0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)) arrs
        (mkRawNatLit i) nil
      base := base.push (unpack (← nat (mkApp (mkConst `CFSG.KC.Chain.packList) el)))
    let mut extra : Array (List Nat) := #[]
    for pp in pps do
      let ppE := mkConst pp
      let ty ← Meta.MetaM.run' (Meta.inferType ppE)
      let .app _ α := ty | throwError "pp is not a list"
      let len ← nat (mkApp2 (mkConst ``List.length [0]) α ppE)
      for n in [0:2 * len] do
        let mut m ← nat (mkApp2 (mkConst `CFSG.KC.Chain.packPermsOf) ppE (mkRawNatLit n))
        while m != 0 do
          let a := unpack (m % 1329227995784915872903807060280344576)
          m := m / 1329227995784915872903807060280344576
          if !base.contains a && !extra.contains a then extra := extra.push a
    return (base, extra)
  let all := (base ++ extra).extract 0 size.getNat
  if all.size != size.getNat then throwError "the table has only {all.size} perms, not {size.getNat}"
  let lo := 8 * k.getNat
  let hex (n : Nat) : String := (Nat.toDigits 16 n).asString
  let mut out := ""
  for i in [lo:min (lo + 8) all.size] do
    out := out ++ s!"L arr{i} [" ++ " ".intercalate (all[i]!.map fun x => "#" ++ hex x) ++ "]\n"
    out := out ++ s!"E code{i} (CFSG.KC.KDense.permCode arr{i})\n"
    out := out ++ s!"R netX{i} #11 #18 (CFSG.KC.KDense.srcX CFSG.KD.KDF.F code{i}) (CFSG.KC.KDense.tgtX CFSG.KD.KDF.F)\n"
    out := out ++ s!"E sgnX{i} (CFSG.KC.KDense.sgnXOf CFSG.KD.KDF.F code{i})\n"
    out := out ++ s!"R netW{i} #11 #11 (CFSG.KC.KDense.srcW code{i}) (CFSG.KC.MonsterConv.Perm.idP #11)\n"
    out := out ++ s!"E sgnW{i} (CFSG.KC.KDense.sgnWOf code{i})\n"
    out := out ++ s!"R netA{i} #a #a (CFSG.KC.KDense.srcA code{i}) (CFSG.KC.MonsterConv.Perm.idP #a)\n"
  logInfo m!"kc_tab_slice: table has {all.size} perms ({extra.size} extra found)"
  withSync do
    let wit ← loadPlan pre.getId out.toUTF8
    addChain pre.getId none wit
