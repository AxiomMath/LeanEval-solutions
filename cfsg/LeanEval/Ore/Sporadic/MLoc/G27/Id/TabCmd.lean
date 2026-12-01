module

public import CFSG.Certificates.Kernel.Common.Chain
public import CFSG.Certificates.Kernel.KDense.Data.Tab
public import Certificates.Data.Kernel.KDense.TabRoute
public import CFSG.Certificates.Kernel.KDense.Y443.Pairs
meta import all CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Harness

/-!
# `#kc_tab_gen`: an extended `KDense` permutation table computed at elaboration time

The plan files `taby*.plan.txt` (extended permutation tables) were lost.  A table plan is just
the list of the permutations (`L arr`) together with, for each of them, the routing data
(`E`/`R` lines, see `tab0.plan.txt`) which are recomputed by `loadPlan`.  Here the list is
`KDT.T.arrs` followed by the permutations (in order of first occurrence) of the letters of the
words `Y443.words pp σ`, `σ < 2 * items / 3`, which are not yet in `KDT.T`.
-/

open Lean Elab Command

namespace CFSG.KC.Chain

open CFSG.KC.Load

/-- the elements of a (kernel-evaluated) list expression -/
meta partial def listElems (e : Expr) (acc : Array Expr := #[]) : CoreM (Array Expr) := do
  let r ← kwhnf e
  if r.isAppOfArity ``List.cons 3 then listElems (r.getArg! 2) (acc.push (r.getArg! 1))
  else return acc

meta def natListOf (e : Expr) : CoreM (Array Nat) := do
  (← listElems e).mapM (kNat "perm entry")

/-- all the permutations: the table `T` first, then the new ones used by the words -/
meta def allPerms (pp : Name) (items : Nat) : CoreM (Array (Array Nat)) := do
  let base ← (← listElems (mkApp (mkConst ``CFSG.KC.KDense.Tab.arrs) (mkConst `CFSG.KD.KDT.T))).mapM
    natListOf
  let mut out := base
  let mut seen : Std.HashSet (Array Nat) := Std.HashSet.emptyWithCapacity
  for a in base do seen := seen.insert a
  for σ in [0:2 * (items / 3)] do
    let w := mkApp2 (mkConst `CFSG.KC.KDense.Y443.words) (mkConst pp) (mkRawNatLit σ)
    for g in ← listElems w do
      let g ← kwhnf g
      if g.isAppOfArity `CFSG.Monster.AxisCount.Native.Gen.perm 1 then
        let a ← natListOf (mkApp (mkConst `CFSG.KC.KDense.arrList) (g.getArg! 0))
        unless seen.contains a do
          seen := seen.insert a
          out := out.push a
  return out

meta def tabText (perms : Array (Array Nat)) (lo hi : Nat) : String := Id.run do
  let hex (n : Nat) : String := (Nat.toDigits 16 n).asString
  let mut s := ""
  for i in [lo:hi] do
    let a := perms[i]!
    let l := " ".intercalate (a.toList.map fun x => "#" ++ hex x)
    s := s ++ s!"L arr{i} [{l}]\n"
    s := s ++ s!"E code{i} (CFSG.KC.KDense.permCode arr{i})\n"
    s := s ++ s!"R netX{i} #11 #18 (CFSG.KC.KDense.srcX CFSG.KD.KDF.F code{i}) (CFSG.KC.KDense.tgtX CFSG.KD.KDF.F)\n"
    s := s ++ s!"E sgnX{i} (CFSG.KC.KDense.sgnXOf CFSG.KD.KDF.F code{i})\n"
    s := s ++ s!"R netW{i} #11 #11 (CFSG.KC.KDense.srcW code{i}) (CFSG.KC.MonsterConv.Perm.idP #11)\n"
    s := s ++ s!"E sgnW{i} (CFSG.KC.KDense.sgnWOf code{i})\n"
    s := s ++ s!"R netA{i} #a #a (CFSG.KC.KDense.srcA code{i}) (CFSG.KC.MonsterConv.Perm.idP #a)\n"
  return s

end CFSG.KC.Chain

open CFSG.KC.Chain CFSG.KC.Load in
/-- `#kc_tab_gen pre pp items lo hi`: defines the entries `lo ≤ i < hi` of the table `pre`
(`arr i`, `code i`, `netX i`, `sgnX i`, `netW i`, `sgnW i`, `netA i`); `hi = 0` means the end. -/
elab "#kc_tab_gen " pre:ident pp:ident items:num lo:num hi:num : command => do
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  withSync do
    let perms ← allPerms pp items.getNat
    let hi := if hi.getNat == 0 then perms.size else min hi.getNat perms.size
    logInfo m!"kc_tab_gen: {perms.size} perms in total, entries {lo.getNat} to {hi}"
    discard <| loadPlan pre.getId (tabText perms lo.getNat hi).toUTF8

open CFSG.KC.Chain in
/-- `#kc_tab_size pp items`: the number of perms of the table. -/
elab "#kc_tab_size " pp:ident items:num : command => do
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let perms ← liftCoreM <| allPerms pp items.getNat
  logInfo m!"kc_tab_size: {perms.size}"
