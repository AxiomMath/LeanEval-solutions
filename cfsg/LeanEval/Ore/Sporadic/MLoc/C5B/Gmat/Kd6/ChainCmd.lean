module

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
meta import all CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Harness
meta import all LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd

/-!
# Split `#kc_chain_gen_states`

`#kc_chain_gen_states` computes the whole chain of dense states in one module.  The chain of one
word never depends on another word, so this file provides the same chain in pieces:

* `#kc_chain_gen_word pre run pp N per w` computes only the states of the chunks of the word `w`
  (`w = 2t + s`: side `s` of item `t`), defining the constants `pre.X{j}`, `pre.A{j}`, `pre.W{j}`
  with the same numbering as `#kc_chain_gen_states`;
* `#kc_chain_gen_plan pre pp N per` (in a module importing all the word modules) defines the plan
  constants `pre.CH{k}`, `pre.IT` exactly as `#kc_chain_gen_states` does.
-/

open Lean Elab Command

namespace CFSG.KC.Chain

open CFSG.KC.Load

/-- the plan text for the chunk size giving exactly `n` states, together with the data needed -/
meta def planFor (pp : Name) (n : Nat) (perO : Option Nat) (lensOf : Nat → CoreM Nat)
    (items : Nat) (fcs : Array (Nat × Nat)) : CoreM String := do
  let perV := perO.getD (items / 3)
  let mut found : Option Nat := none
  for chunk in [1:4096] do
    let (_, _, nst, _) ← genPlan lensOf items chunk perV #[]
    if nst == n then
      found := some chunk
      break
  let some chunk := found | throwError "kc_chain_gen: no chunk size gives {n} states"
  let (txt, _, _, _) ← genPlan lensOf items chunk perV fcs
  return txt

meta def hexVal (s : String) : Nat :=
  s.foldl (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

meta def ppItems (pp : Name) : CoreM Nat := do
  let ty ← Meta.MetaM.run' (do Meta.whnf (← Meta.inferType (mkConst pp)))
  let .app _ α := ty | throwError "pp is not a list"
  kNat "pairs" (mkApp2 (mkConst ``List.length [levelZero]) α (mkConst pp))

meta def ppLens (pp : Name) : CoreM (Nat → CoreM Nat) := do
  let cache ← IO.mkRef (({} : Std.HashMap Nat Nat))
  return fun σ => do
    if let some l := (← cache.get)[σ]? then return l
    let w := mkApp2 (mkConst `CFSG.KC.KDense.Y443.words) (mkConst pp) (mkRawNatLit σ)
    let l ← kNat "word length" (mkApp (mkConst `CFSG.KC.KDense.wlen) w)
    cache.modify (·.insert σ l)
    return l

end CFSG.KC.Chain

open CFSG.KC.Chain CFSG.KC.Load in
/-- the states of the chunks of the word `w` of the generated chain -/
elab "#kc_chain_gen_word " pre:ident run:ident pp:ident n:num pk:(group(" per " num))? w:num :
    command => do
  let run ← liftCoreM <| realizeGlobalConstNoOverload run
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let pre := pre.getId
  withSync do
    let items ← ppItems pp
    let lens ← ppLens pp
    let txt ← planFor pp n.getNat (perOf pk) lens items #[]
    let mut st : Std.HashMap Nat Expr := {}
    for i in [0:3] do
      st := st.insert i (stOf (mkConst (`CFSG.KD.KDF ++ Name.mkSimple s!"I{i}X"))
        (mkConst (`CFSG.KD.KDF ++ Name.mkSimple s!"I{i}A"))
        (mkConst (`CFSG.KD.KDF ++ Name.mkSimple s!"I{i}W")))
    let mut cnt := 0
    for line in txt.splitOn "\n" do
      match line.splitOn " " with
      | ["N", nm, hx] =>
        if nm.startsWith "CH" then
          let c := hexVal hx
          if fld20 c 2 != 0 then
            let (σ, i, j) := (fld20 c 0, fld20 c 3, fld20 c 4)
            if σ == w.getNat then
              let some s := st[i]? | throwError "chunk {nm}: no state {i}"
              let e := mkApp3 (mkConst run) (mkRawNatLit σ) (mkRawNatLit c) s
              let (x, a, ww) ← evalSt s!"chunk {nm}" e
              let names := #["X", "A", "W"].map fun p => pre ++ Name.mkSimple s!"{p}{j - 3}"
              addDef names[0]! natE (mkRawNatLit x) true
              addDef names[1]! natE (mkRawNatLit a) true
              addDef names[2]! natE (mkRawNatLit ww) true
              st := st.insert j (stOf (mkConst names[0]!) (mkConst names[1]!) (mkConst names[2]!))
              cnt := cnt + 1
      | _ => pure ()
    logInfo m!"kc_chain_gen_word {w.getNat}: {cnt} states"

open CFSG.KC.Chain CFSG.KC.Load in
/-- the plan constants `CH{k}`, `IT` of the generated chain, from the states of the word modules -/
elab "#kc_chain_gen_plan " pre:ident pp:ident n:num pk:(group(" per " num))? : command => do
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let pre := pre.getId
  withSync do
    let items ← ppItems pp
    let lens ← ppLens pp
    -- end states of the items, from the plan without the comparison data
    let perV := (perOf pk).getD (items / 3)
    let mut found : Option Nat := none
    for chunk in [1:4096] do
      let (_, _, nst, _) ← genPlan lens items chunk perV #[]
      if nst == n.getNat then
        found := some chunk
        break
    let some chunk := found | throwError "kc_chain_gen_plan: no chunk size gives {n.getNat} states"
    let (_, _, _, ends) ← genPlan lens items chunk perV #[]
    let stE (id : Nat) : Expr :=
      if id < 3 then mkApp (mkConst `CFSG.KD.KDF.I) (mkRawNatLit id)
      else
        let nm (p : String) := pre ++ Name.mkSimple s!"{p}{id - 3}"
        stOf (mkConst (nm "X")) (mkConst (nm "A")) (mkConst (nm "W"))
    let mut fcs := #[]
    for (a, b) in ends do
      let e := mkApp2 (mkConst `CFSG.KC.KDense.stEq) (stE a) (stE b)
      if (← kwhnf e).isConstOf ``Bool.true then fcs := fcs.push (0, 0)
      else
        let X (id : Nat) : CoreM Nat := kNat "state"
          (mkConst (if id < 3 then `CFSG.KD.KDF ++ Name.mkSimple s!"I{id}X"
            else pre ++ Name.mkSimple s!"X{id - 3}"))
        match firstDiff (← X a) (← X b) with
        | some p => fcs := fcs.push (1, p)
        | none => throwError "kc_chain_gen_plan: the two end states of an item agree mod 5 but are not equal"
    let (txt, _, _, _) ← genPlan lens items chunk perV fcs
    let _ ← loadPlan pre txt.toUTF8
    logInfo m!"kc_chain_gen_plan: chunk {chunk}"
