module

public meta import Certificates.Kernel.Sporadic.OddCore.RowsCmd
public import Certificates.Kernel.Sporadic.OddCore.RowsCmd
public meta import Lean

open Lean Elab Command

public section

open CFSG.KC.Tab CFSG.KS.RawGen CFSG.KS.PEnumGen in
/-- `#krows_multi pre c` : `c : Array (Array Nat)`, one `#krows`-table `pre ++ i` per component
(evaluated once). -/
elab "#krows_multi " pre:ident sId:ident : command => do
  let sN ← liftCoreM <| realizeGlobalConstNoOverload sId
  let a ← liftTermElabM <| unsafe evalConst (Array (Array Nat)) sN
  liftCoreM <| withOptions (Elab.async.set · false) do
    for i in [0:a.size] do
      addTree (pre.getId ++ Name.mkSimple s!"T{i}") (rows32 a[i]!)

end
