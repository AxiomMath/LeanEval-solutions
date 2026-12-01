module

public import CFSG.Certificates.Kernel.SporSch.TitsEnum5Sound
public meta import CFSG.Certificates.Kernel.Common.Tab
public meta import Certificates.Kernel.Sporadic.RawGen
public meta import Lean
public meta import CFSG.Certificates.Kernel.Common.AddThm
public import CFSG.Certificates.Kernel.Common.AddThm
public import CFSG.Certificates.Kernel.Spor.PrimSound
public import CFSG.Sporadic.Schreier.TitsChain
public import Certificates.Kernel.Sporadic.RawGen
public import LeanEval.Ore.Lie.Tits.GenRDefs

open Lean Elab Command

-- `#kst_all5r Pre n w c0 c1 c2 aLo aHi LR TR Q`: kernel-check `e5abc` for `a ∈ [aLo, aHi)`, all
-- `b < c1`, `c < c2`, in small theorems, and assemble `Pre.row{a} : ∀ b < c1, e5ab … a b = true`.
open CFSG.KC.Tab CFSG.KS.RawGen in
elab "#kst_all5r " pre:ident nn:num ww:num a0:num a1:num a2:num lo:num hi:num lrId:ident
    trId:ident qId:ident : command => do
  let P := pre.getId
  let n := nn.getNat
  let w := ww.getNat
  let c0 := a0.getNat
  let c1 := a1.getNat
  let c2 := a2.getNat
  let lrN ← liftCoreM <| realizeGlobalConstNoOverload lrId
  let trN ← liftCoreM <| realizeGlobalConstNoOverload trId
  let qN ← liftCoreM <| realizeGlobalConstNoOverload qId
  let nE := lit n
  let nwE := mulE nE (lit w)
  let LR := mkConst lrN
  let TR := mkConst trN
  let Q := mkConst qN
  let natE := natT
  let ltE := fun (x b : Expr) => mkAppN (mkConst ``LT.lt [0]) #[natE, mkConst ``instLTNat, x, b]
  let sT := fun (aE bE cE : Expr) => isTrue (mkAppN (mkConst ``CFSG.LeanEval.Ore.Tits.GenR.e5abc)
    #[nE, nwE, LR, TR, Q, aE, bE, cE])
  let tT := fun (aE bE : Expr) => isTrue (mkAppN (mkConst ``CFSG.KS.SporSch.e5ab)
    #[nE, nwE, LR, TR, Q, aE, bE])
  let rc := fun (i : Nat) => mkApp (mkConst ``CFSG.KS.Raw.rcnt) (mkApp LR (lit i))
  let beqT := fun (i c : Nat) => isTrue (mkApp2 (mkConst ``Nat.beq) (rc i) (lit c))
  liftCoreM <| withOptions (Elab.async.set · false) do
    CFSG.KC.addThmDecl <| { name := P ++ `c2, levelParams := [], type := beqT 2 c2, value := reflBoolTrue }
    let eq2 := mkAppN (mkConst ``Nat.eq_of_beq_eq_true) #[rc 2, lit c2, mkConst (P ++ `c2)]
    let lo' := lo.getNat
    let hi' := hi.getNat
    for a in [lo':hi'] do
      for b in [0:c1] do
        for c in [0:c2] do
          let nm := P ++ Name.mkSimple s!"s{a}_{b}_{c}"
          CFSG.KC.addThmDecl <| { name := nm, levelParams := [], type := sT (lit a) (lit b) (lit c), value := reflBoolTrue }
        let innerC := mkLambda `c .default natE (sT (lit a) (lit b) (mkBVar 0))
        let hC := forallChain innerC c2 fun c => mkConst (P ++ Name.mkSimple s!"s{a}_{b}_{c}")
        let nm := P ++ Name.mkSimple s!"t{a}_{b}"
        CFSG.KC.addThmDecl <| { name := nm, levelParams := [], type := tT (lit a) (lit b), value := mkAppN (mkConst ``CFSG.LeanEval.Ore.Tits.GenR.e5ab_of) #[nE, nwE, LR, TR, Q, lit a, lit b, lit c2, eq2, hC] }
      let innerB := mkLambda `b .default natE (tT (lit a) (mkBVar 0))
      let hB := forallChain innerB c1 fun b => mkConst (P ++ Name.mkSimple s!"t{a}_{b}")
      let rowT := mkForall `b .default natE (mkForall `h .default (ltE (mkBVar 0) (lit c1))
        (tT (lit a) (mkBVar 1)))
      CFSG.KC.addThmDecl <| { name := P ++ Name.mkSimple s!"row{a}", levelParams := [], type := rowT, value := hB }
    let _ := c0
