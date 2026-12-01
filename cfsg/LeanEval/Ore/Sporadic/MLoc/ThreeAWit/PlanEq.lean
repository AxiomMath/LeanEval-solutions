module

public import LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
meta import all LeanEval.Ore.Sporadic.MLoc.G27.Id.PlanCmd
meta import all CFSG.Certificates.Kernel.Common.Chain
meta import all CFSG.Certificates.Kernel.Common.Harness

/-!
# `#kc_chain_gen1`: a single-pass `#kc_chain_gen` for identity items

`#kc_chain_gen` (`MLoc/G27/Id/PlanCmd.lean`) runs the whole chain twice: a scratch pass decides
for every item whether its two words agree (final comparison of kind `0`) or differ (kind `1`).
When every item is *expected* to be an identity (the commutator-lift certificates
`(yMc ⁅x, z⁆)^m = ζ^a`), the scratch pass is wasted: `#kc_chain_gen1` loads the plan with all
final comparisons of kind `0` directly.  Soundness is unaffected: the plan is a schedule checked by
the kernel (`planOK` / `chunkOK`); if some item is not an identity, its final comparison chunk
fails its `chunkOK` check downstream.
-/

open Lean Elab Command CFSG.KC.Chain CFSG.KC.Load

/-- `#kc_chain_gen1 pre run pp items chunk per K`: `#kc_chain_gen` without the scratch pass
(every item's final comparison is an equality of the two end states). -/
elab "#kc_chain_gen1 " pre:ident run:ident pp:ident items:num chunk:num pk:(group(" per " num))? :
    command => do
  let run ← liftCoreM <| realizeGlobalConstNoOverload run
  let pp ← liftCoreM <| realizeGlobalConstNoOverload pp
  let lens (σ : Nat) : CoreM Nat := do
    let w := mkApp2 (mkConst `CFSG.KC.KDense.Y443.words) (mkConst pp) (mkRawNatLit σ)
    kNat "word length" (mkApp (mkConst `CFSG.KC.KDense.wlen) w)
  withSync do
    let (nch, nst, _) ← loadGen pre.getId run lens items.getNat chunk.getNat
      ((perOf pk).getD (items.getNat / 3)) #[]
    logInfo m!"kc_chain_gen1: {nch} chunks, {nst} computed states"
