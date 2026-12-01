module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1APR.Main
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-! # The two deep inputs of input C (not yet proved)

* `RelComm.MaxSubgroupGrowthASWeak` — Mann–Shalev (1996) / Liebeck–Shalev: an almost simple group
  has at most `t^C` maximal subgroups of index `t` supplementing the socle.  Used by NS07 Lemma
  `M(e)` in Prop 5.1(ii) (lifting generation at non-abelian chief factors).
* `KeyThm.TwistedQuasisimple` — NS12 Theorem T1 (robust twisted commutators in quasisimple groups).
  Proved (no gaps) in the absolute profinite rigidity development (overlay `NSExtra/T1/`,
  "outer route": bounded inner route + Clifford over `Aut(S)` + weak
  Landazuri–Seitz), vendored into `Inputs/T1APR/`.

Both are consequences of the classification; their proofs are open nodes of the blueprint
(`BLUEPRINT-relcomm.md`). -/

@[expose] public section

namespace NikolovSegal

universe u

theorem maxSubgroupGrowthASWeak_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    RelComm.MaxSubgroupGrowthASWeak.{u} :=
  MS.maxSubgroupGrowthASWeak_of_leaves hCFSG

theorem twistedQuasisimple_of_classification (hCFSG : TauCeti.ClassificationStatement.{u}) :
    KeyThm.TwistedQuasisimple.{u} :=
  KeyThm.T1.twistedQuasisimple_of_classification hCFSG

end NikolovSegal
