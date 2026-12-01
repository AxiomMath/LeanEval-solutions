module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C280
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C281
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C282
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C283
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C284
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C285
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C286
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C287
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C288
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C289
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C290
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C291
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C292
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C293
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C294
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C295
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C296
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C297
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C298
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C299
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C300
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C301
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C302
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C303
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C304
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C305
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C306
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C307
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C308
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C309
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C310
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C311
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C312
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C313
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C314
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C315
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C316
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C317
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C318
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C319

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp7 : List (ℕ × ℕ × ℕ) := [(10000, X280, lo281), (10000, X281, lo282), (10000, X282, lo283), (10000, X283, lo284), (10000, X284, lo285), (10000, X285, lo286), (10000, X286, lo287), (10000, X287, lo288), (10000, X288, lo289), (10000, X289, lo290), (10000, X290, lo291), (10000, X291, lo292), (10000, X292, lo293), (10000, X293, lo294), (10000, X294, lo295), (10000, X295, lo296), (10000, X296, lo297), (10000, X297, lo298), (10000, X298, lo299), (10000, X299, lo300), (10000, X300, lo301), (10000, X301, lo302), (10000, X302, lo303), (10000, X303, lo304), (10000, X304, lo305), (10000, X305, lo306), (10000, X306, lo307), (10000, X307, lo308), (10000, X308, lo309), (10000, X309, lo310), (10000, X310, lo311), (10000, X311, lo312), (10000, X312, lo313), (10000, X313, lo314), (10000, X314, lo315), (10000, X315, lo316), (10000, X316, lo317), (10000, X317, lo318), (10000, X318, lo319), (10000, X319, lo320)]

theorem grp7_ok : ChunksValid (itemsA2 D p d w s S T W) grp7 lo280 :=
  ⟨chunk280, by decide +kernel, chunk281, by decide +kernel, chunk282, by decide +kernel, chunk283, by decide +kernel, chunk284, by decide +kernel, chunk285, by decide +kernel, chunk286, by decide +kernel, chunk287, by decide +kernel, chunk288, by decide +kernel, chunk289, by decide +kernel, chunk290, by decide +kernel, chunk291, by decide +kernel, chunk292, by decide +kernel, chunk293, by decide +kernel, chunk294, by decide +kernel, chunk295, by decide +kernel, chunk296, by decide +kernel, chunk297, by decide +kernel, chunk298, by decide +kernel, chunk299, by decide +kernel, chunk300, by decide +kernel, chunk301, by decide +kernel, chunk302, by decide +kernel, chunk303, by decide +kernel, chunk304, by decide +kernel, chunk305, by decide +kernel, chunk306, by decide +kernel, chunk307, by decide +kernel, chunk308, by decide +kernel, chunk309, by decide +kernel, chunk310, by decide +kernel, chunk311, by decide +kernel, chunk312, by decide +kernel, chunk313, by decide +kernel, chunk314, by decide +kernel, chunk315, by decide +kernel, chunk316, by decide +kernel, chunk317, by decide +kernel, chunk318, by decide +kernel, chunk319, by decide +kernel, trivial⟩

theorem grp7_last : lastLo grp7 lo280 = lo320 := by decide +kernel

theorem grp7_sum : (grp7.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
