module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C360
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C361
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C362
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C363
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C364
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C365
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C366
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C367
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C368
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C369
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C370
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C371
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C372
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C373
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C374
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C375
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C376
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C377
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C378
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C379
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C380
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C381
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C382
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C383
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C384
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C385
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C386
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C387
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C388
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C389
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C390
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C391
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C392
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C393
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C394
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C395
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C396
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C397
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C398
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C399

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp9 : List (ℕ × ℕ × ℕ) := [(10000, X360, lo361), (10000, X361, lo362), (10000, X362, lo363), (10000, X363, lo364), (10000, X364, lo365), (10000, X365, lo366), (10000, X366, lo367), (10000, X367, lo368), (10000, X368, lo369), (10000, X369, lo370), (10000, X370, lo371), (10000, X371, lo372), (10000, X372, lo373), (10000, X373, lo374), (10000, X374, lo375), (10000, X375, lo376), (10000, X376, lo377), (10000, X377, lo378), (10000, X378, lo379), (10000, X379, lo380), (10000, X380, lo381), (10000, X381, lo382), (10000, X382, lo383), (10000, X383, lo384), (10000, X384, lo385), (10000, X385, lo386), (10000, X386, lo387), (10000, X387, lo388), (10000, X388, lo389), (10000, X389, lo390), (10000, X390, lo391), (10000, X391, lo392), (10000, X392, lo393), (10000, X393, lo394), (10000, X394, lo395), (10000, X395, lo396), (10000, X396, lo397), (10000, X397, lo398), (10000, X398, lo399), (10000, X399, lo400)]

theorem grp9_ok : ChunksValid (itemsA2 D p d w s S T W) grp9 lo360 :=
  ⟨chunk360, by decide +kernel, chunk361, by decide +kernel, chunk362, by decide +kernel, chunk363, by decide +kernel, chunk364, by decide +kernel, chunk365, by decide +kernel, chunk366, by decide +kernel, chunk367, by decide +kernel, chunk368, by decide +kernel, chunk369, by decide +kernel, chunk370, by decide +kernel, chunk371, by decide +kernel, chunk372, by decide +kernel, chunk373, by decide +kernel, chunk374, by decide +kernel, chunk375, by decide +kernel, chunk376, by decide +kernel, chunk377, by decide +kernel, chunk378, by decide +kernel, chunk379, by decide +kernel, chunk380, by decide +kernel, chunk381, by decide +kernel, chunk382, by decide +kernel, chunk383, by decide +kernel, chunk384, by decide +kernel, chunk385, by decide +kernel, chunk386, by decide +kernel, chunk387, by decide +kernel, chunk388, by decide +kernel, chunk389, by decide +kernel, chunk390, by decide +kernel, chunk391, by decide +kernel, chunk392, by decide +kernel, chunk393, by decide +kernel, chunk394, by decide +kernel, chunk395, by decide +kernel, chunk396, by decide +kernel, chunk397, by decide +kernel, chunk398, by decide +kernel, chunk399, by decide +kernel, trivial⟩

theorem grp9_last : lastLo grp9 lo360 = lo400 := by decide +kernel

theorem grp9_sum : (grp9.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
