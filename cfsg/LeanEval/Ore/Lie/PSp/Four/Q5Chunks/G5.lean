module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C200
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C201
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C202
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C203
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C204
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C205
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C206
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C207
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C208
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C209
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C210
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C211
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C212
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C213
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C214
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C215
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C216
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C217
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C218
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C219
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C220
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C221
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C222
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C223
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C224
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C225
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C226
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C227
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C228
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C229
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C230
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C231
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C232
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C233
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C234
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C235
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C236
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C237
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C238
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C239

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp5 : List (ℕ × ℕ × ℕ) := [(10000, X200, lo201), (10000, X201, lo202), (10000, X202, lo203), (10000, X203, lo204), (10000, X204, lo205), (10000, X205, lo206), (10000, X206, lo207), (10000, X207, lo208), (10000, X208, lo209), (10000, X209, lo210), (10000, X210, lo211), (10000, X211, lo212), (10000, X212, lo213), (10000, X213, lo214), (10000, X214, lo215), (10000, X215, lo216), (10000, X216, lo217), (10000, X217, lo218), (10000, X218, lo219), (10000, X219, lo220), (10000, X220, lo221), (10000, X221, lo222), (10000, X222, lo223), (10000, X223, lo224), (10000, X224, lo225), (10000, X225, lo226), (10000, X226, lo227), (10000, X227, lo228), (10000, X228, lo229), (10000, X229, lo230), (10000, X230, lo231), (10000, X231, lo232), (10000, X232, lo233), (10000, X233, lo234), (10000, X234, lo235), (10000, X235, lo236), (10000, X236, lo237), (10000, X237, lo238), (10000, X238, lo239), (10000, X239, lo240)]

theorem grp5_ok : ChunksValid (itemsA2 D p d w s S T W) grp5 lo200 :=
  ⟨chunk200, by decide +kernel, chunk201, by decide +kernel, chunk202, by decide +kernel, chunk203, by decide +kernel, chunk204, by decide +kernel, chunk205, by decide +kernel, chunk206, by decide +kernel, chunk207, by decide +kernel, chunk208, by decide +kernel, chunk209, by decide +kernel, chunk210, by decide +kernel, chunk211, by decide +kernel, chunk212, by decide +kernel, chunk213, by decide +kernel, chunk214, by decide +kernel, chunk215, by decide +kernel, chunk216, by decide +kernel, chunk217, by decide +kernel, chunk218, by decide +kernel, chunk219, by decide +kernel, chunk220, by decide +kernel, chunk221, by decide +kernel, chunk222, by decide +kernel, chunk223, by decide +kernel, chunk224, by decide +kernel, chunk225, by decide +kernel, chunk226, by decide +kernel, chunk227, by decide +kernel, chunk228, by decide +kernel, chunk229, by decide +kernel, chunk230, by decide +kernel, chunk231, by decide +kernel, chunk232, by decide +kernel, chunk233, by decide +kernel, chunk234, by decide +kernel, chunk235, by decide +kernel, chunk236, by decide +kernel, chunk237, by decide +kernel, chunk238, by decide +kernel, chunk239, by decide +kernel, trivial⟩

theorem grp5_last : lastLo grp5 lo200 = lo240 := by decide +kernel

theorem grp5_sum : (grp5.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
