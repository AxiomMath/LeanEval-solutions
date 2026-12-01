module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C320
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C321
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C322
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C323
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C324
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C325
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C326
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C327
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C328
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C329
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C330
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C331
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C332
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C333
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C334
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C335
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C336
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C337
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C338
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C339
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C340
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C341
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C342
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C343
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C344
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C345
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C346
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C347
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C348
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C349
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C350
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C351
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C352
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C353
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C354
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C355
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C356
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C357
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C358
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C359

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp8 : List (ℕ × ℕ × ℕ) := [(10000, X320, lo321), (10000, X321, lo322), (10000, X322, lo323), (10000, X323, lo324), (10000, X324, lo325), (10000, X325, lo326), (10000, X326, lo327), (10000, X327, lo328), (10000, X328, lo329), (10000, X329, lo330), (10000, X330, lo331), (10000, X331, lo332), (10000, X332, lo333), (10000, X333, lo334), (10000, X334, lo335), (10000, X335, lo336), (10000, X336, lo337), (10000, X337, lo338), (10000, X338, lo339), (10000, X339, lo340), (10000, X340, lo341), (10000, X341, lo342), (1000, X342_0, lo342_1), (1000, X342_1, lo342_2), (1000, X342_2, lo342_3), (1000, X342_3, lo342_4), (1000, X342_4, lo342_5), (1000, X342_5, lo342_6), (1000, X342_6, lo342_7), (1000, X342_7, lo342_8), (1000, X342_8, lo342_9), (1000, X342_9, lo343), (10000, X343, lo344), (10000, X344, lo345), (10000, X345, lo346), (10000, X346, lo347), (10000, X347, lo348), (10000, X348, lo349), (10000, X349, lo350), (10000, X350, lo351), (10000, X351, lo352), (10000, X352, lo353), (10000, X353, lo354), (10000, X354, lo355), (10000, X355, lo356), (10000, X356, lo357), (10000, X357, lo358), (10000, X358, lo359), (10000, X359, lo360)]

theorem grp8_ok : ChunksValid (itemsA2 D p d w s S T W) grp8 lo320 :=
  ⟨chunk320, by decide +kernel, chunk321, by decide +kernel, chunk322, by decide +kernel, chunk323, by decide +kernel, chunk324, by decide +kernel, chunk325, by decide +kernel, chunk326, by decide +kernel, chunk327, by decide +kernel, chunk328, by decide +kernel, chunk329, by decide +kernel, chunk330, by decide +kernel, chunk331, by decide +kernel, chunk332, by decide +kernel, chunk333, by decide +kernel, chunk334, by decide +kernel, chunk335, by decide +kernel, chunk336, by decide +kernel, chunk337, by decide +kernel, chunk338, by decide +kernel, chunk339, by decide +kernel, chunk340, by decide +kernel, chunk341, by decide +kernel, chunk342_0, by decide +kernel, chunk342_1, by decide +kernel, chunk342_2, by decide +kernel, chunk342_3, by decide +kernel, chunk342_4, by decide +kernel, chunk342_5, by decide +kernel, chunk342_6, by decide +kernel, chunk342_7, by decide +kernel, chunk342_8, by decide +kernel, chunk342_9, by decide +kernel, chunk343, by decide +kernel, chunk344, by decide +kernel, chunk345, by decide +kernel, chunk346, by decide +kernel, chunk347, by decide +kernel, chunk348, by decide +kernel, chunk349, by decide +kernel, chunk350, by decide +kernel, chunk351, by decide +kernel, chunk352, by decide +kernel, chunk353, by decide +kernel, chunk354, by decide +kernel, chunk355, by decide +kernel, chunk356, by decide +kernel, chunk357, by decide +kernel, chunk358, by decide +kernel, chunk359, by decide +kernel, trivial⟩

theorem grp8_last : lastLo grp8 lo320 = lo360 := by decide +kernel

theorem grp8_sum : (grp8.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
