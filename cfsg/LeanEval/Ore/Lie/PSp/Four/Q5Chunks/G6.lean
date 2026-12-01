module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C240
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C241
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C242
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C243
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C244
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C245
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C246
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C247
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C248
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C249
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C250
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C251
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C252
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C253
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C254
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C255
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C256
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C257
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C258
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C259
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C260
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C261
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C262
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C263
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C264
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C265
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C266
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C267
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C268
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C269
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C270
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C271
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C272
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C273
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C274
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C275
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C276
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C277
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C278
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C279

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp6 : List (ℕ × ℕ × ℕ) := [(10000, X240, lo241), (10000, X241, lo242), (10000, X242, lo243), (10000, X243, lo244), (10000, X244, lo245), (10000, X245, lo246), (1000, X246_0, lo246_1), (1000, X246_1, lo246_2), (1000, X246_2, lo246_3), (1000, X246_3, lo246_4), (1000, X246_4, lo246_5), (1000, X246_5, lo246_6), (1000, X246_6, lo246_7), (1000, X246_7, lo246_8), (1000, X246_8, lo246_9), (1000, X246_9, lo247), (10000, X247, lo248), (10000, X248, lo249), (10000, X249, lo250), (10000, X250, lo251), (10000, X251, lo252), (10000, X252, lo253), (10000, X253, lo254), (10000, X254, lo255), (10000, X255, lo256), (10000, X256, lo257), (10000, X257, lo258), (10000, X258, lo259), (10000, X259, lo260), (10000, X260, lo261), (10000, X261, lo262), (10000, X262, lo263), (10000, X263, lo264), (10000, X264, lo265), (10000, X265, lo266), (10000, X266, lo267), (10000, X267, lo268), (10000, X268, lo269), (10000, X269, lo270), (10000, X270, lo271), (10000, X271, lo272), (10000, X272, lo273), (10000, X273, lo274), (10000, X274, lo275), (10000, X275, lo276), (10000, X276, lo277), (10000, X277, lo278), (10000, X278, lo279), (10000, X279, lo280)]

theorem grp6_ok : ChunksValid (itemsA2 D p d w s S T W) grp6 lo240 :=
  ⟨chunk240, by decide +kernel, chunk241, by decide +kernel, chunk242, by decide +kernel, chunk243, by decide +kernel, chunk244, by decide +kernel, chunk245, by decide +kernel, chunk246_0, by decide +kernel, chunk246_1, by decide +kernel, chunk246_2, by decide +kernel, chunk246_3, by decide +kernel, chunk246_4, by decide +kernel, chunk246_5, by decide +kernel, chunk246_6, by decide +kernel, chunk246_7, by decide +kernel, chunk246_8, by decide +kernel, chunk246_9, by decide +kernel, chunk247, by decide +kernel, chunk248, by decide +kernel, chunk249, by decide +kernel, chunk250, by decide +kernel, chunk251, by decide +kernel, chunk252, by decide +kernel, chunk253, by decide +kernel, chunk254, by decide +kernel, chunk255, by decide +kernel, chunk256, by decide +kernel, chunk257, by decide +kernel, chunk258, by decide +kernel, chunk259, by decide +kernel, chunk260, by decide +kernel, chunk261, by decide +kernel, chunk262, by decide +kernel, chunk263, by decide +kernel, chunk264, by decide +kernel, chunk265, by decide +kernel, chunk266, by decide +kernel, chunk267, by decide +kernel, chunk268, by decide +kernel, chunk269, by decide +kernel, chunk270, by decide +kernel, chunk271, by decide +kernel, chunk272, by decide +kernel, chunk273, by decide +kernel, chunk274, by decide +kernel, chunk275, by decide +kernel, chunk276, by decide +kernel, chunk277, by decide +kernel, chunk278, by decide +kernel, chunk279, by decide +kernel, trivial⟩

theorem grp6_last : lastLo grp6 lo240 = lo280 := by decide +kernel

theorem grp6_sum : (grp6.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
