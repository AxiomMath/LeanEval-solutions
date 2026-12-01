module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C160
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C161
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C162
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C163
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C164
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C165
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C166
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C167
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C168
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C169
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C170
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C171
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C172
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C173
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C174
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C175
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C176
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C177
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C178
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C179
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C180
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C181
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C182
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C183
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C184
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C185
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C186
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C187
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C188
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C189
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C190
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C191
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C192
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C193
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C194
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C195
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C196
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C197
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C198
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C199

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp4 : List (ℕ × ℕ × ℕ) := [(10000, X160, lo161), (10000, X161, lo162), (10000, X162, lo163), (10000, X163, lo164), (10000, X164, lo165), (10000, X165, lo166), (10000, X166, lo167), (10000, X167, lo168), (10000, X168, lo169), (10000, X169, lo170), (10000, X170, lo171), (10000, X171, lo172), (10000, X172, lo173), (10000, X173, lo174), (10000, X174, lo175), (10000, X175, lo176), (10000, X176, lo177), (10000, X177, lo178), (10000, X178, lo179), (10000, X179, lo180), (10000, X180, lo181), (10000, X181, lo182), (10000, X182, lo183), (10000, X183, lo184), (10000, X184, lo185), (10000, X185, lo186), (10000, X186, lo187), (10000, X187, lo188), (10000, X188, lo189), (10000, X189, lo190), (10000, X190, lo191), (10000, X191, lo192), (10000, X192, lo193), (10000, X193, lo194), (10000, X194, lo195), (10000, X195, lo196), (10000, X196, lo197), (10000, X197, lo198), (10000, X198, lo199), (10000, X199, lo200)]

theorem grp4_ok : ChunksValid (itemsA2 D p d w s S T W) grp4 lo160 :=
  ⟨chunk160, by decide +kernel, chunk161, by decide +kernel, chunk162, by decide +kernel, chunk163, by decide +kernel, chunk164, by decide +kernel, chunk165, by decide +kernel, chunk166, by decide +kernel, chunk167, by decide +kernel, chunk168, by decide +kernel, chunk169, by decide +kernel, chunk170, by decide +kernel, chunk171, by decide +kernel, chunk172, by decide +kernel, chunk173, by decide +kernel, chunk174, by decide +kernel, chunk175, by decide +kernel, chunk176, by decide +kernel, chunk177, by decide +kernel, chunk178, by decide +kernel, chunk179, by decide +kernel, chunk180, by decide +kernel, chunk181, by decide +kernel, chunk182, by decide +kernel, chunk183, by decide +kernel, chunk184, by decide +kernel, chunk185, by decide +kernel, chunk186, by decide +kernel, chunk187, by decide +kernel, chunk188, by decide +kernel, chunk189, by decide +kernel, chunk190, by decide +kernel, chunk191, by decide +kernel, chunk192, by decide +kernel, chunk193, by decide +kernel, chunk194, by decide +kernel, chunk195, by decide +kernel, chunk196, by decide +kernel, chunk197, by decide +kernel, chunk198, by decide +kernel, chunk199, by decide +kernel, trivial⟩

theorem grp4_last : lastLo grp4 lo160 = lo200 := by decide +kernel

theorem grp4_sum : (grp4.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
