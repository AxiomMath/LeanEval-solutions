module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C120
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C121
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C122
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C123
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C124
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C125
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C126
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C127
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C128
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C129
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C130
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C131
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C132
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C133
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C134
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C135
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C136
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C137
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C138
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C139
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C140
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C141
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C142
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C143
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C144
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C145
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C146
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C147
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C148
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C149
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C150
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C151
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C152
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C153
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C154
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C155
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C156
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C157
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C158
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C159

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp3 : List (ℕ × ℕ × ℕ) := [(10000, X120, lo121), (10000, X121, lo122), (10000, X122, lo123), (10000, X123, lo124), (10000, X124, lo125), (10000, X125, lo126), (10000, X126, lo127), (10000, X127, lo128), (10000, X128, lo129), (10000, X129, lo130), (10000, X130, lo131), (10000, X131, lo132), (10000, X132, lo133), (10000, X133, lo134), (10000, X134, lo135), (10000, X135, lo136), (10000, X136, lo137), (10000, X137, lo138), (10000, X138, lo139), (10000, X139, lo140), (10000, X140, lo141), (10000, X141, lo142), (10000, X142, lo143), (10000, X143, lo144), (10000, X144, lo145), (10000, X145, lo146), (10000, X146, lo147), (10000, X147, lo148), (10000, X148, lo149), (10000, X149, lo150), (10000, X150, lo151), (10000, X151, lo152), (10000, X152, lo153), (10000, X153, lo154), (10000, X154, lo155), (10000, X155, lo156), (10000, X156, lo157), (10000, X157, lo158), (10000, X158, lo159), (10000, X159, lo160)]

theorem grp3_ok : ChunksValid (itemsA2 D p d w s S T W) grp3 lo120 :=
  ⟨chunk120, by decide +kernel, chunk121, by decide +kernel, chunk122, by decide +kernel, chunk123, by decide +kernel, chunk124, by decide +kernel, chunk125, by decide +kernel, chunk126, by decide +kernel, chunk127, by decide +kernel, chunk128, by decide +kernel, chunk129, by decide +kernel, chunk130, by decide +kernel, chunk131, by decide +kernel, chunk132, by decide +kernel, chunk133, by decide +kernel, chunk134, by decide +kernel, chunk135, by decide +kernel, chunk136, by decide +kernel, chunk137, by decide +kernel, chunk138, by decide +kernel, chunk139, by decide +kernel, chunk140, by decide +kernel, chunk141, by decide +kernel, chunk142, by decide +kernel, chunk143, by decide +kernel, chunk144, by decide +kernel, chunk145, by decide +kernel, chunk146, by decide +kernel, chunk147, by decide +kernel, chunk148, by decide +kernel, chunk149, by decide +kernel, chunk150, by decide +kernel, chunk151, by decide +kernel, chunk152, by decide +kernel, chunk153, by decide +kernel, chunk154, by decide +kernel, chunk155, by decide +kernel, chunk156, by decide +kernel, chunk157, by decide +kernel, chunk158, by decide +kernel, chunk159, by decide +kernel, trivial⟩

theorem grp3_last : lastLo grp3 lo120 = lo160 := by decide +kernel

theorem grp3_sum : (grp3.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
