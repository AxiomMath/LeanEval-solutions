module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C80
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C81
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C82
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C83
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C84
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C85
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C86
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C87
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C88
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C89
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C90
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C91
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C92
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C93
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C94
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C95
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C96
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C97
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C98
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C99
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C100
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C101
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C102
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C103
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C104
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C105
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C106
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C107
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C108
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C109
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C110
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C111
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C112
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C113
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C114
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C115
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C116
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C117
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C118
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C119

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp2 : List (ℕ × ℕ × ℕ) := [(10000, X80, lo81), (10000, X81, lo82), (10000, X82, lo83), (10000, X83, lo84), (10000, X84, lo85), (10000, X85, lo86), (10000, X86, lo87), (10000, X87, lo88), (10000, X88, lo89), (10000, X89, lo90), (10000, X90, lo91), (10000, X91, lo92), (10000, X92, lo93), (10000, X93, lo94), (10000, X94, lo95), (10000, X95, lo96), (10000, X96, lo97), (10000, X97, lo98), (10000, X98, lo99), (10000, X99, lo100), (10000, X100, lo101), (10000, X101, lo102), (10000, X102, lo103), (10000, X103, lo104), (10000, X104, lo105), (10000, X105, lo106), (10000, X106, lo107), (10000, X107, lo108), (10000, X108, lo109), (10000, X109, lo110), (10000, X110, lo111), (10000, X111, lo112), (10000, X112, lo113), (10000, X113, lo114), (10000, X114, lo115), (10000, X115, lo116), (10000, X116, lo117), (10000, X117, lo118), (10000, X118, lo119), (10000, X119, lo120)]

theorem grp2_ok : ChunksValid (itemsA2 D p d w s S T W) grp2 lo80 :=
  ⟨chunk80, by decide +kernel, chunk81, by decide +kernel, chunk82, by decide +kernel, chunk83, by decide +kernel, chunk84, by decide +kernel, chunk85, by decide +kernel, chunk86, by decide +kernel, chunk87, by decide +kernel, chunk88, by decide +kernel, chunk89, by decide +kernel, chunk90, by decide +kernel, chunk91, by decide +kernel, chunk92, by decide +kernel, chunk93, by decide +kernel, chunk94, by decide +kernel, chunk95, by decide +kernel, chunk96, by decide +kernel, chunk97, by decide +kernel, chunk98, by decide +kernel, chunk99, by decide +kernel, chunk100, by decide +kernel, chunk101, by decide +kernel, chunk102, by decide +kernel, chunk103, by decide +kernel, chunk104, by decide +kernel, chunk105, by decide +kernel, chunk106, by decide +kernel, chunk107, by decide +kernel, chunk108, by decide +kernel, chunk109, by decide +kernel, chunk110, by decide +kernel, chunk111, by decide +kernel, chunk112, by decide +kernel, chunk113, by decide +kernel, chunk114, by decide +kernel, chunk115, by decide +kernel, chunk116, by decide +kernel, chunk117, by decide +kernel, chunk118, by decide +kernel, chunk119, by decide +kernel, trivial⟩

theorem grp2_last : lastLo grp2 lo80 = lo120 := by decide +kernel

theorem grp2_sum : (grp2.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
