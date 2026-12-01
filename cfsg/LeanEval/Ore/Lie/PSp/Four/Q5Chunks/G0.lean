module

public import LeanEval.Ore.Lie.PSp.Four.Chunks
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C0
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C1
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C2
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C3
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C4
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C5
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C6
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C7
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C8
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C9
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C10
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C11
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C12
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C13
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C14
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C15
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C16
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C17
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C18
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C19
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C20
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C21
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C22
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C23
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C24
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C25
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C26
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C27
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C28
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C29
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C30
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C31
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C32
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C33
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C34
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C35
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C36
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C37
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C38
public import LeanEval.Ore.Lie.PSp.Four.Q5Chunks.C39

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.PSp4.Q5Tab

open CFSG.LeanEval.Ore.Sporadic

@[expose] def grp0 : List (ℕ × ℕ × ℕ) := [(10000, X0, lo1), (10000, X1, lo2), (10000, X2, lo3), (10000, X3, lo4), (10000, X4, lo5), (10000, X5, lo6), (10000, X6, lo7), (10000, X7, lo8), (10000, X8, lo9), (10000, X9, lo10), (10000, X10, lo11), (10000, X11, lo12), (10000, X12, lo13), (10000, X13, lo14), (10000, X14, lo15), (10000, X15, lo16), (10000, X16, lo17), (10000, X17, lo18), (10000, X18, lo19), (10000, X19, lo20), (10000, X20, lo21), (10000, X21, lo22), (10000, X22, lo23), (10000, X23, lo24), (10000, X24, lo25), (10000, X25, lo26), (10000, X26, lo27), (10000, X27, lo28), (10000, X28, lo29), (10000, X29, lo30), (10000, X30, lo31), (10000, X31, lo32), (10000, X32, lo33), (10000, X33, lo34), (10000, X34, lo35), (10000, X35, lo36), (10000, X36, lo37), (10000, X37, lo38), (10000, X38, lo39), (10000, X39, lo40)]

theorem grp0_ok : ChunksValid (itemsA2 D p d w s S T W) grp0 0 :=
  ⟨chunk0, by decide +kernel, chunk1, by decide +kernel, chunk2, by decide +kernel, chunk3, by decide +kernel, chunk4, by decide +kernel, chunk5, by decide +kernel, chunk6, by decide +kernel, chunk7, by decide +kernel, chunk8, by decide +kernel, chunk9, by decide +kernel, chunk10, by decide +kernel, chunk11, by decide +kernel, chunk12, by decide +kernel, chunk13, by decide +kernel, chunk14, by decide +kernel, chunk15, by decide +kernel, chunk16, by decide +kernel, chunk17, by decide +kernel, chunk18, by decide +kernel, chunk19, by decide +kernel, chunk20, by decide +kernel, chunk21, by decide +kernel, chunk22, by decide +kernel, chunk23, by decide +kernel, chunk24, by decide +kernel, chunk25, by decide +kernel, chunk26, by decide +kernel, chunk27, by decide +kernel, chunk28, by decide +kernel, chunk29, by decide +kernel, chunk30, by decide +kernel, chunk31, by decide +kernel, chunk32, by decide +kernel, chunk33, by decide +kernel, chunk34, by decide +kernel, chunk35, by decide +kernel, chunk36, by decide +kernel, chunk37, by decide +kernel, chunk38, by decide +kernel, chunk39, by decide +kernel, trivial⟩

theorem grp0_last : lastLo grp0 0 = lo40 := by decide +kernel

theorem grp0_sum : (grp0.map (·.1)).sum = 400000 := by decide +kernel

end CFSG.LeanEval.Ore.PSp4.Q5Tab
