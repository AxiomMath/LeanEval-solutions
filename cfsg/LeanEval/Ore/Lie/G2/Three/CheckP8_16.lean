module

public import LeanEval.Ore.Lie.G2.Three.Chunks
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c0
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c1
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c2
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c3
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c4
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c5
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c6
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16c7
public import Mathlib.Tactic.IntervalCases

public section

namespace CFSG.LeanEval.Ore.G2S

theorem pairOK_8_16 : pairOK 8 16 = true := by
  refine pairOK_of_chunks 8 16 ?_ (by decide +kernel)
  intro c hc
  interval_cases c
  exacts [chunk_8_16_0, chunk_8_16_1, chunk_8_16_2, chunk_8_16_3, chunk_8_16_4, chunk_8_16_5,
    chunk_8_16_6, chunk_8_16_7]

end CFSG.LeanEval.Ore.G2S
