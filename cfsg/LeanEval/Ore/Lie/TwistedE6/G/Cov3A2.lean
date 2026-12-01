module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_0
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_1
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_2
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_3
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_4
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_5
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_6
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3A2_7

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

@[expose] def codA2 (a : ℕ) : List ℕ :=
  match a with
  | 0 => codA2_0
  | 1 => codA2_1
  | 2 => codA2_2
  | 3 => codA2_3
  | 4 => codA2_4
  | 5 => codA2_5
  | 6 => codA2_6
  | 7 => codA2_7
  | _ => []

theorem chunkA2_all : ∀ a < 8, chunk2 cA (eOf cA) KeA a (codA2 a) = true := by
  intro a ha
  interval_cases a
  · exact chunkA2_0
  · exact chunkA2_1
  · exact chunkA2_2
  · exact chunkA2_3
  · exact chunkA2_4
  · exact chunkA2_5
  · exact chunkA2_6
  · exact chunkA2_7

end CFSG.LeanEval.Ore.TwistedE6Core
