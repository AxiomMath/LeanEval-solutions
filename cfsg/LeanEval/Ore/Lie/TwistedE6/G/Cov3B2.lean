module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B3

public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_0
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_1
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_2
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_3
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_4
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_5
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_6
public import LeanEval.Ore.Lie.TwistedE6.G.Cov3B2_7

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

@[expose] def codB2 (a : ℕ) : List ℕ :=
  match a with
  | 0 => codB2_0
  | 1 => codB2_1
  | 2 => codB2_2
  | 3 => codB2_3
  | 4 => codB2_4
  | 5 => codB2_5
  | 6 => codB2_6
  | 7 => codB2_7
  | _ => []

theorem chunkB2_all : ∀ a < 8, chunk2 cB (eOf cB) KeB a (codB2 a) = true := by
  intro a ha
  interval_cases a
  · exact chunkB2_0
  · exact chunkB2_1
  · exact chunkB2_2
  · exact chunkB2_3
  · exact chunkB2_4
  · exact chunkB2_5
  · exact chunkB2_6
  · exact chunkB2_7

end CFSG.LeanEval.Ore.TwistedE6Core
