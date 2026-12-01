module

public import LeanEval.Ore.Lie.G2.Three.CheckP8_0
public import LeanEval.Ore.Lie.G2.Three.CheckP8_1
public import LeanEval.Ore.Lie.G2.Three.CheckP8_2
public import LeanEval.Ore.Lie.G2.Three.CheckP8_16
public import LeanEval.Ore.Lie.G2.Three.CheckP8_3

public section

namespace CFSG.LeanEval.Ore.G2S

theorem pairRow_8 : (List.range 22).all (fun k => !decide (8 < k) || pairOK 8 k) = true := by
  rw [List.all_eq_true]
  intro k hk
  have hk' := List.mem_range.1 hk
  by_cases h8 : 8 < k
  · have : pairOK 8 k = true := by
      by_cases a : k < 12
      · exact pairChunk8_0 k hk' (by omega) a
      · by_cases b : k < 15
        · exact pairChunk8_1 k hk' (by omega) b
        · by_cases c : k < 18
          · by_cases d : k = 15
            · subst d; exact pairOK_8_15
            · by_cases e : k = 16
              · subst e; exact pairOK_8_16
              · have : k = 17 := by omega
                subst this; exact pairOK_8_17
          · exact pairChunk8_3 k hk' (by omega) (by omega)
    simp [h8, this]
  · simp [h8]

end CFSG.LeanEval.Ore.G2S
