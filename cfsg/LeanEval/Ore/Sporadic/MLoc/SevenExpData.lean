module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus

public section

namespace CFSG.LeanEval.Ore.MLoc

open CFSG.KC.MonPcSeven
open CFSG.KC.BM.PcFive (allBelow allBelow_spec)

theorem ord7_chunk0 : allBelow (fun n => ord7 (dec (16807 * 0 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk1 : allBelow (fun n => ord7 (dec (16807 * 1 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk2 : allBelow (fun n => ord7 (dec (16807 * 2 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk3 : allBelow (fun n => ord7 (dec (16807 * 3 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk4 : allBelow (fun n => ord7 (dec (16807 * 4 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk5 : allBelow (fun n => ord7 (dec (16807 * 5 + n))) 16807 = true := by decide +kernel
theorem ord7_chunk6 : allBelow (fun n => ord7 (dec (16807 * 6 + n))) 16807 = true := by decide +kernel

theorem ord7_all : ∀ i < 117649, ord7 (dec i) = true := by
  intro i hi
  have hk : i / 16807 < 7 := by omega
  have key : ∀ k < 7, ∀ n < 16807, ord7 (dec (16807 * k + n)) = true := by
    intro k hk
    interval_cases k
    · exact allBelow_spec ord7_chunk0
    · exact allBelow_spec ord7_chunk1
    · exact allBelow_spec ord7_chunk2
    · exact allBelow_spec ord7_chunk3
    · exact allBelow_spec ord7_chunk4
    · exact allBelow_spec ord7_chunk5
    · exact allBelow_spec ord7_chunk6
  have := key (i / 16807) hk (i % 16807) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

end CFSG.LeanEval.Ore.MLoc
