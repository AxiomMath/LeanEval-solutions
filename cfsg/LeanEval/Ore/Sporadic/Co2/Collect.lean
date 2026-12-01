module

public import LeanEval.Ore.Sporadic.Co2.Std.Facts
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C02.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C03.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C04.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C05.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C06.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C07.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C08.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C09.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C10.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C11.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C12.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C13.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C14.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C15.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C16.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C17.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C18.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C19.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C20.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C21.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C22.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C23.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C24.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C25.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C26.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C27.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C28.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C29.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C30.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C31.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C32.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C33.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C34.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C35.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C36.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C37.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C38.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C39.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C40.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C41.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C42.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C43.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C44.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C45.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C46.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C47.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C48.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C49.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C50.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C51.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C52.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C53.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C54.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C55.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C56.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C57.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C58.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C59.Main
public import LeanEval.Ore.Sporadic.Co2.Cls.C60.Main
public import LeanEval.Ore.Sporadic.Co2.Pairs.P02_03.Main
public import LeanEval.Ore.Sporadic.Co2.Pairs.P22_23.Main
public import LeanEval.Ore.Sporadic.Co2.Pairs.P24_25.Main
public import LeanEval.Ore.Sporadic.Co2.Pairs.P54_55.Main
public import LeanEval.Ore.Sporadic.Co2.ExportDefs
public import LeanEval.Ore.Sporadic.Co2.Assemble

/-! # Co₂: collected class data

Gathers the generated per-class signature literals `C01 … ` and class centraliser orders (`cvals`) of the Co₂ class-cover certificate into single lists used by `Co2.ClassData`.
-/
public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.Collect

open CFSG.Sporadic.SmallF2

@[expose] def cvals : List ℕ := [42305421312000, 23, 23, 743178240, 49152, 512, 32, 3096576, 41287680, 73728, 768, 1474560, 768, 155520, 3456, 288, 24, 466560, 3000, 5760, 120, 30, 30, 30, 30, 576, 288, 288, 4320, 122880, 96, 6144, 64, 54, 5184, 18, 288, 24, 20, 256, 6144, 48, 600, 60, 30, 30, 1280, 40, 20, 11, 56, 56, 28, 28, 28, 512, 32, 864, 48, 96]

@[expose] def sigs : List (List ℕ) := [C01.sigLit,
  C02.sigLit,
  C03.sigLit,
  C04.sigLit,
  C05.sigLit,
  C06.sigLit,
  C07.sigLit,
  C08.sigLit,
  C09.sigLit,
  C10.sigLit,
  C11.sigLit,
  C12.sigLit,
  C13.sigLit,
  C14.sigLit,
  C15.sigLit,
  C16.sigLit,
  C17.sigLit,
  C18.sigLit,
  C19.sigLit,
  C20.sigLit,
  C21.sigLit,
  C22.sigLit,
  C23.sigLit,
  C24.sigLit,
  C25.sigLit,
  C26.sigLit,
  C27.sigLit,
  C28.sigLit,
  C29.sigLit,
  C30.sigLit,
  C31.sigLit,
  C32.sigLit,
  C33.sigLit,
  C34.sigLit,
  C35.sigLit,
  C36.sigLit,
  C37.sigLit,
  C38.sigLit,
  C39.sigLit,
  C40.sigLit,
  C41.sigLit,
  C42.sigLit,
  C43.sigLit,
  C44.sigLit,
  C45.sigLit,
  C46.sigLit,
  C47.sigLit,
  C48.sigLit,
  C49.sigLit,
  C50.sigLit,
  C51.sigLit,
  C52.sigLit,
  C53.sigLit,
  C54.sigLit,
  C55.sigLit,
  C56.sigLit,
  C57.sigLit,
  C58.sigLit,
  C59.sigLit,
  C60.sigLit]

@[expose] def rwords : List (List ℕ) := [C01.kdata.rw,
  C02.kdata.rw,
  C03.kdata.rw,
  C04.kdata.rw,
  C05.kdata.rw,
  C06.kdata.rw,
  C07.kdata.rw,
  C08.kdata.rw,
  C09.kdata.rw,
  C10.kdata.rw,
  C11.kdata.rw,
  C12.kdata.rw,
  C13.kdata.rw,
  C14.kdata.rw,
  C15.kdata.rw,
  C16.kdata.rw,
  C17.kdata.rw,
  C18.kdata.rw,
  C19.kdata.rw,
  C20.kdata.rw,
  C21.kdata.rw,
  C22.kdata.rw,
  C23.kdata.rw,
  C24.kdata.rw,
  C25.kdata.rw,
  C26.kdata.rw,
  C27.kdata.rw,
  C28.kdata.rw,
  C29.kdata.rw,
  C30.kdata.rw,
  C31.kdata.rw,
  C32.kdata.rw,
  C33.kdata.rw,
  C34.kdata.rw,
  C35.kdata.rw,
  C36.kdata.rw,
  C37.kdata.rw,
  C38.kdata.rw,
  C39.kdata.rw,
  C40.kdata.rw,
  C41.kdata.rw,
  C42.kdata.rw,
  C43.kdata.rw,
  C44.kdata.rw,
  C45.kdata.rw,
  C46.kdata.rw,
  C47.kdata.rw,
  C48.kdata.rw,
  C49.kdata.rw,
  C50.kdata.rw,
  C51.kdata.rw,
  C52.kdata.rw,
  C53.kdata.rw,
  C54.kdata.rw,
  C55.kdata.rw,
  C56.kdata.rw,
  C57.kdata.rw,
  C58.kdata.rw,
  C59.kdata.rw,
  C60.kdata.rw]

theorem rwords_eq : co2RepWordList = rwords := by decide +kernel

theorem cls_spec : ∀ i : Fin 60, ∃ r : J DD, RepL DD (evalWL DD (co2RepWord i)) r ∧
    Nat.card ↥(Subgroup.centralizer ({r} : Set (J DD))) ≤ cvals.getD i 0 ∧
    r ∈ commutatorSet (J DD) ∧ sigS DD (Y0of Std.cd0) r = sigs.getD i [] := by
  intro i
  have h : co2RepWord i = rwords.getD i [] := by
    simp only [co2RepWord, rwords_eq]
  rw [h]
  fin_cases i
  · exact C01.cls
  · exact C02.cls
  · exact C03.cls
  · exact C04.cls
  · exact C05.cls
  · exact C06.cls
  · exact C07.cls
  · exact C08.cls
  · exact C09.cls
  · exact C10.cls
  · exact C11.cls
  · exact C12.cls
  · exact C13.cls
  · exact C14.cls
  · exact C15.cls
  · exact C16.cls
  · exact C17.cls
  · exact C18.cls
  · exact C19.cls
  · exact C20.cls
  · exact C21.cls
  · exact C22.cls
  · exact C23.cls
  · exact C24.cls
  · exact C25.cls
  · exact C26.cls
  · exact C27.cls
  · exact C28.cls
  · exact C29.cls
  · exact C30.cls
  · exact C31.cls
  · exact C32.cls
  · exact C33.cls
  · exact C34.cls
  · exact C35.cls
  · exact C36.cls
  · exact C37.cls
  · exact C38.cls
  · exact C39.cls
  · exact C40.cls
  · exact C41.cls
  · exact C42.cls
  · exact C43.cls
  · exact C44.cls
  · exact C45.cls
  · exact C46.cls
  · exact C47.cls
  · exact C48.cls
  · exact C49.cls
  · exact C50.cls
  · exact C51.cls
  · exact C52.cls
  · exact C53.cls
  · exact C54.cls
  · exact C55.cls
  · exact C56.cls
  · exact C57.cls
  · exact C58.cls
  · exact C59.cls
  · exact C60.cls

end CFSG.LeanEval.Ore.Co2M.Collect
