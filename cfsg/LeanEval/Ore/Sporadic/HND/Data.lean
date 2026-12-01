module

public import LeanEval.Ore.Sporadic.HNCls.Data

/-!
# HN: class data (aliases of `HNCls.Data`, generated from GAP's `CharacterTable("HN")`)
-/

public section

namespace CFSG.LeanEval.Ore.HND

@[expose] def ordTab : Fin 54 → ℕ := HNCls.ordTabC
@[expose] def cTab : Fin 54 → ℕ := HNCls.cTabC
@[expose] def fixTab : Fin 54 → ℕ := HNCls.fixTabC
@[expose] def fusSum : Fin 54 → ℕ := HNCls.fusSumC

end CFSG.LeanEval.Ore.HND
