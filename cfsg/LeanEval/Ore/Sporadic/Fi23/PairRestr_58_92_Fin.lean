module

public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_F
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_S

/-!
# Fi23: no transporter between the representatives of the classes `58` and `92`

From the three kernel facts (`fix58`, `hF92`, `sub_58_92`) by `Fi23Tables.noTrans_of_restr`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.LeanEval.Ore.CertKitBig

/-- No element of `Gp` conjugates the representative of class 58 to that of class 92. -/
theorem noTrans_58_92 : ¬ ∃ y ∈ Gp, y * Fi23Tab.fast.path.perm (cs ⟨58, by decide⟩) =
    Fi23Tab.fast.path.perm (cs ⟨92, by decide⟩) * y :=
  Fi23Tab.fast.noTrans_of_restr 8 F92 3 (by norm_num) (hvc _) (hvc _) valid_P58 valid_Q92 fix58 hF92 sub_58_92

end CFSG.LeanEval.Ore.Fi23S.Asm
