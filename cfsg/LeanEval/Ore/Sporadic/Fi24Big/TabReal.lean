module

public import LeanEval.Ore.Sporadic.Fi24Big.ThirdFinal
public import LeanEval.Ore.Sporadic.Fi24Big.Chk.All

/-!
# Fi24' compact tables: the final instance `fi24T` (with the computable `D0 = T0r`)

`fi24T0` (in `Chk.All`) carries the semantic involution `D0ref` and is used to prove, by the three
kernel checks of `ThChk`, that the packed table `T0r` is the relabelled involution `tPerm`.
Here `fi24T` is the same table bundle with `D0 := T0r`, so `labC` is kernel-computable.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem T0r_spec {r : ℕ} (hr : r < 306936) : T0r r = app piP (tNat (app piP⁻¹ r)) := by
  rw [T0r_eq_Tr thirdChk hr]
  unfold Tr
  rw [piP_inv, app_piP hr, app_piP (tNat_lt (piI_lt hr))]

/-- **The Fi24' tables**, fully checked. -/
@[expose] noncomputable def fi24T : Fi24Tables := fi24Tab chkLetters T0r (fun _ hr => T0r_spec hr)

/-- the checked tables -/
theorem fi24_checks : fi24T.Checks :=
  checks_of_chk chkLetters chk_nodes T0r (fun _ hr => T0r_spec hr)

theorem fi24T_PT : ∀ i < 6, ∀ k < cntF i, fi24T.PT i k = PTf i k :=
  tab_PT chkLetters chk_nodes T0r (fun _ hr => T0r_spec hr)

end CFSG.LeanEval.Ore.Fi24S
