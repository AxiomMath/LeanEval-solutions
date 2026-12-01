module

public import LeanEval.Ore.Sporadic.Fi24Big.RepConj
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C12j.Cent
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C27c.Cent

/-!
# Fi24D representatives: centraliser bounds for `12j` and `27c` (transferred from the search words)
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem R12j_eq : R12j = C12j_rw := rfl
theorem R27c_eq : R27c = C27c_rw := rfl

/-- `|C(rep 12j)| ≤ cenT` for Fi24-D's representative (row 46) -/
theorem C12j_cent_rep : Nat.card (Subgroup.centralizer
    ({CFSG.LeanEval.Ore.Fi24D.rep ⟨46, by norm_num⟩} : Set J)) ≤
    CFSG.LeanEval.Ore.Fi24D.cenT ⟨46, by norm_num⟩ :=
  cent_rep_12j_of (by rw [R12j_eq]; exact C12j_cent)

/-- `|C(rep 27c)| ≤ cenT` for Fi24-D's representative (row 85) -/
theorem C27c_cent_rep : Nat.card (Subgroup.centralizer
    ({CFSG.LeanEval.Ore.Fi24D.rep ⟨85, by norm_num⟩} : Set J)) ≤
    CFSG.LeanEval.Ore.Fi24D.cenT ⟨85, by norm_num⟩ :=
  cent_rep_27c_of (by rw [R27c_eq]; exact C27c_cent)

end CFSG.LeanEval.Ore.Fi24S
