module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit

/-! Definitions for `CgL3root` (split out to avoid an import cycle with `No3C.Main`). -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence

/-- order-3 elements of `M` are `3A`, `3C` or `3B` -/
@[expose] def X3root' : Prop :=
  ∀ y : Gmat, orderOf y = 3 →
    IsConj t3A y ∨ IsConj t3C y ∨ IsConj CFSG.AGLEmbedding.Norton.MON5_7.tbw y

/-- no `3C` element commutes with `tGmat` -/
@[expose] def No3CinCgen : Prop :=
  ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 3 → ¬ IsConj t3C y

end CFSG.LeanEval.Ore.M
