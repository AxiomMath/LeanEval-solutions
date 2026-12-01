module

public import LeanEval.Ore.Sporadic.Fi23.PairNT
public import LeanEval.Ore.Sporadic.Fi23.PairRestr_58_92_Fin
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_20_91
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_21_86
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_30_89
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_33_94
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_35_93
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_41_87
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_43_88
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_53_90
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_56_95
public import LeanEval.Ore.Sporadic.Fi23.PairSrch_57_96

/-!
# Fi23: the pair certificates `PairAtNT j k` for all `j < k`

Different orders and label-count separation, plus the search certificates `PairSrch_*` of the ten partner
pairs and the fixed-point restricted search `PairRestr_58_92_Fin.noTrans_58_92` for `(58, 92)`.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 Wit

/-- For every listed partner pair `j < k` the no-transporter alternative `PairAtNT j k` holds. -/
theorem hpair_search_nt : ∀ j k : Fin 97, j < k → (j.val, k.val) ∈ partnerPairs → PairAtNT j k := by
  intro j k _ hmem
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [partnerPairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl pair_33_94
  · exact Or.inl pair_57_96
  · exact Or.inl pair_35_93
  · exact Or.inl pair_20_91
  · exact Or.inl pair_21_86
  · exact Or.inl pair_30_89
  · exact Or.inl pair_41_87
  · exact Or.inr noTrans_58_92
  · exact Or.inl pair_43_88
  · exact Or.inl pair_53_90
  · exact Or.inl pair_56_95

/-- **All pairs `j < k` of the 97 classes are certified non-conjugate.** -/
theorem hpair_nt : ∀ j k : Fin 97, j < k → PairAtNT j k := fun j k hjk => by
  by_cases ho : ordv j = ordv k
  · exact hpair_of_search_nt hpair_search_nt j k hjk ho
  · exact Or.inl (Or.inl ho)

end CFSG.LeanEval.Ore.Fi23S.Asm
