module

public import LeanEval.Ore.Sporadic.BD.Defs
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFive

/-!
# Baby Monster, `p = 5`: the root set `T5` (piece C5)

Corpus `tabBFive_hconj` (via `bFiveTwoBCover_holds`: every order-5 element commutes with a `BabyInv 1`
involution, and `exists_conj_pow_zFive_or_sFiveA`): every element of order 5 is conjugate to
`zFive ^ c` or `sFiveA ^ c` with `5 ∤ c`.  `T5` is the set of these `8` elements.
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.Monster.B.Pinned

/-- `zFive ^ c`, `sFiveA ^ c` for `c = 1, …, 4` -/
@[expose] noncomputable def T5 : Set B :=
  {y | ∃ c : ℕ, ¬ 5 ∣ c ∧ (y = zFive ^ c ∨ y = sFiveA ^ c)}

theorem hT_5 : ∀ s : B, orderOf s = 5 → ∃ t ∈ T5, IsConj t s := by
  intro s hs
  obtain ⟨c, hc, g, hg | hg⟩ := CFSG.HardMathSupport.Dickson.I271.tabBFive_hconj s hs
  · exact ⟨_, ⟨c, hc, Or.inl rfl⟩, isConj_iff.2 ⟨g, hg⟩⟩
  · exact ⟨_, ⟨c, hc, Or.inr rfl⟩, isConj_iff.2 ⟨g, hg⟩⟩

end CFSG.LeanEval.Ore.BD
