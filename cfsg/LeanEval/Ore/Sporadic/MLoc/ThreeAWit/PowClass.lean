module

public import LeanEval.Ore.Sporadic.Fi24D.ClassId
import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowClassFix1
import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowClassFix2
import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowClassFix3
import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowClassFix4

/-!
# The 3-parts of the odd-centraliser classes of `Fi24′`

For the 14 odd-centraliser classes `i` with `3 ∣ ordT i`, the power `rep i ^ (ordT i / 3)` lies in the class
`pow3Of i ∈ {3a, 3b, 3e}` (CTblLib power maps, `tools/gap`): proved by a fixed-point count certificate
(`Fi24D.fix_pow`, as in `MLoc/Good3AData/P2BFix*`) and `Fi24D.isConj_rep_of_ord_fix`.
-/

public section

namespace CFSG.LeanEval.Ore.M

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `(i, c)`: `rep i ^ (ordT i / 3)` is in class `c` (`3 = 3a`, `4 = 3b`, `7 = 3e`). -/
@[expose] def pow3L : List (Fin 108 × Fin 108) :=
  [(31, 4), (54, 4), (69, 7), (83, 4), (84, 4), (85, 4), (91, 4), (92, 4), (98, 3), (99, 3), (100, 7),
    (101, 7), (105, 4), (106, 4)]

/-- **The 3-parts.** -/
theorem pow3_isConj : ∀ p ∈ pow3L,
    IsConj (Fi24D.rep p.2) (Fi24D.rep p.1 ^ (Fi24D.ordT p.1 / 3)) := by
  have key : ∀ (i c : Fin 108), Fi24D.OrdFixUnique c → Fi24D.ordT c = 3 →
      Nat.card {x : Fin 306936 // Fi24D.rep i ^ (Fi24D.ordT i / 3) • x = x} = Fi24D.fixT c →
      (Fi24D.ordT i / 3 * 3 = Fi24D.ordT i ∧ 0 < Fi24D.ordT i / 3) →
      Fi24D.ordT i = Fi24D.ordT i →
      orderOf (Fi24D.rep i) = Fi24D.ordT i →
      IsConj (Fi24D.rep c) (Fi24D.rep i ^ (Fi24D.ordT i / 3)) := by
    intro i c hc ho hf ⟨hd, hpos⟩ _ hro
    refine Fi24D.isConj_rep_of_ord_fix c hc _ ?_ hf
    rw [ho, orderOf_pow_of_dvd hpos.ne' (by rw [hro]; exact ⟨3, hd.symm⟩), hro]
    generalize Fi24D.ordT i / 3 = m at hd hpos ⊢
    rw [← hd]
    simp [hpos.ne']
  have h3 : Fi24D.OrdFixUnique 3 := by decide
  have h4 : Fi24D.OrdFixUnique 4 := by decide
  have h7 : Fi24D.OrdFixUnique 7 := by decide
  intro p hp
  obtain ⟨i, c⟩ := p
  simp only [pow3L, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_31]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_54]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h7 (by decide) (by rw [PowFix.pf_69]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_83]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_84]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_85]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_91]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_92]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h3 (by decide) (by rw [PowFix.pf_98]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h3 (by decide) (by rw [PowFix.pf_99]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h7 (by decide) (by rw [PowFix.pf_100]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h7 (by decide) (by rw [PowFix.pf_101]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_105]; decide) (by decide) rfl (Fi24D.rep_orderOf _)
  · exact key _ _ h4 (by decide) (by rw [PowFix.pf_106]; decide) (by decide) rfl (Fi24D.rep_orderOf _)

end CFSG.LeanEval.Ore.M
