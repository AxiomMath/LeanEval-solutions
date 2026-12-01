module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenMinimalPair

@[expose] public section

/-! Signed pair cancellation bounds for a minimal Nielsen representative. -/

namespace Submission.NielsenSignedPair

open Submission.NielsenPairMoves
open Submission.NielsenMinimalPair
open Submission.FreeGroupCancellationLength
open scoped commutatorElement

abbrev Letter := Fin 2 × Bool

def entry (p : F × F) (i : Fin 2) : F := if i = 0 then p.1 else p.2

def value (p : F × F) (a : Letter) : F := if a.2 then entry p a.1 else (entry p a.1)⁻¹

theorem signed_pair_nielsen (p : F × F) (a b : Letter) (hne : a.1 ≠ b.1) :
    NielsenEquivalent p (value p a, value p b) := by
  rcases p with ⟨x, y⟩
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  have hbase : NielsenEquivalent (x, y) (entry (x, y) i, entry (x, y) j) := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact NielsenEquivalent.refl _
    · exact NielsenEquivalent.swap x y
    · exact (hne rfl).elim
  cases s <;> cases t
  · exact hbase.trans ((NielsenEquivalent.invert _ _).trans
      (Submission.NielsenShortPair.invert_right _ _))
  · exact hbase.trans (NielsenEquivalent.invert _ _)
  · exact hbase.trans (Submission.NielsenShortPair.invert_right _ _)
  · exact hbase

theorem signed_pair_weight (p : F × F) (a b : Letter) (hne : a.1 ≠ b.1) :
    weight p = weight (value p a, value p b) := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp_all [value, entry, weight, Nat.add_comm]

theorem signed_pair_minimal {p : F × F} (hp : IsMinimal p)
    (a b : Letter) (hne : a.1 ≠ b.1) : IsMinimal (value p a, value p b) :=
  hp.of_nielsen (signed_pair_nielsen p a b hne) (signed_pair_weight p a b hne)

theorem value_ne_one {p : F × F} (hp : ⁅p.1, p.2⁆ ≠ 1) (a : Letter) :
    value p a ≠ 1 := by
  have hx : p.1 ≠ 1 := by intro hx; exact hp (by simp [hx])
  have hy : p.2 ≠ 1 := by intro hy; exact hp (by simp [hy])
  rcases a with ⟨i, s⟩
  fin_cases i <;> cases s <;> simp_all [value, entry]

/-- Every reduced adjacent signed pair cancels at most half of either word. -/
theorem twice_cancellation_le {p : F × F} (hmin : IsMinimal p)
    (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) (a b : Letter)
    (hred : a.1 = b.1 → a.2 = b.2) :
    2 * cancellation (value p a) (value p b) ≤ length (value p a) ∧
    2 * cancellation (value p a) (value p b) ≤ length (value p b) := by
  by_cases hi : a.1 = b.1
  · have he : a = b := Prod.ext hi (hred hi)
    subst b
    have h := twice_self_cancellation_lt (value p a) (value_ne_one hnoncomm a)
    exact ⟨Nat.le_of_lt h, Nat.le_of_lt h⟩
  · exact (signed_pair_minimal hmin a b hi).twice_cancellation_le

/-- A repeated signed generator already makes the triple inequality strict. -/
theorem triple_strict_of_repeat {p : F × F} (hmin : IsMinimal p)
    (hnoncomm : ⁅p.1, p.2⁆ ≠ 1) (a b c : Letter)
    (hab : a.1 = b.1 → a.2 = b.2) (hbc : b.1 = c.1 → b.2 = c.2)
    (hrepeat : a = b ∨ b = c) :
    cancellation (value p a) (value p b) + cancellation (value p b) (value p c) <
      length (value p b) := by
  have h₁ := twice_cancellation_le hmin hnoncomm a b hab
  have h₂ := twice_cancellation_le hmin hnoncomm b c hbc
  have hs := twice_self_cancellation_lt (value p b) (value_ne_one hnoncomm b)
  rcases hrepeat with hrepeat | hrepeat
  · subst a
    omega
  · subst c
    omega

end Submission.NielsenSignedPair
