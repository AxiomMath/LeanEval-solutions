module

public import LeanEval.Ore.Sporadic.B.C23.Global

/-!
# B, 23: the prime-power parts of `|C_B(z)|` for `z` of order 23

`B23_parts` is the statement of `B23_open_parts` (with the tight 2-part: `v₂ ≤ 1`).
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem B23_not_sq (z : B) :
    ¬ 23 ^ 2 ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro h
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have h2 : 23 ^ 2 ∣ Nat.card B := h.trans (Subgroup.card_subgroup_dvd_card _)
  rw [card_B] at h2
  norm_num at h2

theorem B23_parts (z : B) (hz : orderOf z = 23) :
    ∀ qa ∈ [(23, 1), (2, 10)], ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro qa hqa
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl
  · exact B23_not_sq z
  · intro h
    exact B23.B23_two_part z hz (Dvd.dvd.trans (by norm_num) h)

end CFSG.LeanEval.Ore
