module

public import CFSG.Sporadic.Schreier.Co3Order
public import LeanEval.Ore.Sporadic.Co3.Search

/-!
# Co3: the stabiliser chain of `co3P` in the form needed by `Search`

Base points are `0, …, 6`.  `G^(i)` is the pointwise stabiliser in `co3P` of the first `i` base
points (`co3Chain.levelSubgroup i`).
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3

theorem hQ : ValidSchreier co3Chain := co3Chain_valid.1

theorem base_map : co3Chain.base.toList.map Fin.val = [0, 1, 2, 3, 4, 5, 6] :=
  Co3_order_coprime_generators.2.2.2.2.1

theorem base_eq : co3Chain.base.toList = (List.range 7).map (Fin.ofNat 276) := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [base_map, List.map_map]
  decide

theorem baseCount_eq : co3Chain.baseCount = 7 := by
  have := congrArg List.length base_eq
  simpa using this

theorem fixes_iff (i : ℕ) (hi : i ≤ 7) (g : P) :
    (∀ b ∈ co3Chain.base.toList.take i, g b = b) ↔ ∀ j < i, app g j = j := by
  rw [base_eq, ← List.map_take, List.take_range, Nat.min_eq_left hi]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hj' : j < 276 := by omega
  have : (Fin.ofNat 276 j) = ⟨j, hj'⟩ := Fin.ext (Nat.mod_eq_of_lt hj')
  rw [this, app, dif_pos hj', Fin.ext_iff]

theorem mem_level_iff (i : ℕ) (hi : i ≤ 7) (g : P) :
    g ∈ co3Chain.levelSubgroup i ↔ g ∈ co3P ∧ ∀ j < i, app g j = j := by
  rw [co3Chain.mem_levelSubgroup_iff hQ i (by rw [baseCount_eq]; exact hi), ← fixes_iff i hi]
  rfl

theorem base_trivial : ∀ x ∈ co3P, (∀ j < 7, app x j = j) → x = 1 := by
  intro x hx hfix
  have : x ∈ co3Chain.levelSubgroup 7 := (mem_level_iff 7 le_rfl x).2 ⟨hx, hfix⟩
  have h7 : co3Chain.levelSubgroup 7 = ⊥ := by
    have := co3Chain.levelSubgroup_terminal_eq_bot hQ
    rwa [baseCount_eq] at this
  rw [h7] at this
  exact Subgroup.mem_bot.1 this

end CFSG.LeanEval.Ore.Co3S
