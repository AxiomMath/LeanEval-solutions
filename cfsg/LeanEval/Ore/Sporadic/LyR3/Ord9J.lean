module

public import LeanEval.Ore.Sporadic.LyR3.Ord9
public import LeanEval.Ore.Sporadic.LyR3.LyonsData

/-!
# Ly, order 9: elements of order 9 of `C(x₁)` are commutators
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.Recognition.LyonsSims

/-- the inverting element for an element of order 9 of `C(x₁)` -/
theorem exists_b_ord9_J {g : J} (hg : g ∈ centralizer ({x1J} : Set J)) (h9 : orderOf g = 9) :
    ∃ b : J, ∃ κ j : ℕ, κ % 3 = 2 ∧ b * x1J * b⁻¹ = x1J⁻¹ ∧ b * g * b⁻¹ = g ^ κ * x1J ^ j := by
  obtain ⟨s, hs⟩ := x1J_real
  obtain ⟨e⟩ := lyons_spec.2.2.1
  exact W33.exists_b_ord9 lyons_spec.1 hs x1J_perfect e lift_order3_J hg h9

/-- every element of order 9 of `C(x₁)` is a commutator -/
theorem comm_ord9_of_mem_M {g : J} (hg : g ∈ centralizer ({x1J} : Set J)) (h9 : orderOf g = 9) :
    g ∈ commutatorSet J := by
  obtain ⟨b, κ, j, hκ, hbz, hbg⟩ := exists_b_ord9_J hg h9
  have hz3 : x1J ^ 3 = 1 := by rw [← lyons_spec.1]; exact pow_orderOf_eq_one x1J
  exact W33.comm_of_inverting h9 hz3 (mem_centralizer_singleton_iff.1 hg) hbz hκ hbg

end CFSG.LeanEval.Ore.LyR3
