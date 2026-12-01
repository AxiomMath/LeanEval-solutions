module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core

/-!
# M-3B P16: `3 ∣ |C_R(aR)|` from an explicit element of order 3
-/

public section

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

theorem C3_order : orderOf C3 = 3 := orderOf_eq_prime C3_pow3 C3_ne_one

theorem H3_S1 : 3 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({S1} : Set Γ)) := by
  have hle : Subgroup.zpowers C3 ≤ rhoH0.range ⊓ Subgroup.centralizer ({S1} : Set Γ) := by
    rw [Subgroup.zpowers_le]
    exact ⟨C3_mem, Subgroup.mem_centralizer_singleton_iff.2 C3_comm_a⟩
  have := Subgroup.card_dvd_of_le hle
  rwa [Nat.card_zpowers, C3_order] at this

end CFSG.LeanEval.Ore.M3B.H5

end
