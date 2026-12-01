module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcPc
public import LeanEval.Ore.Sporadic.M3B.Syl.SylCover

/-!
# M-3B P9 (Sylow-2 data): `T̄` is a Sylow 2-subgroup of `R`; conjugacy of involutions into `T̄`
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

theorem gT_mem_R (j : ℕ) (hj : j < 14) : gT j ∈ rhoH0.range := by
  rw [← Kof_g0]
  have := nextG_mem g0 3 wlT hwT (show nextG g0 wlT j ∈ Kof (nextG g0 wlT) wlT.length from
    Subgroup.subset_closure ⟨j, by rw [wlT_len]; exact hj, rfl⟩)
  exact this

theorem Tbar_le_R : pcT gT 14 0 ≤ rhoH0.range := by
  unfold pcT
  rw [Subgroup.closure_le]
  rintro x ⟨j, -, hj, rfl⟩
  exact gT_mem_R j hj

theorem factorization_two : (Nat.card rhoH0.range).factorization 2 = 14 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [card_rhoH0_range]
  have e : 2 * 448345497600 = 2 ^ 14 * 54729675 := by norm_num
  rw [e, Nat.factorization_mul (by norm_num) (by norm_num)]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow (Fact.out : Nat.Prime 2)]
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  simp

theorem card_Tbar_sylow : Nat.card (pcT gT 14 0) = 2 ^ (Nat.card rhoH0.range).factorization 2 := by
  rw [factorization_two]; exact Tbar_card

/-- every involution of `R` is `R`-conjugate into `T̄` -/
theorem inv_conj_into_Tbar {A : GL (Fin 12) (ZMod 3)} (hA : A ∈ rhoH0.range) (h2 : orderOf A = 2) :
    ∃ g ∈ rhoH0.range, g⁻¹ * A * g ∈ pcT gT 14 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact exists_conj_into_sylow 2 rhoH0.range (pcT gT 14 0) Tbar_le_R card_Tbar_sylow hA (k := 1)
    (by simpa using h2)

end CFSG.LeanEval.Ore.M3B
