module

public import LeanEval.Ore.Sporadic.J4Two.PM3

/-!
# J4-2: every 2-element of `M24` is conjugate into `P_M`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CertificateChecks.KernelJ4Count.Stars

theorem card_range_starHom : Nat.card starHom.range = 244823040 := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange starHom).toEquiv, ker_starHom,
    card_Hj_quotient]

theorem PM_conj {m : Equiv.Perm (Fin 24)} (hm : m ∈ starHom.range) {k : Nat} (hk : orderOf m = 2 ^ k) :
    ∃ x ∈ starHom.range, x * m * x⁻¹ ∈ PM := by
  have hcard : Nat.card (PM.subgroupOf starHom.range) = 1024 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe PM_le_range).toEquiv, card_PM]
  have hsyl : ∃ P : Sylow 2 starHom.range, (P : Subgroup starHom.range) ≤ PM.subgroupOf starHom.range := by
    refine exists_sylow_le_of_factorization _ ?_
    rw [hcard, card_range_starHom]
    have h1 : (1024 : Nat) = 2 ^ 10 := by norm_num
    have h2 : (244823040 : Nat) = 2 ^ 10 * 239085 := by norm_num
    rw [h1, h2, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    simp
  have hord : orderOf (⟨m, hm⟩ : starHom.range) = 2 ^ k := by
    rw [← hk]; exact Subgroup.orderOf_mk _ _
  obtain ⟨x, hx⟩ := exists_conj_mem_of_two_power hsyl hord
  exact ⟨x, x.2, by simpa [Subgroup.mem_subgroupOf] using hx⟩

end CFSG.LeanEval.Ore.J4Two
