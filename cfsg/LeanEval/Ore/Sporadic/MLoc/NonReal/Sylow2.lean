module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# A 2-subgroup is conjugate into a fixed subgroup of maximal 2-power order

(Copy of `M11.exists_conj_le_of_isMaximalTwoSubgroup` + `IsMaximalTwoSubgroup.of_card`, generic.)
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

open scoped Pointwise

variable {G : Type*} [Group G]

theorem exists_conj_into_two_subgroup [Finite G] {T L R : Subgroup G} {k : ℕ}
    (hTL : T ≤ L) (hT : Nat.card T = 2 ^ k) (hk : ¬ 2 ^ (k + 1) ∣ Nat.card L)
    (hRL : R ≤ L) (hR : IsPGroup 2 R) : ∃ m ∈ L, ∀ r ∈ R, m * r * m⁻¹ ∈ T := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTmax : ∀ P : Subgroup G, P ≤ L → IsPGroup 2 P → T ≤ P → P = T := by
    intro P hPL hP hSP
    haveI : Finite P := Finite.of_injective _ (Subgroup.inclusion_injective hPL)
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hP
    have hdvd : Nat.card P ∣ Nat.card L := by
      have := Subgroup.card_dvd_of_le hPL
      exact this
    have hnk : n ≤ k := by
      by_contra h
      exact hk ((pow_dvd_pow 2 (by omega : k + 1 ≤ n)).trans (hn ▸ hdvd))
    have hcard : Nat.card P ≤ Nat.card T := by
      rw [hn, hT]
      exact Nat.pow_le_pow_right (by norm_num) hnk
    exact (Subgroup.eq_of_le_of_card_ge hSP hcard).symm
  have hT2 : IsPGroup 2 T := IsPGroup.of_card hT
  have hTl : IsPGroup 2 (T.subgroupOf L) :=
    hT2.of_equiv (Subgroup.subgroupOfEquivOfLe hTL).symm
  obtain ⟨P, hP⟩ := hTl.exists_le_sylow
  have hPT : (P : Subgroup ↥L).map L.subtype = T :=
    hTmax _ (Subgroup.map_subtype_le _) (P.isPGroup'.map _) fun t ht =>
      Subgroup.mem_map.2 ⟨⟨t, hTL ht⟩, hP ht, rfl⟩
  have hRl : IsPGroup 2 (R.subgroupOf L) := hR.of_equiv (Subgroup.subgroupOfEquivOfLe hRL).symm
  obtain ⟨Q, hQ⟩ := hRl.exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq ↥L Q P
  refine ⟨m, m.2, fun r hr => ?_⟩
  have hrQ : (⟨r, hRL hr⟩ : ↥L) ∈ (Q : Subgroup ↥L) := hQ hr
  have hmem : MulAut.conj m ⟨r, hRL hr⟩ ∈ (P : Subgroup ↥L) := by
    rw [← hm, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hrQ
  rw [← hPT]
  exact Subgroup.mem_map.2 ⟨_, hmem, by simp [MulAut.conj_apply]⟩

end CFSG.LeanEval.Ore.M.NonReal
