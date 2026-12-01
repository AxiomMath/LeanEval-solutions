module

public import LeanEval.Ore.Sporadic.M3B.P16.Lift

/-!
# P16 (5): centraliser surjection through a `5'`-kernel

If `ker ρ` has order prime to `5` and `z` has order 5, then `|C_{ρ(G)}(ρ z)|` divides `|C_G(z)|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G Γ : Type*} [Group G] [Group Γ]

theorem map_cent_eq [Finite G] (ρ : G →* Γ) (hN : ¬ 5 ∣ Nat.card ρ.ker) {z : G}
    (hz : orderOf z = 5) :
    (Subgroup.centralizer ({z} : Set G)).map ρ = ρ.range ⊓ Subgroup.centralizer ({ρ z} : Set Γ) := by
  apply le_antisymm
  · rintro c ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    have := Subgroup.mem_centralizer_singleton_iff.mp hg
    rw [← map_mul, ← map_mul, this]
  · rintro c ⟨⟨g0, rfl⟩, hc'⟩
    have hc := Subgroup.mem_centralizer_singleton_iff.mp hc'
    have hz' : orderOf (g0 * z * g0⁻¹) = 5 := by
      have := MulEquiv.orderOf_eq (MulAut.conj g0) z
      rw [MulAut.conj_apply] at this
      rw [this, hz]
    obtain ⟨h, hh, he⟩ := lift_conj_exact' ρ (p := 5) (by norm_num) hN hz hz' (by
      rw [map_mul, map_mul, map_inv]
      calc ρ g0 * ρ z * (ρ g0)⁻¹ = ρ z * ρ g0 * (ρ g0)⁻¹ := by rw [hc]
        _ = ρ z := by group)
    obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hh
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hrn : ρ n = 1 := hn
    have hx : (z ^ i * n * g0) * z = z * (z ^ i * n * g0) := by
      calc (z ^ i * n * g0) * z = ((z ^ i * n) * (g0 * z * g0⁻¹) * (z ^ i * n)⁻¹) *
            (z ^ i * n * g0) := by group
        _ = z * (z ^ i * n * g0) := by rw [he]
    refine ⟨z ^ (-i) * (z ^ i * n * g0), ?_, ?_⟩
    · refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      have hc2 : Commute (z ^ (-i)) z := (Commute.refl z).zpow_left (-i)
      have hc3 : Commute (z ^ i * n * g0) z := hx
      exact (hc2.mul_left hc3).eq
    · show ρ (z ^ (-i) * (z ^ i * n * g0)) = ρ g0
      rw [map_mul, map_mul, map_mul, hrn, mul_one, map_zpow, map_zpow]
      group

theorem card_dvd_cent [Finite G] (ρ : G →* Γ) (hN : ¬ 5 ∣ Nat.card ρ.ker) {z : G}
    (hz : orderOf z = 5) :
    Nat.card ↥(ρ.range ⊓ Subgroup.centralizer ({ρ z} : Set Γ)) ∣
      Nat.card ↥(Subgroup.centralizer ({z} : Set G)) := by
  rw [← map_cent_eq ρ hN hz]
  exact Subgroup.card_map_dvd _ _

end CFSG.LeanEval.Ore.M3B
