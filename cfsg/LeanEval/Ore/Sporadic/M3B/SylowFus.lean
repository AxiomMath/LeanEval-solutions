module

public import LeanEval.Ore.Sporadic.M3B.StepPrime
public import Mathlib.GroupTheory.Sylow

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- Elements of order `p` in a group whose Sylow `p`-subgroups have order `p` are conjugate
up to a power. -/
theorem sylow_fusion [Finite G] {p : ℕ} (hp : p.Prime) (hG : ¬ p ^ 2 ∣ Nat.card G) {y z : G}
    (hy : orderOf y = p) (hz : orderOf z = p) :
    ∃ h : G, ∃ k : ℤ, ¬ (p : ℤ) ∣ k ∧ h * z * h⁻¹ = y ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsyl : ∀ w : G, orderOf w = p → ∃ Q : Sylow p G, (Q : Subgroup G) = Subgroup.zpowers w := by
    intro w hw
    have hpg : IsPGroup p (Subgroup.zpowers w) := by
      refine IsPGroup.of_card (n := 1) ?_
      rw [Nat.card_zpowers, hw, pow_one]
    obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
    refine ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ ?_).symm⟩
    have hf : (Nat.card G).factorization p ≤ 1 := by
      by_contra hlt
      push Not at hlt
      apply hG
      exact (Nat.Prime.pow_dvd_iff_le_factorization hp Nat.card_pos.ne').mpr hlt
    rw [Sylow.card_eq_multiplicity, Nat.card_zpowers, hw]
    calc p ^ (Nat.card G).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hf
      _ = p := pow_one p
  obtain ⟨Qy, hQy⟩ := hsyl y hy
  obtain ⟨Qz, hQz⟩ := hsyl z hz
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Qz Qy
  have hzm : z ∈ (Qz : Subgroup G) := by rw [hQz]; exact Subgroup.mem_zpowers z
  have hmem : g * z * g⁻¹ ∈ ((g • Qz : Sylow p G) : Subgroup G) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul z (MulAut.conj g) _ hzm
  rw [hg, hQy] at hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  refine ⟨g, k, ?_, hk.symm⟩
  intro hd
  have hz1 : g * z * g⁻¹ ≠ 1 := by
    intro h
    have : z = 1 := by simpa [mul_inv_eq_one] using h
    rw [this, orderOf_one] at hz
    exact hp.one_lt.ne hz
  apply hz1
  rw [← hk]
  obtain ⟨m, rfl⟩ := hd
  rw [zpow_mul, ← hy, zpow_natCast, pow_orderOf_eq_one, one_zpow]

theorem orderOf_conj_eq (c x : G) : orderOf (c⁻¹ * x * c) = orderOf x := by
  have := orderOf_injective (MulAut.conj c⁻¹).toMonoidHom (MulAut.conj c⁻¹).injective x
  simpa [MulAut.conj_apply, mul_assoc] using this

/-- Subgroup version of `sylow_fusion`. -/
theorem sylow_fusion_sub [Finite G] {H : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hH : ¬ p ^ 2 ∣ Nat.card H) {y z : G} (hyH : y ∈ H) (hzH : z ∈ H)
    (hy : orderOf y = p) (hz : orderOf z = p) :
    ∃ h ∈ H, ∃ k : ℤ, ¬ (p : ℤ) ∣ k ∧ h * z * h⁻¹ = y ^ k := by
  obtain ⟨h, k, hk, he⟩ := sylow_fusion hp hH (y := (⟨y, hyH⟩ : H)) (z := ⟨z, hzH⟩)
    (by rw [Subgroup.orderOf_mk]; exact hy) (by rw [Subgroup.orderOf_mk]; exact hz)
  exact ⟨h, h.2, k, hk, by simpa using congrArg Subtype.val he⟩

end CFSG.LeanEval.Ore.M3B
