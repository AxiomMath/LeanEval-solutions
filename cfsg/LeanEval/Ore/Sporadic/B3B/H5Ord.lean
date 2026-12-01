module

public import LeanEval.Ore.Sporadic.B3B.H5L3

/-!
# H5a: orders in `C` versus orders in `Mod`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

theorem commutatorSet_conj {x : G} (c : G) (h : x ∈ commutatorSet G) : c * x * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨c * a * c⁻¹, c * b * c⁻¹, by simp only [commutatorElement_def]; group⟩

theorem commutatorSet_inv {x : G} (h : x ∈ commutatorSet G) : x⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨b, a, by simp only [commutatorElement_def]; group⟩

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem orderOf_psi_dvd {g : G} (hg : g ∈ D.Act) : orderOf (D.psi g) ∣ orderOf g := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← D.psi_pow hg, pow_orderOf_eq_one, D.psi_one]

theorem pow_psi_mem {g : G} (hg : g ∈ D.Act) : g ^ orderOf (D.psi g) ∈ Subgroup.zpowers D.t := by
  rw [← hD.ker _ (D.Act.pow_mem hg _), D.psi_pow hg, pow_orderOf_eq_one]

theorem orderOf_dvd_three_mul {g : G} (hg : g ∈ D.Act) : orderOf g ∣ 3 * orderOf (D.psi g) := by
  obtain ⟨k, hk⟩ := hD.pow_psi_mem hg
  have hk' : D.t ^ k = g ^ orderOf (D.psi g) := hk
  rw [mul_comm]
  apply orderOf_dvd_of_pow_eq_one
  rw [pow_mul, ← hk', ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.t_cube, one_zpow]

theorem orderOf_eq_or {g : G} (hg : g ∈ D.Act) :
    orderOf g = orderOf (D.psi g) ∨ orderOf g = 3 * orderOf (D.psi g) := by
  have h1 := hD.orderOf_psi_dvd hg
  have h2 := hD.orderOf_dvd_three_mul hg
  obtain ⟨c, hc⟩ := h1
  have hm : 0 < orderOf (D.psi g) := orderOf_pos _
  rw [hc] at h2 ⊢
  have : c ∣ 3 := by
    obtain ⟨d, hd⟩ := h2
    exact ⟨d, by nlinarith⟩
  rcases (Nat.dvd_prime Nat.prime_three).1 this with rfl | rfl
  · left; ring
  · right; ring

end Setup

end CFSG.LeanEval.Ore.B3B
