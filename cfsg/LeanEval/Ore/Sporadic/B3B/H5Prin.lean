module

public import LeanEval.Ore.Sporadic.B3B.H5W

/-!
# H5a: the admissibility principle `t ∈ ⟨g⟩ ⇒ g ^ ord(ψ g) ≠ 1`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] [Finite G]

namespace Setup

variable {D : ConjData G} (hD : Setup D)

include hD

theorem exists_pow_t {g : G} (ht : D.t ∈ Subgroup.zpowers g) : ∃ n : ℕ, g ^ n = D.t := by
  have := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.2 ht
  obtain ⟨n, hn⟩ := this
  exact ⟨n, hn⟩

theorem principle {g : G} (hg : g ∈ D.Act) (ht : D.t ∈ Subgroup.zpowers g) :
    g ^ orderOf (D.psi g) ≠ 1 := by
  intro h1
  obtain ⟨n, hn⟩ := exists_pow_t hD ht
  have hp : (D.psi g) ^ n = 1 := by rw [← D.psi_pow hg, hn, D.psi_t]
  obtain ⟨q, hq⟩ := orderOf_dvd_of_pow_eq_one hp
  apply D.t_ne_one
  rw [← hn, hq, pow_mul, h1, one_pow]

/-- `(g ^ (k k)) ^ (3^a) = 1 ⇒ g ^ m = 1` for `m = 3^a k`, `3 ∤ k` -/
theorem pow_m_eq_one {g : G} (hg : g ∈ D.Act) {a k : ℕ} (hk : ¬ 3 ∣ k)
    (hm : orderOf (D.psi g) = 3 ^ a * k) (h : (g ^ (k * k)) ^ (3 ^ a) = 1) : g ^ orderOf (D.psi g) = 1 := by
  have hmem := hD.pow_psi_mem hg
  obtain ⟨j, hj⟩ := hmem
  have hj' : D.t ^ j = g ^ orderOf (D.psi g) := hj
  have h1 : (g ^ orderOf (D.psi g)) ^ k = 1 := by
    rw [hm, ← pow_mul, ← h, ← pow_mul]
    congr 1; ring
  rw [← hj', ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t] at h1
  have h3 : (3 : ℤ) ∣ j * k := by exact_mod_cast h1
  have hk3 : ¬ (3 : ℤ) ∣ (k : ℤ) := by exact_mod_cast hk
  have : (3 : ℤ) ∣ j := (Int.prime_three.dvd_or_dvd h3).resolve_right hk3
  rw [← hj']
  rw [← orderOf_dvd_iff_zpow_eq_one, D.orderOf_t]
  exact_mod_cast this

end Setup

end CFSG.LeanEval.Ore.B3B
