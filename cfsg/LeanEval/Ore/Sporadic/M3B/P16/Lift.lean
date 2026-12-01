module

public import LeanEval.Ore.Sporadic.M3B.L3B.SylowLift
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime

/-!
# P16: exact lifting of an order-5 conjugacy through a `5'`-kernel

If `ρ : G →* Γ` has kernel of order prime to `p`, `y z` of order `p` with `ρ z = ρ y`, then `z` and `y`
are conjugate in `G`.  (`lift_conj` gives `h z h⁻¹ = y^k`; applying `ρ` forces `k ≡ 1`.)
-/

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G Γ : Type*} [Group G] [Group Γ]

theorem lift_conj_exact' [Finite G] (ρ : G →* Γ) {p : ℕ} (hp : p.Prime)
    (hN : ¬ p ∣ Nat.card ρ.ker) {y z : G} (hy : orderOf y = p) (hz : orderOf z = p)
    (hρ : ρ z = ρ y) :
    ∃ h ∈ (Subgroup.zpowers y ⊔ ρ.ker : Subgroup G), h * z * h⁻¹ = y := by
  have hyz : z * y⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hρ, mul_inv_cancel]
  obtain ⟨h, hh, k, hk, he⟩ := lift_conj hp hN hy hz hyz
  refine ⟨h, hh, ?_⟩
  -- `ρ h` commutes with `ρ y`
  have hcomm : ∀ g ∈ (Subgroup.zpowers y ⊔ ρ.ker : Subgroup G), ρ g * ρ y = ρ y * ρ g := by
    have hle : (Subgroup.zpowers y ⊔ ρ.ker : Subgroup G) ≤
        (Subgroup.centralizer {ρ y}).comap ρ := by
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
      · intro g hg
        rw [MonoidHom.mem_ker] at hg
        exact Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_singleton_iff.mpr (by
          rw [hg, one_mul, mul_one]))
    intro g hg
    exact (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_comap.mp (hle hg)))
  have h1 : ρ y = (ρ y) ^ k := by
    have := congrArg ρ he
    rw [map_mul, map_mul, map_inv, hρ, map_zpow] at this
    have hc := hcomm h hh
    calc ρ y = ρ h * ρ y * (ρ h)⁻¹ := by rw [hc]; group
      _ = (ρ y) ^ k := this
  have hy1 : ρ y ≠ 1 := by
    intro h0
    apply hN
    have : y ∈ ρ.ker := h0
    rw [← hy]
    exact Subgroup.orderOf_dvd_natCard _ this
  have hoy : orderOf (ρ y) = p := by
    have hd : orderOf (ρ y) ∣ p := hy ▸ orderOf_map_dvd ρ y
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hy1
    · exact h
  have h2 : (ρ y) ^ (k - 1) = 1 := by
    rw [zpow_sub_one, ← h1, mul_inv_cancel]  -- placeholder shape
  have h3 : (p : ℤ) ∣ k - 1 := by
    rw [← hoy]; exact orderOf_dvd_iff_zpow_eq_one.mpr h2
  obtain ⟨m, hm⟩ := h3
  have hyk : y ^ k = y := by
    have : k = 1 + (p : ℤ) * m := by omega
    rw [this, zpow_add, zpow_one, zpow_mul, zpow_natCast, ← hy, pow_orderOf_eq_one, one_zpow, mul_one]
  rw [he, hyk]

theorem lift_conj_exact [Finite G] (ρ : G →* Γ) {p : ℕ} (hp : p.Prime)
    (hN : ¬ p ∣ Nat.card ρ.ker) {y z : G} (hy : orderOf y = p) (hz : orderOf z = p)
    (hρ : ρ z = ρ y) : ∃ h : G, h * z * h⁻¹ = y :=
  let ⟨h, _, e⟩ := lift_conj_exact' ρ hp hN hy hz hρ
  ⟨h, e⟩

end CFSG.LeanEval.Ore.M3B
