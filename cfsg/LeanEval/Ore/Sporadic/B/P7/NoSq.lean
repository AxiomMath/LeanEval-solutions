module

public import CFSG.Monster.Existence.StdOdd.Cert.Base
public import Mathlib.GroupTheory.Sylow

/-!
# An elementary abelian Sylow subgroup of order `p²` rules out elements of order `p²`
-/

public section

namespace CFSG.LeanEval.Ore.P7

open Subgroup CFSG.Monster.Existence.StdOdd.Cert

theorem no_order_sq_of_elementary {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hp3 : ¬ p ^ 3 ∣ Nat.card G) {x₀ y₀ : G} (hx₀ : orderOf x₀ = p) (hy₀ : orderOf y₀ = p)
    (h : Commute x₀ y₀) (hind : y₀ ∉ zpowers x₀) (z : G) : orderOf z ≠ p ^ 2 := by
  intro hz
  obtain ⟨S, hS⟩ := exists_sylow_eq_commProd hp3 hx₀ hy₀ h hind
  have hzp : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hz])
  obtain ⟨S', hS'⟩ := hzp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S S'
  have hzS' : z ∈ (S' : Subgroup G) := hS' (mem_zpowers z)
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hzS'
  rw [hS] at hzS'
  obtain ⟨a, b, hab⟩ := hzS'
  have hxp : x₀ ^ p = 1 := hx₀ ▸ pow_orderOf_eq_one x₀
  have hyp : y₀ ^ p = 1 := hy₀ ▸ pow_orderOf_eq_one y₀
  have hp1 : (x₀ ^ a * y₀ ^ b) ^ p = 1 := by
    have hc : Commute (x₀ ^ a) (y₀ ^ b) := h.zpow_zpow a b
    have h1 : (x₀ ^ a) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp, one_zpow]
    have h2 : (y₀ ^ b) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyp, one_zpow]
    rw [hc.mul_pow, h1, h2, one_mul]
  have hzp1 : z ^ p = 1 := by
    have e : (MulAut.conj g)⁻¹ • z = g⁻¹ * z * g := by
      simp [MulAut.smul_def, MulAut.conj_apply]
    rw [e] at hab
    have : (g⁻¹ * z * g) ^ p = 1 := by rw [hab]; exact hp1
    have e2 : (g⁻¹ * z * g) ^ p = g⁻¹ * z ^ p * g := by
      have := conj_pow (a := g⁻¹) (b := z) (i := p)
      simpa using this
    rw [e2] at this
    have : z ^ p = g * (g⁻¹ * z ^ p * g) * g⁻¹ := by group
    rw [this, ‹g⁻¹ * z ^ p * g = 1›]; group
  have hdvd := orderOf_dvd_of_pow_eq_one hzp1
  rw [hz] at hdvd
  have hle := Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd
  have h2 := (Fact.out : p.Prime).two_le
  nlinarith

end CFSG.LeanEval.Ore.P7
