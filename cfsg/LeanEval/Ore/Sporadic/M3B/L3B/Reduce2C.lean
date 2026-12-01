module

public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce2B

/-!
# L3B piece 2c: the 3-part of `g` cannot have order `3`

If `g = tbw^e · g₂` with `g₂ ∈ H0` a 2-element, take a Sylow 2-subgroup `T` of `H0` containing `g₂`
and a `T`-conjugate `x` of `zH0` (so `ρ x = -1`).  Since `T ∩ ker ρ = 1`, `x` is central in `T`,
hence commutes with `g₂`; it commutes with `tbw` as `x ∈ H0`.  So `x` is a 2B involution commuting
with `g`, and `noHmat_false` gives an `HmatG`-conjugate of `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure CFSG.LeanEval.Ore.M CFSG.Monster.Existence

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **L3B piece 2c.** -/
theorem two_part_false (hker : rhoH0.ker = QQ.subgroupOf H0)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    {g t' : Gmat} (h : L3BPair g t') {g₂ : Gmat} (hg₂H : g₂ ∈ H0)
    (hg₂ : ∃ a : ℕ, orderOf g₂ = 2 ^ a) (hgg : g * g₂⁻¹ ∈ Subgroup.zpowers tbw) : False := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 := ker_h3 hker
  obtain ⟨a, ha⟩ := hg₂
  set g₂H : H0 := ⟨g₂, hg₂H⟩ with hg₂Hdef
  have hg₂Ho : orderOf g₂H = 2 ^ a := by rw [hg₂Hdef, Subgroup.orderOf_mk]; exact ha
  have hpg : IsPGroup 2 (Subgroup.zpowers g₂H) :=
    IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hg₂Ho])
  have hpz : IsPGroup 2 (Subgroup.zpowers zH0) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz2, pow_one])
  obtain ⟨T, hT⟩ := hpg.exists_le_sylow
  obtain ⟨T₀, hT₀⟩ := hpz.exists_le_sylow
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq H0 T₀ T
  have hzT₀ : zH0 ∈ (T₀ : Subgroup H0) := hT₀ (Subgroup.mem_zpowers zH0)
  set x : H0 := u * zH0 * u⁻¹ with hxdef
  have hxT : x ∈ (T : Subgroup H0) := by
    have hm : u * zH0 * u⁻¹ ∈ ((u • T₀ : Sylow 2 H0) : Subgroup H0) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul zH0 (MulAut.conj u) _ hzT₀
    rwa [hu] at hm
  have hxo : orderOf x = 2 := by
    rw [hxdef, ← hz2]
    exact orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective zH0
  have hρx : rhoH0 x = -1 := by
    rw [hxdef, map_mul, map_mul, map_inv, hzρ, mul_neg, mul_one, neg_mul, mul_inv_cancel]
  -- `x` is central in `T`
  have hxc : ∀ t ∈ (T : Subgroup H0), t * x = x * t := by
    intro t ht
    have hker1 : t * x * t⁻¹ * x⁻¹ ∈ rhoH0.ker := by
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hρx]
      have e : rhoH0 t * -1 * (rhoH0 t)⁻¹ = -1 := by
        rw [mul_neg_one, neg_mul, mul_inv_cancel]
      rw [e]; exact mul_inv_cancel _
    have hT1 : t * x * t⁻¹ * x⁻¹ ∈ (T : Subgroup H0) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ht hxT) (Subgroup.inv_mem _ ht))
        (Subgroup.inv_mem _ hxT)
    have hd3 := h3 _ hker1
    obtain ⟨k, hk⟩ := T.isPGroup' ⟨_, hT1⟩
    have hd2 : orderOf (t * x * t⁻¹ * x⁻¹) ∣ 2 ^ k := by
      apply orderOf_dvd_of_pow_eq_one
      have := congrArg Subtype.val hk
      simpa using this
    have hcop : Nat.Coprime (2 ^ k) (3 ^ 13) := Nat.Coprime.pow k 13 (by norm_num)
    have h1 : orderOf (t * x * t⁻¹ * x⁻¹) = 1 :=
      (Nat.coprime_self _).mp (Nat.Coprime.coprime_dvd_left hd2 (Nat.Coprime.coprime_dvd_right hd3 hcop))
    have hc1 := orderOf_eq_one_iff.mp h1
    calc t * x = (t * x * t⁻¹ * x⁻¹) * (x * t) := by group
      _ = x * t := by rw [hc1, one_mul]
  have hg₂x : (x : Gmat) * g₂ = g₂ * x := by
    have := hxc g₂H (hT (Subgroup.mem_zpowers g₂H))
    exact (congrArg Subtype.val this).symm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgg
  have hxt : (x : Gmat) * tbw ^ k = tbw ^ k * x := by
    have hc : Commute (x : Gmat) tbw := Subgroup.mem_centralizer_singleton_iff.mp x.2.2
    exact (hc.zpow_right k).eq
  have hgx : (x : Gmat) * g = g * x := by
    have : g = (g * g₂⁻¹) * g₂ := by group
    rw [this, ← hk]
    calc (x : Gmat) * (tbw ^ k * g₂) = (x * tbw ^ k) * g₂ := by group
      _ = tbw ^ k * (x * g₂) := by rw [hxt]; group
      _ = tbw ^ k * (g₂ * x) := by rw [hg₂x]
      _ = tbw ^ k * g₂ * x := by group
  have hx2 : IsConj xGmat (x : Gmat) := h2B x hxo (by rw [hρx, mfix_neg_one]; norm_num)
  obtain ⟨c, hc⟩ := noHmat_false (g := g) hx2 hgx
  exact h.hnH c hc

end CFSG.LeanEval.Ore.M3B
