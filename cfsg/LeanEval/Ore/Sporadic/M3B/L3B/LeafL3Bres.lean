module

public import LeanEval.Ore.Sporadic.M3B.L3B.Assemble
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafL3Bres9
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9even
public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Main
public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat

/-!
# M-3B leaf `leaf_L3Bres`

`L3Bres` (`L3B/Assemble.lean`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- (subtask) order `27` with `4 ∣ o(g₂)`: same conclusion. -/
def L3Bres27 : Prop := ∀ g₃ g₂ : Gmat, g₃ ∈ M3B.H0 → g₂ ∈ M3B.H0 → g₃ * g₂ = g₂ * g₃ →
  tbw ∈ Subgroup.zpowers g₃ → orderOf g₃ = 27 → (∃ b : ℕ, orderOf g₂ = 2 ^ b) → 4 ∣ orderOf g₂ →
  ∃ x : Gmat, IsConj xGmat x ∧ x * (g₃ * g₂) = (g₃ * g₂) * x

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- A Sylow-2 argument inside `C = C_{H0}(g₃)`: an involution `x₀ ∈ C` with `ρ x₀ = -1` can be
conjugated (in `C`) to commute with a given commuting 2-element `g₂`. -/
theorem exists_neg_inv_comm (hker : rhoH0.ker = QQ.subgroupOf H0) (g₃ g₂ x₀ : H0)
    (hc : g₂ * g₃ = g₃ * g₂) (hx₀c : x₀ * g₃ = g₃ * x₀) (hx₀o : orderOf x₀ = 2)
    (hx₀ρ : rhoH0 x₀ = -1) (hg₂ : ∃ a : ℕ, orderOf g₂ = 2 ^ a) :
    ∃ x : H0, orderOf x = 2 ∧ rhoH0 x = -1 ∧ x * g₃ = g₃ * x ∧ x * g₂ = g₂ * x := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 := M3B.ker_h3 hker
  obtain ⟨a, ha⟩ := hg₂
  let C : Subgroup H0 := Subgroup.centralizer {g₃}
  have hg₂C : g₂ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hc
  have hxC : x₀ ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hx₀c
  set g₂H : C := ⟨g₂, hg₂C⟩ with hg₂Hdef
  set zC : C := ⟨x₀, hxC⟩ with hzCdef
  have hg₂Ho : orderOf g₂H = 2 ^ a := by rw [hg₂Hdef, Subgroup.orderOf_mk]; exact ha
  have hz2 : orderOf zC = 2 := by rw [hzCdef, Subgroup.orderOf_mk]; exact hx₀o
  have hpg : IsPGroup 2 (Subgroup.zpowers g₂H) :=
    IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hg₂Ho])
  have hpz : IsPGroup 2 (Subgroup.zpowers zC) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz2, pow_one])
  obtain ⟨T, hT⟩ := hpg.exists_le_sylow
  obtain ⟨T₀, hT₀⟩ := hpz.exists_le_sylow
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq C T₀ T
  have hzT₀ : zC ∈ (T₀ : Subgroup C) := hT₀ (Subgroup.mem_zpowers zC)
  set x : C := u * zC * u⁻¹ with hxdef
  have hxT : x ∈ (T : Subgroup C) := by
    have hm : u * zC * u⁻¹ ∈ ((u • T₀ : Sylow 2 C) : Subgroup C) := by
      rw [Sylow.coe_subgroup_smul]
      exact Subgroup.smul_mem_pointwise_smul zC (MulAut.conj u) _ hzT₀
    rwa [hu] at hm
  have hxo : orderOf x = 2 := by
    rw [hxdef, ← hz2]
    exact orderOf_injective (MulAut.conj u).toMonoidHom (MulAut.conj u).injective zC
  have hρx : rhoH0 (x : H0) = -1 := by
    have : rhoH0 (zC : H0) = -1 := hx₀ρ
    rw [hxdef, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv,
      this, mul_neg, mul_one, neg_mul, mul_inv_cancel]
  have hxc : ∀ t ∈ (T : Subgroup C), t * x = x * t := by
    intro t ht
    have hker1 : ((t * x * t⁻¹ * x⁻¹ : C) : H0) ∈ rhoH0.ker := by
      rw [MonoidHom.mem_ker]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hρx]
      have e : rhoH0 (t : H0) * -1 * (rhoH0 (t : H0))⁻¹ = -1 := by
        rw [mul_neg_one, neg_mul, mul_inv_cancel]
      rw [e]; exact mul_inv_cancel _
    have hT1 : t * x * t⁻¹ * x⁻¹ ∈ (T : Subgroup C) :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ht hxT) (Subgroup.inv_mem _ ht))
        (Subgroup.inv_mem _ hxT)
    have hd3 := h3 _ hker1
    rw [Subgroup.orderOf_coe] at hd3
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
  refine ⟨(x : H0), ?_, hρx, ?_, ?_⟩
  · exact (Subgroup.orderOf_coe x).trans hxo
  · exact Subgroup.mem_centralizer_singleton_iff.mp x.2
  · have := hxc g₂H (hT (Subgroup.mem_zpowers g₂H))
    exact (congrArg Subtype.val this).symm

/-- `L3Bres27`: for `g₃` of order `27` and a commuting 2-element `g₂` with `4 ∣ o(g₂)`, the
product commutes with a 2B involution; the proof uses the Jordan-type analysis of `ρ(g₃)`
(`Res27*` modules), which forces `g₂`'s image to have order `≤ 2`. -/
theorem l3bres27 : L3Bres27 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g₃ g₂ h3 h2 hc hbw ho27 ⟨b, hb⟩ h4
  exfalso
  have hker := h9_hker
  have hcard3 : (Nat.card rhoH0.range).factorization 3 = 7 := by
    rw [CFSG.LeanEval.Ore.M3B.card_rhoH0_range]
    have e : 2 * 448345497600 = 3 ^ 7 * 410009600 := by norm_num
    rw [e, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  set G3 : H0 := ⟨g₃, h3⟩
  set G2 : H0 := ⟨g₂, h2⟩
  have hG3o : orderOf G3 = 27 := by rw [Subgroup.orderOf_mk]; exact ho27
  have hG2o : orderOf G2 = 2 ^ b := by rw [Subgroup.orderOf_mk]; exact hb
  have hcH : G3 * G2 = G2 * G3 := Subtype.ext hc
  have hgens := gen_mem_range
  have hA : (rhoH0 G3 : GL (Fin 12) (ZMod 3)) ∈ rhoH0.range := ⟨G3, rfl⟩
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((show orderOf G3 = 3 ^ 3 by rw [hG3o]; norm_num) ▸ orderOf_map_dvd rhoH0 G3)
  have h9 := N3.three_elem_pow9 rhoH0.range (hgens _ (by simp)) (hgens _ (by simp))
    (hgens _ (by simp)) hcard3 _ hA k hk
  have hne3 : (rhoH0 G3) ^ 3 ≠ 1 := by
    intro h
    have hq : G3 ^ 3 ∈ rhoH0.ker := by rw [MonoidHom.mem_ker, map_pow]; exact h
    rw [hker] at hq
    have := QQ_pow3 _ (Subgroup.mem_subgroupOf.mp hq)
    have h27 : (G3 : Gmat) ^ 9 = 1 := by
      rw [show 9 = 3 * 3 by rfl, pow_mul]; simpa using this
    have := orderOf_dvd_of_pow_eq_one h27
    rw [ho27] at this
    omega
  have hy : rhoH0 G2 * rhoH0 G3 = rhoH0 G3 * rhoH0 G2 := by rw [← map_mul, ← map_mul, hcH.symm]
  have hsq := M3B.L27.two_elem_sq_of_order9 rhoH0.range (hgens _ (by simp)) (hgens _ (by simp))
    (hgens _ (by simp)) hcard3 _ hA h9 hne3 (rhoH0 G2) hy b (by
      rw [← map_pow]; rw [← hG2o, pow_orderOf_eq_one, map_one])
  have hker2 : G2 ^ 2 ∈ rhoH0.ker := by rw [MonoidHom.mem_ker, map_pow]; exact hsq
  rw [hker] at hker2
  have hq3 : (g₂ ^ 2) ^ 3 = 1 := QQ_pow3 _ (Subgroup.mem_subgroupOf.mp hker2)
  have h6 : g₂ ^ 6 = 1 := by rw [← hq3]; group
  have h2d : orderOf g₂ ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have := Nat.le_of_dvd (by norm_num) (h4.trans h2d)
  have h4' : 4 ∣ 6 := h4.trans h2d
  omega

/-- If commuting `x, y` have coprime orders then `x ∈ ⟨x y⟩`. -/
theorem mem_zpowers_of_coprime {G : Type*} [Group G] {x y : G} (hc : x * y = y * x)
    (hcop : Nat.Coprime (orderOf x) (orderOf y)) : x ∈ Subgroup.zpowers (x * y) := by
  have hI : IsCoprime (orderOf y : ℤ) (orderOf x : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact hcop.symm
  obtain ⟨u, v, huv⟩ := hI
  refine ⟨(orderOf y : ℤ) * u, ?_⟩
  have hcm : Commute x y := hc
  have hy : y ^ ((orderOf y : ℤ) * u) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hx : x ^ ((orderOf y : ℤ) * u) = x := by
    have : (orderOf y : ℤ) * u = 1 - (orderOf x : ℤ) * v := by linarith
    rw [this, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
  show (x * y) ^ ((orderOf y : ℤ) * u) = x
  rw [hcm.mul_zpow, hx, hy, mul_one]

/-- `L3Bres` (`L3B/Assemble.lean`). -/
theorem leaf_L3Bres :
    L3Bres := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g t' h g₃ g₂ hgeq hc ⟨a, ha⟩ hb hcop hcase
  have hz : Subgroup.zpowers g ≤ M3B.H0 := Subgroup.zpowers_le.mpr h.hg
  have hg3 : 3 ∣ orderOf g := three_dvd_order h
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have ho : orderOf g = orderOf g₃ * orderOf g₂ := by
    rw [hgeq]; exact (Commute.orderOf_mul_eq_mul_orderOf_of_coprime hc hcop)
  have hm3 : g₃ ∈ Subgroup.zpowers g := by rw [hgeq]; exact mem_zpowers_of_coprime hc hcop
  have hm2 : g₂ ∈ Subgroup.zpowers g := by
    have := mem_zpowers_of_coprime hc.symm hcop.symm
    rwa [← hc, ← hgeq] at this
  have hbw : tbw ∈ Subgroup.zpowers g₃ := by
    have ho3 : orderOf g₃ = 9 ∨ orderOf g₃ = 27 := hcase.elim Or.inl (fun h => Or.inr h.1)
    have h3d : 3 ∣ orderOf g₃ := by rcases ho3 with e | e <;> rw [e] <;> norm_num
    have hn0 : orderOf g₃ ≠ 0 := by rcases ho3 with e | e <;> rw [e] <;> norm_num
    have hzo : orderOf (g₃ ^ (orderOf g₃ / 3)) = 3 := orderOf_pow_orderOf_div hn0 h3d
    have hzg : g₃ ^ (orderOf g₃ / 3) ∈ Subgroup.zpowers g :=
      Subgroup.pow_mem _ hm3 _
    have := M3B.mem_zpowers_of_order3 hg0 hg3 h.htbw hzg (tbCommData.orderOf_z) hzo
    exact (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g₃) _)) this
  subst hgeq
  rcases hcase with h9 | ⟨h27, h4⟩
  · exact l3bres9 g₃ g₂ (hz hm3) (hz hm2) hc hbw h9 hb
  · exact l3bres27 g₃ g₂ (hz hm3) (hz hm2) hc hbw h27 hb h4

end CFSG.LeanEval.Ore.M
