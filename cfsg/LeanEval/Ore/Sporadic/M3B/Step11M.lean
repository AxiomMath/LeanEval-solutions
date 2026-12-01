module

public import LeanEval.Ore.Sporadic.M3B.Step11
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import CFSG.HardMathSupport.Dickson.BMRows.M11Holds

/-!
# M-3B P17: `11 ∣ [C(tbw) : H0] - 1`

The generic `step11` with `H = H0`, `t = tbw`.  An element `x ∈ H0` of order 11 exists by Cauchy
(`11 ∣ |H0|`); by the corpus `exists_conj_pow_x11` it is `g x11^j g⁻¹`; `K = g · m12K · g⁻¹` has
`C(x) = ⟨x⟩ K` (`centElevenBound_holds`).  Remaining leaves (quantified over all such `x`, `g`, `j`):
* `hdat`: `|K ∩ C(tbw)| ∈ {54, 36}` (the M12 3-classes; owner: M12 class data);
* `hHx`: `|H0 ∩ C(x)| = 11·54` (P9's 11-table, 08b00363);
* `hrat`: `x` is rational in `H0` (P9 / Suz bridge).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Dickson.BMRows.M11 CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.AGLEmbedding.Norton.Gen11 CFSG.Monster.Generated CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterEleven
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- the conjugate `g · M12 · g⁻¹` -/
noncomputable def conjK (g : Gmat) : Subgroup Gmat :=
  m12K.map (MulAut.conj g).toMonoidHom

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- The `C(x) = ⟨x⟩ K` structure for `x = g x11^j g⁻¹`. -/
theorem conjK_struct {x g : Gmat} {j : ℕ} (hgj : x = g * gw gen11W0 ^ j * g⁻¹)
    (hne : gw gen11W0 ^ j ≠ 1) :
    x ∉ conjK g ∧ conjK g ≤ Subgroup.centralizer {x} ∧
      ∀ y ∈ Subgroup.centralizer {x}, ∃ i : ℕ, ∃ k ∈ conjK g, y = x ^ i * k := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set x11 : Gmat := gw gen11W0 with hx11
  set z : Gmat := x11 ^ j with hz
  have hzmem : z ∈ Subgroup.zpowers x11 := by
    rw [hz, ← zpow_natCast]; exact Subgroup.zpow_mem_zpowers _ _
  have hzo : orderOf z = 11 := by
    have hz11 : z ^ 11 = 1 := by
      rw [hz, ← pow_mul, mul_comm, pow_mul, ← orderOf_x11, pow_orderOf_eq_one, one_pow]
    exact orderOf_eq_prime hz11 hne
  -- `⟨z⟩ = ⟨x11⟩`
  have hzz : Subgroup.zpowers z = Subgroup.zpowers x11 := by
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzmem) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, hzo, orderOf_x11]
  have hx11z : x11 ∈ Subgroup.zpowers z := by rw [hzz]; exact Subgroup.mem_zpowers _
  have hxz : x = g * z * g⁻¹ := hgj
  have hmz : ∀ m ∈ m12K, m * z = z * m := by
    intro m hm
    have hc : x11 * m = m * x11 := Subgroup.mem_centralizer_iff.mp (m12K_le_centralizer hm) x11
      (Set.mem_singleton _)
    have : Commute m x11 := hc.symm
    exact (this.pow_right j).eq
  have hKc : conjK g ≤ Subgroup.centralizer {x} := by
    rintro _ ⟨m, hm, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff.mp hh]
    show x * (g * m * g⁻¹) = (g * m * g⁻¹) * x
    rw [hxz]
    calc g * z * g⁻¹ * (g * m * g⁻¹) = g * (z * m) * g⁻¹ := by group
      _ = g * (m * z) * g⁻¹ := by rw [hmz m hm]
      _ = g * m * g⁻¹ * (g * z * g⁻¹) := by group
  refine ⟨?_, hKc, ?_⟩
  · -- `x ∉ g M12 g⁻¹`
    rintro ⟨m, hm, hmx⟩
    have h1 : g * m * g⁻¹ = g * z * g⁻¹ := by
      have := hmx; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
      rw [this, hgj]
    have hzm : z = m := (mul_left_cancel (mul_right_cancel h1)).symm
    exact hne (eq_one_of_mem_m12K_of_mem_zpowers (hzm ▸ hm) hzmem)
  · intro y hy
    have hyz : (g⁻¹ * y * g) * z = z * (g⁻¹ * y * g) := by
      have hc : x * y = y * x := Subgroup.mem_centralizer_iff.mp hy x (Set.mem_singleton _)
      rw [hxz] at hc
      calc g⁻¹ * y * g * z = g⁻¹ * (y * (g * z * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * z * g⁻¹) * y) * g := by rw [← hc]
        _ = z * (g⁻¹ * y * g) := by group
    have hyx11 : (g⁻¹ * y * g) ∈ Subgroup.centralizer {x11} := by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      have hcz : Commute (g⁻¹ * y * g) z := hyz
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx11z
      rw [← hn]
      exact ((hcz.zpow_right n).eq).symm
    rw [← m12L_eq_centralizer_of_bound centElevenBound_holds] at hyx11
    obtain ⟨⟨k', w⟩, hkw⟩ := hyx11
    rw [m12LHom_apply] at hkw
    have hwz : (w : Gmat) ∈ Subgroup.zpowers z := by rw [hzz]; exact w.2
    classical
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
      ((mem_zpowers_iff_mem_range_orderOf).mp hwz)
    refine ⟨i, g * k' * g⁻¹, ⟨k', k'.2, rfl⟩, ?_⟩
    have hxi : x ^ i = g * w * g⁻¹ := by rw [hxz, conj_pow, hi]
    have hy' : y = (g * k' * g⁻¹) * x ^ i := by
      calc y = g * (g⁻¹ * y * g) * g⁻¹ := by group
        _ = g * ((k' : Gmat) * w) * g⁻¹ := by rw [hkw]
        _ = (g * k' * g⁻¹) * (g * w * g⁻¹) := by group
        _ = (g * k' * g⁻¹) * x ^ i := by rw [hxi]
    have hcx : x * (g * k' * g⁻¹) = (g * k' * g⁻¹) * x :=
      Subgroup.mem_centralizer_iff.mp (hKc ⟨k', k'.2, rfl⟩) x (Set.mem_singleton _)
    have hcom : Commute x (g * k' * g⁻¹) := hcx
    rw [hy']
    exact (hcom.pow_left i).eq.symm

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **P17.** `11 ∣ [C(tbw) : H0] - 1`. -/
theorem h11_of (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (hdat : ∀ (g : Gmat) (j : ℕ), g * gw gen11W0 ^ j * g⁻¹ ∈ H0 → gw gen11W0 ^ j ≠ 1 →
      Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) = 54 ∨
        Nat.card ↥(conjK g ⊓ Subgroup.centralizer {tbw}) = 36)
    (hHx : ∀ x ∈ H0, orderOf x = 11 → Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}) = 11 * 54)
    (hrat : ∀ x ∈ H0, orderOf x = 11 → ∀ k : ℤ, ¬ (11 : ℤ) ∣ k → ∃ h ∈ H0, h * x * h⁻¹ = x ^ k) :
    11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hcardH := card_H0_of hker hcard
  have h11dvd : 11 ∣ Nat.card H0 := by rw [hcardH]; norm_num [suzOrd]
  obtain ⟨x0, hx0⟩ := exists_prime_orderOf_dvd_card' (G := H0) 11 h11dvd
  have hx : orderOf (x0 : Gmat) = 11 := (Subgroup.orderOf_coe x0).trans hx0
  have hxH : (x0 : Gmat) ∈ H0 := x0.2
  obtain ⟨g, j, hgj, hne⟩ := exists_conj_pow_x11 hx
  obtain ⟨hxK, hKc, hdec⟩ := conjK_struct hgj hne
  exact step11 hx H0_le_C hxH hxK hKc hdec (hdat g j (hgj ▸ hxH) hne) (hHx _ hxH hx)
    (hrat _ hxH hx) (by rw [hcardH]; norm_num [suzOrd])

end CFSG.LeanEval.Ore.M3B
