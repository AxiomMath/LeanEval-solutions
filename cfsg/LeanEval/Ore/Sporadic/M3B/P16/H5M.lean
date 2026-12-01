module

public import LeanEval.Ore.Sporadic.M3B.P16.Rat
public import LeanEval.Ore.Sporadic.M3B.P16.H5
public import CFSG.CGT.A8S.TopPerm

/-!
# P16 (5): `hH5` for `H0` from the `R`-level class data `hcls5`

`H1` (named hypothesis, 1ecb2b24): every order-5 `z ∈ ρ(H0)` is `ρ(H0)`-conjugate to a power of
`aR` or has `16 ∣ |C_R(z)|`.  Lifted through `ker ρ` (a `5'`-group).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

theorem orderOf_rho (hN : ¬ 5 ∣ Nat.card rhoH0.ker) {Z : H0} (hZ : orderOf Z = 5) :
    orderOf (rhoH0 Z) = 5 := by
  have hy1 : rhoH0 Z ≠ 1 := by
    intro h0
    apply hN
    have : Z ∈ rhoH0.ker := h0
    rw [← hZ]
    exact Subgroup.orderOf_dvd_natCard _ this
  have hd : orderOf (rhoH0 Z) ∣ 5 := hZ ▸ orderOf_map_dvd rhoH0 Z
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hd with h | h
  · exact absurd (orderOf_eq_one_iff.mp h) hy1
  · exact h

theorem hH5_H0 (hB : Bridge) (hN : ¬ 5 ∣ Nat.card rhoH0.ker)
    (H1 : ∀ z ∈ rhoH0.range, orderOf z = 5 →
      (∃ h ∈ rhoH0.range, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = aR hB ^ k) ∨
        16 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({z} : Set (GL (Fin 12) (ZMod 3)))))
    (z : Gmat) (hzH : z ∈ H0) (hz : orderOf z = 5) :
    (∃ h ∈ H0, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = aH0 ^ k) ∨
      2 ^ 4 ∣ Nat.card ↥(H0 ⊓ Subgroup.centralizer ({z} : Set Gmat)) := by
  haveI : Finite H0 := inferInstance
  set Z : H0 := ⟨z, hzH⟩ with hZdef
  have hZ : orderOf Z = 5 := by rw [← hz]; exact Subgroup.orderOf_mk _ _
  have hρZ := orderOf_rho hN hZ
  rcases H1 (rhoH0 Z) ⟨Z, rfl⟩ hρZ with ⟨r, hr, k, hk, he⟩ | h16
  · left
    obtain ⟨g0, hg0⟩ := hr
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hAo : orderOf (AH0 hB) = 5 := orderOf_AH0 hB
    have hRo : orderOf (aR hB) = 5 := orderOf_rho hN hAo
    set m : ℕ := (k % 5).toNat with hm
    have hk5 : (k % 5 : ℤ) = m := by rw [hm]; omega
    have hm0 : ¬ 5 ∣ m := by
      intro h; apply hk; omega
    have hpowR : aR hB ^ k = aR hB ^ m := by
      rw [← zpow_mod_orderOf, hRo]; rw [show ((5 : ℕ) : ℤ) = 5 from rfl, hk5]; norm_cast
    have hpowA : aH0 ^ k = aH0 ^ m := by
      rw [← zpow_mod_orderOf, orderOf_aH0 hB]; rw [show ((5 : ℕ) : ℤ) = 5 from rfl, hk5]; norm_cast
    have hm00 : m ≠ 0 := by rintro h; exact hm0 (h ▸ dvd_zero 5)
    have hy : orderOf (AH0 hB ^ m) = 5 := by
      rw [orderOf_pow' _ hm00, hAo,
        (Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm0))]
    have hz' : orderOf (g0 * Z * g0⁻¹) = 5 := by
      have := MulEquiv.orderOf_eq (MulAut.conj g0) Z
      rw [MulAut.conj_apply] at this
      rw [this, hZ]
    obtain ⟨h, hh⟩ := lift_conj_exact rhoH0 (p := 5) (by norm_num) hN hy hz' (by
      rw [map_mul, map_mul, map_inv, map_pow, hg0, he, hpowR]
      rfl)
    refine ⟨((h * g0 : H0) : Gmat), (h * g0).2, k, hk, ?_⟩
    have := congrArg Subtype.val hh
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at this
    have e : ((h * g0 : H0) : Gmat) * z * ((h * g0 : H0) : Gmat)⁻¹ =
        (h : Gmat) * ((g0 : Gmat) * z * (g0 : Gmat)⁻¹) * (h : Gmat)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]; group
    rw [e, this, hpowA]
    rfl
  · right
    have h1 := card_dvd_cent rhoH0 hN hZ
    have h2 := CFSG.CGT.A8S.Perm8.card_centralizer_subtype H0 Z
    rw [h2] at h1
    exact (by norm_num : (2 : ℕ) ^ 4 = 16) ▸ h16.trans h1

end CFSG.LeanEval.Ore.M3B
