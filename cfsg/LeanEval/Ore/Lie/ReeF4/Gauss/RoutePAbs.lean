module

public import LeanEval.Ore.Lie.ReeF4.Gauss.ParabolicEG
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Route P, abstract assembly for a Levi `Z · SL₂`-type with an inverting element

Pure group theory.  `Q`, `Qm` the radical and its opposite, `Lp` the derived Levi (`SL₂(8)`), `z`
an odd-order element commuting with `Lp`, every nontrivial power of which is fixed-point-free on
`Q`, `Qm`, inverted by `w0`.  Every `x * z^a * (i₁ i₂) * y` (`x ∈ Qm`, `y ∈ Q`, `i₁, i₂ ∈ Lp`
involutions conjugate in `Lp`, resp. via `w0 ·`) is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.Ree4P

variable {G : Type*} [Group G]

theorem fpf_mul_inv (z e i y : G) (S : Subgroup G) (hodd : Odd (orderOf z))
    (he : e ∈ Subgroup.zpowers z) (he1 : e ≠ 1) (hi : i * i = 1) (hic : e * i = i * e)
    (hzf : ∀ e ∈ Subgroup.zpowers z, e ≠ 1 → ∀ y ∈ S, e * y = y * e → y = 1)
    (hy : y ∈ S) (h : (e * i) * y = y * (e * i)) : y = 1 := by
  have hee : e * e ≠ 1 := by
    intro h1
    have h2 : orderOf e ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h1)
    have h3 : orderOf e ∣ orderOf z := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
      exact orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
    have h4 : orderOf e ∣ Nat.gcd 2 (orderOf z) := Nat.dvd_gcd h2 h3
    have h5 : Nat.gcd 2 (orderOf z) = 1 := by
      exact Nat.coprime_two_left.2 hodd
    rw [h5] at h4
    exact he1 (orderOf_eq_one_iff.1 (Nat.dvd_one.1 h4))
  have hsq : (e * i) * (e * i) = e * e := by
    calc (e * i) * (e * i) = e * (i * e) * i := by group
      _ = e * (e * i) * i := by rw [hic]
      _ = e * e * (i * i) := by group
      _ = e * e := by rw [hi, mul_one]
  have : (e * e) * y = y * (e * e) := by
    rw [← hsq]
    calc (e * i) * (e * i) * y = (e * i) * ((e * i) * y) := by group
      _ = (e * i) * (y * (e * i)) := by rw [h]
      _ = ((e * i) * y) * (e * i) := by group
      _ = (y * (e * i)) * (e * i) := by rw [h]
      _ = y * ((e * i) * (e * i)) := by group
  exact hzf (e * e) (Subgroup.mul_mem _ he he) hee y hy this


/-- Route P, abstract assembly (two cases for the central torus component). -/
theorem routeP_abstract (Q Qm Lp : Subgroup G) [Finite Q] [Finite Qm] (w0 z : G)
    (hQn : ∀ l ∈ Lp, l ∈ Subgroup.normalizer (Q : Set G))
    (hQmn : ∀ l ∈ Lp, l ∈ Subgroup.normalizer (Qm : Set G))
    (hzQ : ∀ e ∈ Subgroup.zpowers z, e ∈ Subgroup.normalizer (Q : Set G))
    (hzQm : ∀ e ∈ Subgroup.zpowers z, e ∈ Subgroup.normalizer (Qm : Set G))
    (hzc : ∀ l ∈ Lp, z * l = l * z) (hodd : Odd (orderOf z)) (hz1 : z ≠ 1)
    (hzfQ : ∀ e ∈ Subgroup.zpowers z, e ≠ 1 → ∀ y ∈ Q, e * y = y * e → y = 1)
    (hzfQm : ∀ e ∈ Subgroup.zpowers z, e ≠ 1 → ∀ y ∈ Qm, e * y = y * e → y = 1)
    (hw0 : w0 * z * w0⁻¹ = z⁻¹)
    (x y : G) (hx : x ∈ Qm) (hy : y ∈ Q) (a : ℕ) (i₁ i₂ : G) (hi₁ : i₁ ∈ Lp) (hi₂ : i₂ ∈ Lp)
    (h1 : i₁ * i₁ = 1) (h2 : i₂ * i₂ = 1)
    (hA : ∃ n ∈ Lp, n * i₁ * n⁻¹ = i₂) (hB : ∃ n ∈ Lp, w0 * n * i₁ * n⁻¹ * w0⁻¹ = i₂) :
    x * (z ^ a * (i₁ * i₂)) * y ∈ commutatorSet G := by
  have hzcp : ∀ (e : G), e ∈ Subgroup.zpowers z → ∀ l ∈ Lp, e * l = l * e := by
    intro e he l hl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
    exact (((show Commute z l from hzc l hl).zpow_left k)).eq
  have hi1inv : i₁⁻¹ = i₁ := inv_eq_of_mul_eq_one_right h1
  have hi2inv : i₂⁻¹ = i₂ := inv_eq_of_mul_eq_one_right h2
  have hzinv : ∀ l ∈ Lp, z⁻¹ * l = l * z⁻¹ := fun l hl =>
    ((show Commute z l from hzc l hl).inv_left).eq
  by_cases hza : z ^ a = 1
  · obtain ⟨n, hn, hni⟩ := hA
    have hzmem : z ∈ Subgroup.zpowers z := Subgroup.mem_zpowers z
    have hzi1 := hzcp z hzmem i₁ hi₁
    have hzi2 := hzcp z hzmem i₂ hi₂
    have hzin1 := hzinv i₁ hi₁
    have hzin2 := hzinv i₂ hi₂
    have hznn : z⁻¹ * n⁻¹ = n⁻¹ * z⁻¹ := ((show Commute z n from hzc n hn).inv_left.inv_right).eq
    have hzimem : z⁻¹ ∈ Subgroup.zpowers z := Subgroup.inv_mem _ hzmem
    have hz1' : z⁻¹ ≠ 1 := inv_ne_one.2 hz1
    have hN : ∀ (H : Subgroup G), (∀ l ∈ Lp, l ∈ Subgroup.normalizer (H : Set G)) →
        (∀ e ∈ Subgroup.zpowers z, e ∈ Subgroup.normalizer (H : Set G)) →
        ∀ e ∈ Subgroup.zpowers z, ∀ l ∈ Lp, e * l ∈ Subgroup.normalizer (H : Set G) :=
      fun H hL hZ e he l hl => Subgroup.mul_mem _ (hZ e he) (hL l hl)
    refine mem_commutatorSet_of_parabolic Q Qm _ ⟨1, x, z * i₁, z⁻¹ * i₂, n, y, hx, hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hza]
      have : z * i₁ * (z⁻¹ * i₂) = i₁ * i₂ := by
        calc z * i₁ * (z⁻¹ * i₂) = (z * i₁) * z⁻¹ * i₂ := by group
          _ = i₁ * i₂ := by rw [hzi1]; group
      rw [this]; group
    · have : n * (z * i₁)⁻¹ * n⁻¹ = z⁻¹ * (n * i₁ * n⁻¹) := by
        calc n * (z * i₁)⁻¹ * n⁻¹ = n * i₁⁻¹ * (z⁻¹ * n⁻¹) := by group
          _ = n * i₁ * (n⁻¹ * z⁻¹) := by rw [hznn, hi1inv]
          _ = (n * i₁ * n⁻¹) * z⁻¹ := by group
          _ = z⁻¹ * (n * i₁ * n⁻¹) := by rw [hni, ← hzin2]
      rw [this, hni]
    · exact hN Qm hQmn hzQm z hzmem i₁ hi₁
    · exact hN Q hQn hzQ z⁻¹ hzimem i₂ hi₂
    · intro y' hy' h
      exact fpf_mul_inv z z i₁ y' Qm hodd hzmem hz1 h1 hzi1 hzfQm hy' h
    · intro y' hy' h
      exact fpf_mul_inv z z⁻¹ i₂ y' Q hodd hzimem hz1' h2 hzin2 hzfQ hy' h
  · obtain ⟨n, hn, hni⟩ := hB
    obtain ⟨r, hr⟩ := hodd
    have hz2 : z ^ (2 * r + 1) = 1 := by rw [← hr]; exact pow_orderOf_eq_one z
    set e : G := z ^ (a * (r + 1)) with he
    have hemem : e ∈ Subgroup.zpowers z := by
      rw [he, ← zpow_natCast]; exact Subgroup.zpow_mem_zpowers _ _
    have hee : e * e = z ^ a := by
      rw [he, ← pow_add]
      have : a * (r + 1) + a * (r + 1) = a + a * (2 * r + 1) := by ring
      rw [this, pow_add, pow_mul', hz2, one_pow, mul_one]
    have he1 : e ≠ 1 := by
      intro h; apply hza; rw [← hee, h, mul_one]
    have hodd' : Odd (orderOf z) := ⟨r, hr⟩
    have hei1 := hzcp e hemem i₁ hi₁
    have hei2 := hzcp e hemem i₂ hi₂
    have hen := hzcp e hemem n hn
    have hw0e : w0 * e * w0⁻¹ = e⁻¹ := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hemem
      rw [← hk, ← conj_zpow, hw0, inv_zpow]
    have hw0ei : w0 * e⁻¹ * w0⁻¹ = e := by
      have := congrArg (fun t => t⁻¹) hw0e
      simpa [mul_assoc] using this
    have heinv : e⁻¹ ∈ Subgroup.zpowers z := Subgroup.inv_mem _ hemem
    have hene : e⁻¹ * n⁻¹ = n⁻¹ * e⁻¹ := ((show Commute e n from hen).inv_left.inv_right).eq
    refine mem_commutatorSet_of_parabolic Q Qm _ ⟨1, x, e * i₁, e * i₂, w0 * n, y, hx, hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : e * i₁ * (e * i₂) = z ^ a * (i₁ * i₂) := by
        calc e * i₁ * (e * i₂) = e * (i₁ * e) * i₂ := by group
          _ = e * (e * i₁) * i₂ := by rw [hei1]
          _ = (e * e) * (i₁ * i₂) := by group
          _ = _ := by rw [hee]
      rw [this]; group
    · have : (w0 * n) * (e * i₁)⁻¹ * (w0 * n)⁻¹ = i₂ * e := by
        calc (w0 * n) * (e * i₁)⁻¹ * (w0 * n)⁻¹
            = w0 * n * i₁⁻¹ * (e⁻¹ * n⁻¹) * w0⁻¹ := by group
          _ = w0 * n * i₁ * (n⁻¹ * e⁻¹) * w0⁻¹ := by rw [hene, hi1inv]
          _ = (w0 * n * i₁ * n⁻¹ * w0⁻¹) * (w0 * e⁻¹ * w0⁻¹) := by group
          _ = i₂ * e := by rw [hni, hw0ei]
      rw [this, hei2]
    · exact Subgroup.mul_mem _ (hzQm e hemem) (hQmn i₁ hi₁)
    · exact Subgroup.mul_mem _ (hzQ e hemem) (hQn i₂ hi₂)
    · intro y' hy' h
      exact fpf_mul_inv z e i₁ y' Qm hodd' hemem he1 h1 hei1 hzfQm hy' h
    · intro y' hy' h
      exact fpf_mul_inv z e i₂ y' Q hodd' hemem he1 h2 hei2 hzfQ hy' h

end CFSG.LeanEval.Ore.Ree4P
