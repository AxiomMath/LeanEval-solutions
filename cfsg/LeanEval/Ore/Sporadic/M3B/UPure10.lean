module

public import LeanEval.Ore.Sporadic.M3B.UPure9

/-!
# u-pure 2-groups, part 10: exponent divides 8

`UData.pow_eight`: every element of `D` satisfies `g⁸ = 1` (no element of order 16 in `Sp₄(3)`,
applied on `V₋(g⁸)`).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

namespace UData

variable {DD : Subgroup (Module.End K V)ˣ} (ud : UData B DD)
include ud

theorem nondeg_negS {s : (Module.End K V)ˣ} (hs : s ∈ DD) (hs2 : orderOf s = 2) :
    NondegOn B (negS (s : V →ₗ[K] V)) := by
  have := nondeg_inf_negS ud.hA (ud.pres s hs) ud.hN (fun _ _ => Submodule.mem_top)
    (inv_on (val_mul_self hs2) ⊤)
  rwa [top_inf_eq] at this

/-- No element of order 16. -/
theorem not_order16 {h : (Module.End K V)ˣ} (hh : h ∈ DD) (h16 : orderOf h = 16) : False := by
  set s := h ^ 8 with hs
  have hs2 : orderOf s = 2 := by
    rw [hs, orderOf_pow' h (by norm_num), h16]; rfl
  have hsD : s ∈ DD := DD.pow_mem hh 8
  have hc : Commute (s : V →ₗ[K] V) (h : V →ₗ[K] V) :=
    val_commute (Commute.pow_left (Commute.refl h) 8)
  apply four_dim_no_ord16 ud.hA (ud.finrank_negS hsD hs2) (ud.nondeg_negS hsD hs2)
    (ud.pres h hh) (z := (h : V →ₗ[K] V)) (fun v hv => negS_stable hc.eq hv)
  intro v hv
  have : ((h : V →ₗ[K] V) ^ 8) v = (s : V →ₗ[K] V) v := by
    rw [hs, Units.val_pow_eq_pow_val]
  rw [this, mem_negS.mp hv]

/-- **Exponent divides 8.** -/
theorem pow_eight {g : (Module.End K V)ˣ} (hg : g ∈ DD) : g ^ 8 = 1 := by
  obtain ⟨k, hk⟩ := ud.two g hg
  obtain ⟨j, hj, hjo⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  by_cases hj3 : j ≤ 3
  · rw [← orderOf_dvd_iff_pow_eq_one, hjo]
    exact (Nat.pow_dvd_pow 2 hj3).trans (by norm_num)
  · exfalso
    apply ud.not_order16 (DD.pow_mem hg (2 ^ (j - 4)))
    rw [orderOf_pow' g (pow_ne_zero _ two_ne_zero), hjo]
    have e : 2 ^ j = 2 ^ (j - 4) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    rw [e, Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos two_pos _)]

end UData

end CFSG.LeanEval.Ore.M3B.UPure
