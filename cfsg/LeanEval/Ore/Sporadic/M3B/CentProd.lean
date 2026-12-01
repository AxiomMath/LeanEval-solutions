module

public import LeanEval.Ore.Sporadic.M3B.StepPrime
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- `y` of prime order `p`: if `y ^ d ∈ K` with `p ∤ d` then `y ∈ K`. -/
theorem mem_of_zpow_mem {K : Subgroup G} {y : G} {p : ℕ} (hp : p.Prime) (hy : orderOf y = p)
    {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) (h : y ^ d ∈ K) : y ∈ K := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u, v, huv⟩ := ((Prime.coprime_iff_not_dvd hpz).mpr hd).symm
  have hyp : y ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, ← hy]; exact pow_orderOf_eq_one y
  have : y = (y ^ d) ^ u := by
    calc y = y ^ (u * d + v * p) := by rw [huv, zpow_one]
      _ = (y ^ d) ^ u := by
        rw [zpow_add, mul_comm v (p : ℤ), zpow_mul y (p : ℤ) v, hyp,
          one_zpow, mul_one, mul_comm u d, zpow_mul]
  rw [this]; exact K.zpow_mem h u

/-- Counting in `D ≤ C(y)` with `D = ⟨y⟩ K`. -/
theorem card_eq_mul_of_prod {y : G} {p : ℕ} (hp : p.Prime) (hy : orderOf y = p)
    {K D : Subgroup G} (hyD : y ∈ D) (hyK : y ∉ K) (hKc : K ≤ Subgroup.centralizer {y})
    (hdec : ∀ g ∈ D, ∃ i : ℕ, ∃ k ∈ K ⊓ D, g = y ^ i * k) :
    Nat.card D = p * Nat.card ↥(K ⊓ D) := by
  let f : Fin p × ↥(K ⊓ D) → D := fun x =>
    ⟨y ^ (x.1 : ℕ) * x.2, D.mul_mem (D.pow_mem hyD _) x.2.2.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, k'⟩ h
    have h' : y ^ (i : ℕ) * (k : G) = y ^ (j : ℕ) * (k' : G) := congrArg Subtype.val h
    have hk : (k : G) * (k' : G)⁻¹ = y ^ ((j : ℤ) - i) := by
      rw [zpow_sub, zpow_natCast, zpow_natCast]
      calc (k : G) * (k' : G)⁻¹ = (y ^ (i : ℕ))⁻¹ * (y ^ (i : ℕ) * k) * (k' : G)⁻¹ := by group
        _ = (y ^ (i : ℕ))⁻¹ * (y ^ (j : ℕ) * k') * (k' : G)⁻¹ := by rw [h']
        _ = y ^ (j : ℕ) * (y ^ (i : ℕ))⁻¹ := by
          have hc : Commute (y ^ (j : ℕ)) (y ^ (i : ℕ)) := (Commute.refl y).pow_pow _ _
          have := hc.inv_right.eq
          calc _ = (y ^ (i : ℕ))⁻¹ * y ^ (j : ℕ) := by group
            _ = _ := this.symm
    have hij : (i : ℤ) = j := by
      by_contra hne
      have hKm : y ^ ((j : ℤ) - i) ∈ K := by
        rw [← hk]; exact K.mul_mem k.2.1 (K.inv_mem k'.2.1)
      have hnd : ¬ (p : ℤ) ∣ ((j : ℤ) - i) := by
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by
          have := i.2; have := j.2
          rw [abs_lt]; constructor <;> omega)
        omega
      exact hyK (mem_of_zpow_mem hp hy hnd hKm)
    have hij' : i = j := Fin.ext (by exact_mod_cast hij)
    subst hij'
    have : (k : G) = k' := mul_left_cancel h'
    rw [Subtype.ext this]
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨i, k, hk, rfl⟩ := hdec g hg
    refine ⟨(⟨i % p, Nat.mod_lt _ hp.pos⟩, ⟨k, hk⟩), ?_⟩
    apply Subtype.ext
    show y ^ (i % p) * k = y ^ i * k
    rw [← hy, pow_mod_orderOf]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- If `C(y) = ⟨y⟩ K` with `y ∉ K`, `K ∩ C(t)` has order `m` or `B` (`m ∤ B`), and `C_H(y)` has order
`p * m`, then `C_G(y) ∩ C_G(t)` has no more elements than `C_H(y)`. -/
theorem centralizer_card_le {t y : G} {H K : Subgroup G} {p m B : ℕ} (hp : p.Prime)
    (hy : orderOf y = p) (hH : H ≤ Subgroup.centralizer {t}) (hyH : y ∈ H) (hyK : y ∉ K)
    (hKc : K ≤ Subgroup.centralizer {y})
    (hdec : ∀ g ∈ Subgroup.centralizer {y}, ∃ i : ℕ, ∃ k ∈ K, g = y ^ i * k)
    (hdat : Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = m ∨
      Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = B)
    (hmB : ¬ m ∣ B) (hHy : Nat.card ↥(H ⊓ Subgroup.centralizer {y}) = p * m) :
    Nat.card ↥(Subgroup.centralizer {y} ⊓ Subgroup.centralizer {t}) ≤
      Nat.card ↥(H ⊓ Subgroup.centralizer {y}) := by
  have hyt : y ∈ Subgroup.centralizer {t} := hH hyH
  have hyc : y ∈ Subgroup.centralizer {y} := Subgroup.mem_centralizer_iff.mpr (by simp)
  -- D1 = H ⊓ C(y)
  have h1 := card_eq_mul_of_prod hp hy (D := H ⊓ Subgroup.centralizer {y}) ⟨hyH, hyc⟩ hyK hKc (by
    rintro g ⟨hgH, hgc⟩
    obtain ⟨i, k, hk, rfl⟩ := hdec g hgc
    refine ⟨i, k, ⟨hk, ?_, hKc hk⟩, rfl⟩
    have : k = (y ^ i)⁻¹ * (y ^ i * k) := by group
    rw [this]; exact H.mul_mem (H.inv_mem (H.pow_mem hyH i)) hgH)
  have h2 := card_eq_mul_of_prod hp hy (D := Subgroup.centralizer {y} ⊓ Subgroup.centralizer {t})
    ⟨hyc, hyt⟩ hyK hKc (by
    rintro g ⟨hgc, hgt⟩
    obtain ⟨i, k, hk, rfl⟩ := hdec g hgc
    refine ⟨i, k, ⟨hk, hKc hk, ?_⟩, rfl⟩
    have : k = (y ^ i)⁻¹ * (y ^ i * k) := by group
    rw [this]
    exact (Subgroup.centralizer {t}).mul_mem ((Subgroup.centralizer {t}).inv_mem
      ((Subgroup.centralizer {t}).pow_mem hyt i)) hgt)
  have hm : Nat.card ↥(K ⊓ (H ⊓ Subgroup.centralizer {y})) = m := by
    rw [hHy] at h1
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h1).symm
  have hle : K ⊓ (H ⊓ Subgroup.centralizer {y}) ≤ K ⊓ Subgroup.centralizer {t} :=
    fun g hg => ⟨hg.1, hH hg.2.1⟩
  have hdvd := Subgroup.card_dvd_of_le hle
  rw [hm] at hdvd
  have hKt : Nat.card ↥(K ⊓ Subgroup.centralizer {t}) = m := by
    rcases hdat with h | h
    · exact h
    · rw [h] at hdvd; exact absurd hdvd hmB
  have hKe : K ⊓ (Subgroup.centralizer {y} ⊓ Subgroup.centralizer {t}) =
      K ⊓ Subgroup.centralizer {t} := by
    ext g; constructor
    · exact fun hg => ⟨hg.1, hg.2.2⟩
    · exact fun hg => ⟨hg.1, hKc hg.1, hg.2⟩
  rw [hKe, hKt] at h2
  rw [h2, hHy]

end CFSG.LeanEval.Ore.M3B
