module

public import LeanEval.Ore.Sporadic.Local.CoverPrio

/-!
# L0″: even-order elements through one involution centraliser, odd-order by the largest prime

* Every `g` of even order has an involution power `u ∈ ⟨g⟩`; if all involutions are conjugate to `z`, then `g` is
  conjugate to an element of `C(z)` whose cyclic group contains `z`.
* Every `g` of odd order `≠ 1` lies in `C(t)`, `t` of prime order `p`, `t ∈ ⟨g⟩`, `p` the LARGEST prime dividing `ord g`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem commutatorSet_eq_univ_of_even_first [Finite G] (z : G) (hz : orderOf z = 2)
    (hone : ∀ u : G, orderOf u = 2 → IsConj z u)
    (heven : ∀ g ∈ Subgroup.centralizer ({z} : Set G), z ∈ Subgroup.zpowers g →
      g ∈ commutatorSet G)
    (T : ℕ → Set G)
    (hT : ∀ p, p.Prime → p ≠ 2 → ∀ s : G, orderOf s = p → ∃ t ∈ T p, IsConj t s)
    (hodd : ∀ p, p.Prime → p ≠ 2 → ∀ t ∈ T p, orderOf t = p →
      ∀ g ∈ Subgroup.centralizer {t}, t ∈ Subgroup.zpowers g → Odd (orderOf g) →
        (∀ q, q.Prime → p < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet G) :
    commutatorSet G = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun g => ?_
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  by_cases hev : 2 ∣ orderOf g
  · -- even order
    set u := g ^ (orderOf g / 2) with hu
    have huo : orderOf u = 2 := orderOf_pow_div_prime Nat.prime_two hev hfin
    obtain ⟨c, hc⟩ := isConj_iff.1 (hone u huo)
    -- hc : c * z * c⁻¹ = u
    set g' := c⁻¹ * g * c with hg'
    have htpow : g' ^ (orderOf g / 2) = z := by
      have h := map_pow (MulAut.conj c⁻¹) g (orderOf g / 2)
      simp only [MulAut.conj_apply, inv_inv] at h
      have e : g' ^ (orderOf g / 2) = c⁻¹ * u * c := by rw [hg', hu, ← h]
      rw [e, ← hc]; group
    have hmem : z ∈ Subgroup.zpowers g' :=
      Subgroup.mem_zpowers_iff.2 ⟨((orderOf g / 2 : ℕ) : ℤ), by rw [zpow_natCast]; exact htpow⟩
    have hcent : g' ∈ Subgroup.centralizer ({z} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.1 hy, ← htpow]
      exact ((Commute.refl g').pow_left _).eq
    have := heven g' hcent hmem
    have e : c * g' * c⁻¹ = g := by rw [hg']; group
    exact e ▸ commutatorSet_conj_mem this c
  · by_cases h1 : orderOf g = 1
    · rw [orderOf_eq_one_iff.1 h1]; exact one_mem_commutatorSet
    -- odd order ≠ 1: largest prime
    have hgt : 1 < orderOf g := lt_of_le_of_ne hfin.orderOf_pos (Ne.symm h1)
    have hne : (orderOf g).primeFactors.Nonempty := Nat.nonempty_primeFactors.2 hgt
    set p := (orderOf g).primeFactors.max' hne with hpdef
    have hpm : p ∈ (orderOf g).primeFactors := Finset.max'_mem _ hne
    obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hpm
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpd
      exact hev hpd
    have hmax : ∀ q, q.Prime → p < q → ¬ q ∣ orderOf g := fun q hq hlt hqd =>
      absurd (Finset.le_max' _ q (Nat.mem_primeFactors.2 ⟨hq, hqd, hfin.orderOf_pos.ne'⟩)) (by omega)
    set s := g ^ (orderOf g / p) with hs
    have hso : orderOf s = p := orderOf_pow_div_prime hp hpd hfin
    obtain ⟨t, htT, hts⟩ := hT p hp hp2 s hso
    obtain ⟨c, hc⟩ := isConj_iff.1 hts
    set g' := c⁻¹ * g * c with hg'
    have hto : orderOf t = p := by
      have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective t
      rw [← hso, ← hc]; simpa [MulAut.conj_apply] using this.symm
    have hog' : orderOf g' = orderOf g := by
      have := orderOf_injective (MulAut.conj c⁻¹).toMonoidHom (MulAut.conj c⁻¹).injective g
      simpa [MulAut.conj_apply, hg'] using this
    have htpow : g' ^ (orderOf g / p) = t := by
      have h := map_pow (MulAut.conj c⁻¹) g (orderOf g / p)
      simp only [MulAut.conj_apply, inv_inv] at h
      have e : g' ^ (orderOf g / p) = c⁻¹ * s * c := by rw [hg', hs, ← h]
      rw [e, ← hc]; group
    have hmem : t ∈ Subgroup.zpowers g' :=
      Subgroup.mem_zpowers_iff.2 ⟨((orderOf g / p : ℕ) : ℤ), by rw [zpow_natCast]; exact htpow⟩
    have hcent : g' ∈ Subgroup.centralizer {t} := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.1 hy, ← htpow]
      exact ((Commute.refl g').pow_left _).eq
    have hodd' : Odd (orderOf g') := by
      rw [hog']; exact Nat.odd_iff.2 (by omega)
    have := hodd p hp hp2 t htT hto g' hcent hmem hodd' (by rw [hog']; exact hmax)
    have e : c * g' * c⁻¹ = g := by rw [hg']; group
    exact e ▸ commutatorSet_conj_mem this c

end CFSG.LeanEval.Ore
