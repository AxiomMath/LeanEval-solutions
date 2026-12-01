module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Asm1
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Cover2p
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Orbit
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Lift
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Cover104
public import LeanEval.Ore.Sporadic.Local.Cover

/-!
# Assembly for the classes `2p` (62ab, 94ab): data → Ore
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri

theorem orderOf_eq_two_mul_of_data {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {g0 : G} (hg0p : g0 ^ (2 * p) = 1) (hg02 : g0 ^ 2 ≠ 1) (hgp : g0 ^ p ≠ 1) :
    orderOf g0 = 2 * p := by
  have hd : orderOf g0 ∣ 2 * p := orderOf_dvd_of_pow_eq_one hg0p
  obtain ⟨y, z, hy, hz, h⟩ := Nat.dvd_mul.1 hd
  rcases (Nat.dvd_prime Nat.prime_two).1 hy with rfl | rfl <;>
    rcases (Nat.dvd_prime hp).1 hz with rfl | rfl
  · exfalso; apply hg02
    have : g0 ^ orderOf g0 = 1 := pow_orderOf_eq_one g0
    rw [← h] at this
    have h1 : g0 ^ 1 = 1 := by simpa using this
    simp at h1; simp [h1]
  · exfalso; apply hgp
    have : g0 ^ orderOf g0 = 1 := pow_orderOf_eq_one g0
    rw [← h] at this; simpa using this
  · exfalso; apply hg02
    have : g0 ^ orderOf g0 = 1 := pow_orderOf_eq_one g0
    rw [← h] at this; simpa using this
  · rw [← h]

theorem mem_of_data_2p {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpM : ¬ p ^ 2 ∣ Nat.card Gmat)
    (S Y N Cs g0 Cg : Gmat)
    (hCs : Cs * S * Cs⁻¹ = tGmat) (hSY : S * Y = Y * S) (hY : Y ^ p = 1) (hY1 : Y ≠ 1)
    (hSN : S * N = N * S) (hNY : N * Y * N⁻¹ = Y ^ r)
    (hgen : ∀ u, 0 < u → u < p → ∃ j, j < p ∧ (u ≡ r ^ j [MOD p] ∨ u + r ^ j ≡ 0 [MOD p]))
    (hg0 : g0 ∈ commutatorSet Gmat) (hg0p : g0 ^ (2 * p) = 1)
    (hCg : Cg * g0 ^ p * Cg⁻¹ = tGmat) (hg02 : g0 ^ 2 ≠ 1) :
    ∀ g : Gmat, orderOf g = 2 * p → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → g ∈ commutatorSet Gmat := by
  haveI : Finite Gmat := (generated_rational_group_finite_simple).2.2
  haveI : Fact p.Prime := ⟨hp⟩
  have hSt : S = Cs⁻¹ * tGmat * Cs := by rw [← hCs]; group
  have hS2 : orderOf S = 2 := by
    have := orderOf_conj_eq Cs⁻¹ tGmat
    rw [hSt]; simpa [orderOf_tGmat] using this
  have hYo : orderOf Y = p := orderOf_eq_prime hY hY1
  have hco2 : Nat.Coprime (orderOf S) (orderOf Y) := by
    rw [hS2, hYo]; exact (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have hSYc : Commute S Y := hSY
  have hwo : orderOf (S * Y) = 2 * p := by
    rw [hSYc.orderOf_mul_eq_mul_orderOf_of_coprime hco2, hS2, hYo]
  -- the witness g0 gives a commutator in the family
  have htne : tGmat ≠ 1 := by
    intro h; have := orderOf_tGmat; rw [h, orderOf_one] at this; omega
  have hgp : g0 ^ p ≠ 1 := by
    intro h
    rw [h] at hCg; apply htne; rw [← hCg]; group
  have hg0o : orderOf g0 = 2 * p := orderOf_eq_two_mul_of_data hp hp2 hg0p hg02 hgp
  set a := Cs⁻¹ * Cg with ha
  set h0 := a * g0 * a⁻¹ with hh0
  have hh0p : h0 ^ p = S := by
    rw [hh0, conj_pow, ha, hSt, ← hCg]; group
  have hh0o : orderOf h0 = 2 * p := by rw [hh0, orderOf_conj_eq]; exact hg0o
  obtain ⟨k0, hk0c, hk0⟩ := cover_two_p hp hp2 hpM hS2 hYo hSY hh0o hh0p
  have hh0cs : h0 ∈ commutatorSet Gmat := by
    rw [hh0]; exact commutatorSet_conj_mem hg0 a
  have hwk0 : (S * Y) ^ k0 ∈ commutatorSet Gmat := by
    obtain ⟨c, hc⟩ := isConj_iff.1 hk0
    apply mem_commutatorSet_of_conj c
    rw [hc]; exact hh0cs
  -- orbit lemma
  obtain ⟨r', hr'odd, hr'⟩ : ∃ r' : ℕ, r' % 2 = 1 ∧ r' ≡ r [MOD p] := by
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · refine ⟨r + p, ?_, ?_⟩
      · have := (Nat.odd_iff.1 (hp.eq_two_or_odd'.resolve_left hp2))
        omega
      · simp [Nat.ModEq]
    · exact ⟨r, h, rfl⟩
  have hSodd : ∀ n : ℕ, n % 2 = 1 → S ^ n = S := by
    intro n hn
    have : n = 2 * (n / 2) + 1 := by omega
    have hS2sq : S ^ 2 = 1 := hS2 ▸ pow_orderOf_eq_one S
    rw [this, pow_succ, pow_mul, hS2sq, one_pow, one_mul]
  have hR : ∀ x ∈ [r'], ∃ c : Gmat, c * (S * Y) * c⁻¹ = (S * Y) ^ x := by
    intro x hx
    have hx' : x = r' := List.mem_singleton.1 hx
    rw [hx']
    refine ⟨N, ?_⟩
    have hNS : N * S * N⁻¹ = S := mul_inv_eq_iff_eq_mul.2 hSN.symm
    have hYr : Y ^ r' = Y ^ r := by
      exact pow_eq_pow_iff_modEq.2 (by rw [hYo]; exact hr')
    have e : N * (S * Y) * N⁻¹ = (N * S * N⁻¹) * (N * Y * N⁻¹) := by group
    rw [hSYc.mul_pow, hSodd r' hr'odd, hYr, e, hNS, hNY]
  have horb := mem_of_orbit hwo [r'] hR (lift_gen hp hp2 hgen hr'odd hr') hk0c hwk0
  intro g hg hH
  obtain ⟨c, hc⟩ := exists_conj_pow_eq_tGmat hp.pos hg hH
  set g1 := c * g * c⁻¹ with hg1
  have hg1o : orderOf g1 = 2 * p := by rw [hg1, orderOf_conj_eq]; exact hg
  set g2 := Cs⁻¹ * g1 * Cs⁻¹⁻¹ with hg2
  have hg2p : g2 ^ p = S := by
    rw [hg2, conj_pow, hc, hSt]; group
  have hg2o : orderOf g2 = 2 * p := by rw [hg2, orderOf_conj_eq]; exact hg1o
  obtain ⟨k, hkc, hkconj⟩ := cover_two_p hp hp2 hpM hS2 hYo hSY hg2o hg2p
  have hmem : (S * Y) ^ k ∈ commutatorSet Gmat := horb k (by rw [← hwo] at *; simpa using hkc)
  obtain ⟨c2, hc2⟩ := isConj_iff.1 hkconj
  have hg2cs : g2 ∈ commutatorSet Gmat := by rw [← hc2]; exact commutatorSet_conj_mem hmem c2
  have hg1cs : g1 ∈ commutatorSet Gmat := by
    have := commutatorSet_conj_mem hg2cs Cs
    have e : Cs * g2 * Cs⁻¹ = g1 := by rw [hg2]; group
    rwa [e] at this
  exact mem_commutatorSet_of_conj c hg1cs

end CFSG.LeanEval.Ore.M.NonReal
