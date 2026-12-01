module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Elementary number theory for input P (node `pw-num`)

* `coprime_geom_sum`: if every prime factor of `q` is `< k`, `k` prime, then
  `1 + r + ⋯ + r^{k-1}` is prime to `q` (if `ℓ ∣ q` divides it then `ord_ℓ r ∣ k`,
  `ord_ℓ r < ℓ < k`, so
  `r ≡ 1 (ℓ)` and the sum is `≡ k ≢ 0 (ℓ)`).
* `exists_coprime_dvd_large`: the part of `p^f - 1` prime to `q` tends to infinity with `p^f`,
  uniformly in the primes `p ∣ q` (lifting the exponent: for `ℓ ∣ q`, `ℓ ≠ p`,
  `v_ℓ(p^f - 1) ≤ v_ℓ(p^{f(ℓ-1)} - 1) = v_ℓ(p^{ℓ-1} - 1) + v_ℓ(f)` for odd `ℓ`, and
  `v_2(p^f-1) ≤ v_2(p^2-1) + v_2(f)`; so the `q`-part of `p^f - 1` is at most `C(q)·f^{ω(q)}`).
-/

public section

namespace NikolovSegal.PowerWidth

theorem coprime_geom_sum {q k : ℕ} (hk : k.Prime) (hqk : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → ℓ < k)
    (r : ℕ) : Nat.Coprime (∑ i ∈ Finset.range k, r ^ i) q := by
  refine Nat.coprime_of_dvd fun ℓ hl hS hq => ?_
  have hlk := hqk ℓ hl hq
  haveI := Fact.mk hl
  have hS' : (∑ i ∈ Finset.range k, (r : ZMod ℓ) ^ i) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hS
    simpa using this
  set x : ZMod ℓ := (r : ZMod ℓ)
  by_cases hx0 : x = 0
  · rw [hx0] at hS'
    have : (∑ i ∈ Finset.range k, (0 : ZMod ℓ) ^ i) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
      simp [Finset.sum_range_succ']
    rw [this] at hS'
    exact one_ne_zero hS'
  have hx1 : x = 1 := by
    by_contra hx1
    have h1 : x ^ k = 1 := by
      have h2 : (∑ i ∈ Finset.range k, x ^ i) * (x - 1) = x ^ k - 1 := geom_sum_mul x k
      rw [hS', zero_mul] at h2
      exact (sub_eq_zero.1 h2.symm)
    have h2 : x ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
    have hcop : Nat.Coprime k (ℓ - 1) := by
      refine (Nat.Prime.coprime_iff_not_dvd hk).2 fun hd => ?_
      have := Nat.le_of_dvd (by have := hl.two_le; omega) hd
      have := hl.two_le
      omega
    have := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rw [hcop] at this
    exact hx1 (by simpa using this)
  rw [hx1] at hS'
  simp at hS'
  have := (ZMod.natCast_eq_zero_iff _ _).1 hS'
  have := (Nat.prime_dvd_prime_iff_eq hl hk).1 this
  omega

theorem pow_padicVal_le {ℓ P f : ℕ} (hl : ℓ.Prime) (hP : 2 ≤ P) (hnd : ¬ ℓ ∣ P) (hf : 0 < f) :
    ℓ ^ padicValNat ℓ (P ^ f - 1) ≤ P ^ (ℓ + 1) * f := by
  haveI := Fact.mk hl
  have hPf : 1 ≤ P ^ f := Nat.one_le_pow _ _ (by omega)
  have hvf : ℓ ^ padicValNat ℓ f ≤ f := Nat.le_of_dvd hf pow_padicValNat_dvd
  rcases hl.eq_two_or_odd' with rfl | hodd
  · have hPodd : Odd P := by
      rcases Nat.even_or_odd P with he | ho
      · exact absurd (even_iff_two_dvd.1 he) hnd
      · exact ho
    have hdvd : P ^ f - 1 ∣ P ^ (2 * f) - 1 := by
      have := Nat.sub_dvd_pow_sub_pow (P ^ f) 1 2
      simpa [← pow_mul, mul_comm] using this
    have hne : P ^ (2 * f) - 1 ≠ 0 := by
      have : 1 < P ^ (2 * f) := Nat.one_lt_pow (by omega) (by omega)
      omega
    have hle : padicValNat 2 (P ^ f - 1) ≤ padicValNat 2 (P ^ (2 * f) - 1) :=
      padicValNat_dvd_iff_le hne |>.1 (dvd_trans pow_padicValNat_dvd hdvd)
    have hxy : 2 ∣ P - 1 := by
      obtain ⟨m, hm⟩ := hPodd
      exact ⟨m, by omega⟩
    have key := padicValNat.pow_two_sub_pow (x := P) (y := 1) (n := 2 * f)
      (by omega) hxy hnd (by omega) (even_two_mul f)
    simp only [one_pow] at key
    have h2f : padicValNat 2 (2 * f) = 1 + padicValNat 2 f := by
      rw [padicValNat.mul (by norm_num) (by omega)]; simp
    have hv : padicValNat 2 (P ^ (2 * f) - 1) =
        padicValNat 2 (P + 1) + padicValNat 2 (P - 1) + padicValNat 2 f := by omega
    calc 2 ^ padicValNat 2 (P ^ f - 1) ≤ 2 ^ padicValNat 2 (P ^ (2 * f) - 1) :=
          Nat.pow_le_pow_right (by norm_num) hle
      _ = 2 ^ padicValNat 2 (P + 1) * 2 ^ padicValNat 2 (P - 1) * 2 ^ padicValNat 2 f := by
          rw [hv, pow_add, pow_add]
      _ ≤ (P + 1) * (P - 1) * f := by
          gcongr
          · exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          · exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      _ ≤ P ^ (2 + 1) * f := by
          gcongr
          have : (P + 1) * (P - 1) ≤ P * P := by
            obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
            simp; nlinarith
          calc (P + 1) * (P - 1) ≤ P * P := this
            _ ≤ P ^ 3 := by
              calc P * P = P ^ 2 := (sq P).symm
                _ ≤ P ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · have hodd' : Odd ℓ := hodd
    have hl3 : 3 ≤ ℓ := by have := hl.two_le; rcases hodd' with ⟨m, hm⟩; omega
    set x := P ^ (ℓ - 1) with hx
    have hx1 : 1 < x := Nat.one_lt_pow (by omega) (by omega)
    have hxn : ¬ ℓ ∣ x := fun h => hnd (hl.dvd_of_dvd_pow h)
    have hxy : ℓ ∣ x - 1 := by
      have hcop : Nat.Coprime P ℓ := (Nat.Prime.coprime_iff_not_dvd hl).2 hnd |>.symm
      have := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hl] at this
      exact (Nat.modEq_iff_dvd' (by omega)).1 this.symm
    have key := padicValNat.pow_sub_pow (p := ℓ) (x := x) (y := 1) (n := f) hodd hx1 hxy hxn hf.ne'
    simp only [one_pow] at key
    have hdvd : P ^ f - 1 ∣ x ^ f - 1 := by
      have := Nat.sub_dvd_pow_sub_pow (P ^ f) 1 (ℓ - 1)
      simpa [hx, ← pow_mul, mul_comm] using this
    have hne : x ^ f - 1 ≠ 0 := by
      have : 1 < x ^ f := Nat.one_lt_pow hf.ne' hx1
      omega
    have hle : padicValNat ℓ (P ^ f - 1) ≤ padicValNat ℓ (x ^ f - 1) :=
      padicValNat_dvd_iff_le hne |>.1 (dvd_trans pow_padicValNat_dvd hdvd)
    calc ℓ ^ padicValNat ℓ (P ^ f - 1) ≤ ℓ ^ padicValNat ℓ (x ^ f - 1) :=
          Nat.pow_le_pow_right hl.pos hle
      _ = ℓ ^ padicValNat ℓ (x - 1) * ℓ ^ padicValNat ℓ f := by rw [key, pow_add]
      _ ≤ x * f := by
          gcongr
          exact le_trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (by omega)
      _ ≤ P ^ (ℓ + 1) * f := by
          gcongr
          exact Nat.pow_le_pow_right (by omega) (by omega)

theorem exists_strip (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (c : ℕ) :
    ∀ M : ℕ, M ≠ 0 → (∀ ℓ ∈ S, ∀ M' : ℕ, M' ∣ M → ℓ ^ padicValNat ℓ M' ≤ c) →
      ∃ e, e ∣ M ∧ (∀ ℓ ∈ S, ¬ ℓ ∣ e) ∧ M ≤ e * c ^ S.card := by
  induction S using Finset.induction_on with
  | empty => intro M hM _; exact ⟨M, dvd_rfl, by simp, by simp⟩
  | insert ℓ S hℓ ih =>
    intro M hM hc
    have hlp : ℓ.Prime := hS ℓ (Finset.mem_insert_self _ _)
    haveI := Fact.mk hlp
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM ℓ hlp.ne_one
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hM
    have hm_dvd : m ∣ ℓ ^ a * m := dvd_mul_left _ _
    have hca : ℓ ^ a ≤ c := by
      have := hc ℓ (Finset.mem_insert_self _ _) (ℓ ^ a) (dvd_mul_right _ _)
      simpa [padicValNat.prime_pow] using this
    obtain ⟨e, he, hne, hle⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)) m hm0
      (fun x hx M' hM' => hc x (Finset.mem_insert_of_mem hx) M' (dvd_trans hM' hm_dvd))
    refine ⟨e, dvd_trans he hm_dvd, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact fun h => hm (dvd_trans h he)
      · exact hne x hx
    · rw [Finset.card_insert_of_notMem hℓ, pow_succ]
      calc ℓ ^ a * m ≤ c * (e * c ^ S.card) := Nat.mul_le_mul hca hle
        _ = e * (c ^ S.card * c) := by ring

theorem poly_lt_exp (C ω : ℕ) : ∃ f0 : ℕ, ∀ f, f0 ≤ f → C * f ^ ω + 1 < 2 ^ f := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt ω (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / ((C : ℝ) + 1) := by positivity
  obtain ⟨f0, hf0⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hpos))
  refine ⟨max f0 1, fun f hf => ?_⟩
  have hf1 : 1 ≤ f := le_trans (le_max_right _ _) hf
  have h1 := hf0 f (le_trans (le_max_left _ _) hf)
  have h2pos : (0 : ℝ) < 2 ^ f := by positivity
  rw [div_lt_iff₀ h2pos] at h1
  have h3 : (1 : ℝ) ≤ (f : ℝ) ^ ω := one_le_pow₀ (by exact_mod_cast hf1)
  have h4 : ((C : ℝ) + 1) * (f : ℝ) ^ ω < 2 ^ f := by
    have hC : (0 : ℝ) < (C : ℝ) + 1 := by positivity
    calc ((C : ℝ) + 1) * (f : ℝ) ^ ω < ((C : ℝ) + 1) * (1 / ((C : ℝ) + 1) * 2 ^ f) :=
          mul_lt_mul_of_pos_left h1 hC
      _ = 2 ^ f := by field_simp
  have h5 : (C : ℝ) * (f : ℝ) ^ ω + 1 < 2 ^ f := by nlinarith
  exact_mod_cast h5

/-- For every `q > 0` and `N` there is `K` such that, for every prime `p ∣ q` and every `f` with
`p ^ f > K`, some divisor `e` of `p ^ f - 1` prime to `q` exceeds `N`. -/
theorem exists_coprime_dvd_large (q N : ℕ) (hq : 0 < q) : ∃ K : ℕ, ∀ p f : ℕ, p.Prime → p ∣ q →
    K < p ^ f → ∃ e : ℕ, e ∣ p ^ f - 1 ∧ Nat.Coprime e q ∧ N < e := by
  classical
  set S := q.primeFactors with hSdef
  set ω := S.card
  set A := q ^ (q + 1) with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hq
  obtain ⟨f0, hf0⟩ := poly_lt_exp (N * A ^ ω) ω
  refine ⟨q ^ max f0 1, fun p f hp hpq hK => ?_⟩
  have hple : p ≤ q := Nat.le_of_dvd hq hpq
  have hf : max f0 1 ≤ f := by
    by_contra hlt
    push Not at hlt
    have : p ^ f ≤ q ^ max f0 1 :=
      calc p ^ f ≤ q ^ f := Nat.pow_le_pow_left hple f
        _ ≤ q ^ max f0 1 := Nat.pow_le_pow_right hq hlt.le
    omega
  have hf1 : 1 ≤ f := le_trans (le_max_right _ _) hf
  have hf0' : f0 ≤ f := le_trans (le_max_left _ _) hf
  have hp2 := hp.two_le
  have hM : p ^ f - 1 ≠ 0 := by
    have : 1 < p ^ f := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hSp : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have hbound : ∀ ℓ ∈ S, ∀ M' : ℕ, M' ∣ p ^ f - 1 → ℓ ^ padicValNat ℓ M' ≤ A * f := by
    intro ℓ hℓ M' hM'
    have hlp := hSp ℓ hℓ
    have hℓq : ℓ ≤ q := Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hℓ)
    have hmono : padicValNat ℓ M' ≤ padicValNat ℓ (p ^ f - 1) := by
      haveI := Fact.mk hlp
      exact (padicValNat_dvd_iff_le hM).1 (dvd_trans pow_padicValNat_dvd hM')
    have h1 : ℓ ^ padicValNat ℓ M' ≤ ℓ ^ padicValNat ℓ (p ^ f - 1) :=
      Nat.pow_le_pow_right hlp.pos hmono
    refine le_trans h1 ?_
    by_cases hlp' : ℓ ∣ p
    · have : ¬ ℓ ∣ p ^ f - 1 := by
        intro hd
        have h2 : ℓ ∣ p ^ f := dvd_pow hlp' (by omega)
        have h3 : ℓ ∣ p ^ f - (p ^ f - 1) := Nat.dvd_sub h2 hd
        have : p ^ f - (p ^ f - 1) = 1 := by
          have : 1 ≤ p ^ f := Nat.one_le_pow _ _ (by omega)
          omega
        rw [this] at h3
        exact hlp.one_lt.ne' (Nat.dvd_one.1 h3)
      rw [padicValNat.eq_zero_of_not_dvd this]
      simpa using Nat.mul_le_mul hA1 hf1
    · refine le_trans (pow_padicVal_le hlp hp2 hlp' hf1) ?_
      apply Nat.mul_le_mul_right
      calc p ^ (ℓ + 1) ≤ q ^ (ℓ + 1) := Nat.pow_le_pow_left hple _
        _ ≤ q ^ (q + 1) := Nat.pow_le_pow_right hq (by omega)
  obtain ⟨e, he, hne, hle⟩ := exists_strip S hSp (A * f) (p ^ f - 1) hM hbound
  refine ⟨e, he, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun k hk hke hkq => ?_
    exact hne k (Nat.mem_primeFactors.2 ⟨hk, hkq, hq.ne'⟩) hke
  · by_contra hN
    push Not at hN
    have h1 : p ^ f - 1 ≤ N * A ^ ω * f ^ ω :=
      calc p ^ f - 1 ≤ e * (A * f) ^ ω := hle
        _ ≤ N * (A * f) ^ ω := Nat.mul_le_mul_right _ hN
        _ = N * A ^ ω * f ^ ω := by rw [mul_pow]; ring
    have h2 := hf0 f hf0'
    have h3 : 2 ^ f ≤ p ^ f := Nat.pow_le_pow_left hp2 f
    omega

end NikolovSegal.PowerWidth
