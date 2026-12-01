module

public import LeanEval.Ore.Sporadic.B5B.Assembly
public import LeanEval.Ore.Sporadic.B5B.CardC

/-!
# B5B: `hodd5B_rest` from `hodd5B_core`

With `|C_B(zFive)| = 6000000 = 2^7·3·5^6`, an element `g ∈ C_B(zFive)` with `zFive ∈ ⟨g⟩`, `3 ∤ o(g)` that is
not a 5-power and not of order divisible by `25` with `o(g)` even has `o(g) = 2^a·5`, `a ≥ 1`, which is
`hodd5B_core`.  The involution-power hypothesis is not needed.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

variable [Finite Gmat]

/-- A divisor of `6000000` prime to 3 has the form `2^a · 5^c`. -/
theorem order_form {o : ℕ} (h : o ∣ 6000000) (h3 : ¬ 3 ∣ o) : ∃ a c : ℕ, o = 2 ^ a * 5 ^ c := by
  have h' : o ∣ 2 ^ 7 * 5 ^ 6 := by
    have hc : Nat.Coprime o 3 := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3))
    have : o ∣ (2 ^ 7 * 5 ^ 6) * 3 := by norm_num at h ⊢; exact h
    exact hc.dvd_of_dvd_mul_right this
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 h'
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
  obtain ⟨c, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hz
  exact ⟨a, c, rfl⟩

/-- Remaining case of `H_B5B` when `|C_B(zFive)| = 6000000`. -/
theorem hodd5B_rest (zB : NativeSporadic.B)
    (hC6 : Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) = 6000000)
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hvp : IsConj (gw Id.c5_vp) xGmat) (hFL : FiveLift) (hW : Witness) :
    ∀ g ∈ Subgroup.centralizer ({zFive} : Set NativeSporadic.B), zFive ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → (¬ ∃ k, orderOf g = 5 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) →
      ¬ (25 ∣ orderOf g ∧ orderOf g % 2 = 0) → g ∈ commutatorSet NativeSporadic.B := by
  intro g hg hzg h3 h5k _ h25
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hz5 : orderOf zFive = 5 := CFSG.Monster.B.Pinned.orderOf_zFive
  have hodv : orderOf g ∣ 6000000 := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) hg
    rwa [hC6] at this
  obtain ⟨a, c, hac⟩ := order_form hodv h3
  have h5o : 5 ∣ orderOf g := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers g) hzg
    rw [hz5, Nat.card_zpowers] at this
    exact this
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · exfalso; apply h5k
    refine ⟨c, ?_⟩; rw [hac, ha0]; simp
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · exfalso
    rw [hac, hc0] at h5o
    have : 5 ∣ 2 ^ a := by simpa using h5o
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) this)
    omega
  by_cases hc1 : c = 1
  · exact hodd5B_core hCw hcardz hvp hFL hW g hg hzg a ha (by rw [hac, hc1]; simp)
  · exfalso; apply h25
    have hc2 : 2 ≤ c := by omega
    refine ⟨?_, ?_⟩
    · rw [hac]
      exact Dvd.dvd.mul_left (by
        calc 25 = 5 ^ 2 := by norm_num
          _ ∣ 5 ^ c := pow_dvd_pow 5 hc2) _
    · rw [hac]
      have : 2 ∣ 2 ^ a * 5 ^ c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      omega

/-- prime divisors of `5^7·1209600` are `2, 3, 5, 7` -/
theorem prime_dvd_mainOrder {q : ℕ} (hq : q.Prime) (h : q ∣ 5 ^ 7 * 1209600) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  have e : 5 ^ 7 * 1209600 = 5 ^ 7 * (2 ^ 8 * 3 ^ 3 * 5 ^ 2 * 7) := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hq).1 h with h5 | h5
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1
      (hq.dvd_of_dvd_pow h5))))
  rcases (Nat.Prime.dvd_mul hq).1 h5 with h6 | h6
  rcases (Nat.Prime.dvd_mul hq).1 h6 with h7 | h7
  rcases (Nat.Prime.dvd_mul hq).1 h7 with h8 | h8
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h8))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h8)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1
      (hq.dvd_of_dvd_pow h7))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h6)))

/-- the order form from `not_dvd_card_C_B_zFive` and `¬ 7 ∣ |C|` -/
theorem order_form' (hFL : FiveLift)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hNo7 : ¬ 7 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)))
    {g : NativeSporadic.B} (hg : g ∈ Subgroup.centralizer ({zFive} : Set NativeSporadic.B))
    (h3 : ¬ 3 ∣ orderOf g) : ∃ a c : ℕ, orderOf g = 2 ^ a * 5 ^ c := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hodv := Subgroup.orderOf_dvd_natCard
    (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) hg
  have hpos : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨a, m, hm, hgm⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  have hprime : ∀ {q : ℕ}, q.Prime → q ∣ m → q = 5 := by
    intro q hq hqm
    have hqo : q ∣ orderOf g := by rw [hgm]; exact Dvd.dvd.mul_left hqm _
    have hqC : q ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) :=
      hqo.trans hodv
    by_contra hq5
    have hnd : ¬ q ∣ 5 ^ 7 * 1209600 := by
      intro hd
      rcases prime_dvd_mainOrder hq hd with h2 | h3' | h5 | h7
      · subst h2; exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hqm)
      · exact h3 (h3' ▸ hqo)
      · exact hq5 h5
      · exact hNo7 (h7 ▸ hqC)
    exact not_dvd_card_C_B_zFive hFL hcardz hq hnd hqC
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have := Nat.eq_prime_pow_of_unique_prime_dvd hm0 (fun {d} hd hdm => hprime hd hdm)
  exact ⟨a, m.primeFactorsList.length, by rw [hgm]; exact congrArg (2 ^ a * ·) this⟩

/-- Remaining case of `H_B5B` when `7 ∤ |C_B(zFive)|`. -/
theorem hodd5B_rest' (zB : NativeSporadic.B)
    (hNo7 : ¬ 7 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)))
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hvp : IsConj (gw Id.c5_vp) xGmat) (hFL : FiveLift) (hW : Witness) :
    ∀ g ∈ Subgroup.centralizer ({zFive} : Set NativeSporadic.B), zFive ∈ Subgroup.zpowers g →
      ¬ 3 ∣ orderOf g → (¬ ∃ k, orderOf g = 5 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) →
      ¬ (25 ∣ orderOf g ∧ orderOf g % 2 = 0) → g ∈ commutatorSet NativeSporadic.B := by
  intro g hg hzg h3 h5k _ h25
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  have hz5 : orderOf zFive = 5 := CFSG.Monster.B.Pinned.orderOf_zFive
  obtain ⟨a, c, hac⟩ := order_form' hFL hcardz hNo7 hg h3
  have h5o : 5 ∣ orderOf g := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.zpowers g) hzg
    rw [hz5, Nat.card_zpowers] at this
    exact this
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · exfalso; apply h5k
    refine ⟨c, ?_⟩; rw [hac, ha0]; simp
  rcases Nat.eq_zero_or_pos c with hc0 | hc
  · exfalso
    rw [hac, hc0] at h5o
    have : 5 ∣ 2 ^ a := by simpa using h5o
    have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) this)
    omega
  by_cases hc1 : c = 1
  · exact hodd5B_core hCw hcardz hvp hFL hW g hg hzg a ha (by rw [hac, hc1]; simp)
  · exfalso; apply h25
    have hc2 : 2 ≤ c := by omega
    refine ⟨?_, ?_⟩
    · rw [hac]
      exact Dvd.dvd.mul_left (by
        calc 25 = 5 ^ 2 := by norm_num
          _ ∣ 5 ^ c := pow_dvd_pow 5 hc2) _
    · rw [hac]
      have : 2 ∣ 2 ^ a * 5 ^ c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      omega


end CFSG.LeanEval.Ore.M.C5B.B5B
