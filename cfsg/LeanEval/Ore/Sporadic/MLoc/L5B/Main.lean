module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Cases

/-!
# `L5B`: order restrictions in `C(t)`

Using the bridge `π5` to the Baby Monster and the ATLAS list of element orders of `B` (no element of order `65` or `125`), shows that no element of `C(tGmat)` has order divisible by `65` or `125`. This is the Monster-side input to the 5B-class analysis; see ATLAS and Wilson, *The Finite Simple Groups*, §5.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.LeanEval.Ore.BM CFSG.Monster.B CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

/-- `p`-power roots commute inside `zpowers g` -/
theorem commute_pow_root {g y : Gmat} (hy : y ∈ Subgroup.zpowers g) (n : ℕ) : y * g ^ n = g ^ n * y := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  exact ((Commute.refl g).zpow_left m |>.pow_right n).eq

/-- B-side order of an odd-order element of `C(t)` -/
theorem orderOf_B_odd {u : Gmat} (hu : u ∈ cent tGmat) (hodd : Odd (orderOf u)) :
    orderOf (π5 ⟨u, hu⟩) = orderOf u := by
  have := orderOf_π5_odd (u := ⟨u, hu⟩) (by rwa [Subgroup.orderOf_mk])
  rwa [Subgroup.orderOf_mk] at this

/-- No element of `C(tGmat)` has order divisible by `65`. -/
theorem not_dvd_65 {g : Gmat} (hg : g ∈ cent tGmat) (h : 65 ∣ orderOf g) : False := by
  haveI : Finite Gmat := finite_Gmat
  have hu := orderOf_pow_orderOf_div (orderOf_pos g).ne' h
  have hmem : g ^ (orderOf g / 65) ∈ cent tGmat := Subgroup.pow_mem _ hg _
  have := orderOf_B_odd hmem (by rw [hu]; decide)
  rw [hu] at this
  exact CFSG.HardMathSupport.Dickson.Sec6.I1431.noOrder65_B _ this

/-- No element of `C(tGmat)` has order divisible by `125`. -/
theorem not_dvd_125 {g : Gmat} (hg : g ∈ cent tGmat) (h : 125 ∣ orderOf g) : False := by
  haveI : Finite Gmat := finite_Gmat
  have hu := orderOf_pow_orderOf_div (orderOf_pos g).ne' (show 5 ^ 3 ∣ orderOf g by simpa using h)
  have hmem : g ^ (orderOf g / 5 ^ 3) ∈ cent tGmat := Subgroup.pow_mem _ hg _
  have hodd : Odd (orderOf (g ^ (orderOf g / 5 ^ 3))) := by rw [hu]; decide
  have hB := orderOf_B_odd hmem hodd
  have h25 := CFSG.LeanEval.Ore.BFive.B_five_exp (s := π5 ⟨g ^ (orderOf g / 5 ^ 3), hmem⟩)
    ⟨3, by rw [hB, hu]⟩
  have := orderOf_dvd_of_pow_eq_one h25
  rw [hB, hu] at this
  norm_num at this


/-- An element of `⟨g⟩` has order dividing that of `g`. -/
theorem orderOf_dvd_of_mem_zpowers' {g y : Gmat} (hy : y ∈ Subgroup.zpowers g) :
    orderOf y ∣ orderOf g := by
  haveI : Finite Gmat := finite_Gmat
  have := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.2 hy)
  rwa [Nat.card_zpowers, Nat.card_zpowers] at this

/-- **L5B** (`CgL5B` of `MLoc/CgenSplit`), from the named residuals. -/
theorem cgL5B_holds (H5p : H_5B_prime_stmt) (H5c : H_5B_2C_stmt) (Hcl : H_5class_stmt) :
    CgL5B := by
  intro g hC h3 h7 h11 y hy hy5 hy5A
  obtain ⟨hgC, hnoH, hroot, hconj⟩ := hC
  haveI : Finite Gmat := finite_Gmat
  have hno : ¬ ∃ w : Gmat, IsConj xGmat w ∧ w * g = g * w := fun h => by
    obtain ⟨c, hc⟩ := hmat_conj_of_twoB h
    exact hnoH c hc
  have hgcent : g ∈ cent tGmat := hgC
  have h5 : 5 ∣ orderOf g := by
    have := orderOf_dvd_of_mem_zpowers' hy
    rwa [hy5] at this
  obtain ⟨k, hk⟩ := Hcl y hy5 hy5A
  have hk5 : ¬ 5 ∣ k := by
    rintro ⟨j, rfl⟩
    have h1 : xFiveB ^ (5 * j) = 1 := by rw [pow_mul, xFiveB_pow_five, one_pow]
    rw [h1] at hk
    have := isConj_one_right.1 hk
    rw [this, orderOf_one] at hy5
    omega
  have hyx : IsConj xFiveB y := (xFiveB_conj_pow hk5).trans hk
  -- the prime 13 and the 5-exponent
  have n13 : ¬ 13 ∣ orderOf g := fun h13 =>
    not_dvd_65 hgcent (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5 h13 |>.trans (dvd_refl _))
  have n125 : ¬ 125 ∣ orderOf g := fun h => not_dvd_125 hgcent h
  -- the primes 17, 19, 23, 31, 47 via H_5B_prime
  have nq : ∀ q : ℕ, q.Prime → q ∈ ({17, 19, 23, 31, 47} : Finset ℕ) → ¬ q ∣ orderOf g := by
    intro q hq hqm hqo
    obtain ⟨hm, ho, -⟩ := root_spec hq hqo
    refine H5p y (g ^ (orderOf g / q)) hyx (commute_pow_root hy _) ?_
    rw [ho]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm ⊢
    omega
  have n17 := nq 17 (by norm_num) (by simp)
  have n19 := nq 19 (by norm_num) (by simp)
  have n23 := nq 23 (by norm_num) (by simp)
  have n31 := nq 31 (by norm_num) (by simp)
  have n47 := nq 47 (by norm_num) (by simp)
  -- the 5-part, seen from `y`
  have hB5 : ∃ k', IsConj (xFiveB ^ k') (g ^ (orderOf g / 5)) := by
    obtain ⟨-, hoz, -⟩ := root_spec (by norm_num : (5 : ℕ).Prime) h5
    obtain ⟨m, hm⟩ := exists_pow_of_order5 h5 hy (Subgroup.npow_mem_zpowers g _) hy5 hoz
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    refine ⟨k * m, isConj_iff.2 ⟨c, ?_⟩⟩
    rw [pow_mul, ← hm, ← hc, conj_pow]
  -- 4 does not divide the order
  have n4 : ¬ 4 ∣ orderOf g := by
    intro h4
    have h2 : 2 ∣ orderOf g := (by norm_num : 2 ∣ 4).trans h4
    obtain ⟨-, ho2, -⟩ := root_spec Nat.prime_two h2
    have hcomm : g ^ (orderOf g / 2) * g = g * g ^ (orderOf g / 2) :=
      (Commute.self_pow g _).symm.eq
    rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes _ ho2 with hx | ht
    · exact hno ⟨_, hx, hcomm⟩
    · exact H5c g h5 h4 hB5 ht
  -- the order divides `2^42 * 5^6`
  have hdvd : orderOf g ∣ 2 ^ 42 * 5 ^ 6 * (3 ^ 13 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    have := Subgroup.orderOf_dvd_natCard (Subgroup.centralizer ({tGmat} : Set Gmat)) hgC
    rw [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat] at this
    have e : 2 * CFSG.Open.monsterBabyOrder =
        2 ^ 42 * 5 ^ 6 * (3 ^ 13 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
      norm_num [CFSG.Open.monsterBabyOrder]
    rwa [e] at this
  have hcop : Nat.Coprime (orderOf g) (3 ^ 13 * 7 ^ 2 * 11 * 13 * 17 * 19 * 23 * 31 * 47) := by
    have c := fun p (hp : p.Prime) (h : ¬ p ∣ orderOf g) => coprime_of_not_dvd hp h
    refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Nat.Coprime.pow_right _ (c 3 Nat.prime_three h3)
    · exact Nat.Coprime.pow_right _ (c 7 (by norm_num) h7)
    · exact c 11 (by norm_num) h11
    · exact c 13 (by norm_num) n13
    · exact c 17 (by norm_num) n17
    · exact c 19 (by norm_num) n19
    · exact c 23 (by norm_num) n23
    · exact c 31 (by norm_num) n31
    · exact c 47 (by norm_num) n47
  have h25 : orderOf g ∣ 2 ^ 42 * 5 ^ 6 := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨a1, b1, ha1, hb1, hab⟩ := Nat.dvd_mul.1 h25
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ha1
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : (5 : ℕ).Prime)).1 hb1
  have ha : a ≤ 1 := by
    by_contra hne
    have d1 : 4 ∣ 2 ^ a := by
      have := pow_dvd_pow 2 (show 2 ≤ a by omega)
      simpa using this
    have d2 : 2 ^ a ∣ orderOf g := by rw [← hab]; exact Dvd.intro _ rfl
    exact n4 (d1.trans d2)
  have hb2 : b ≤ 2 := by
    by_contra hne
    have d1 : 125 ∣ 5 ^ b := by
      have := pow_dvd_pow 5 (show 3 ≤ b by omega)
      simpa using this
    have d2 : 5 ^ b ∣ orderOf g := by rw [← hab]; exact Dvd.intro_left _ rfl
    exact n125 (d1.trans d2)
  have hb1 : 1 ≤ b := by
    by_contra hne
    have : b = 0 := by omega
    rw [this, pow_zero, mul_one] at hab
    rw [← hab] at h5
    exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) h5) (by norm_num)
  have hord : orderOf g = 5 ∨ orderOf g = 10 ∨ orderOf g = 25 ∨ orderOf g = 50 := by
    rw [← hab]
    interval_cases a <;> interval_cases b <;> simp
  rcases hord with h | h | h | h
  · exact absurd (twoB_of_order5 hgC h) hno
  · exfalso
    have hs2 : orderOf (g ^ 5) = 2 := by
      rw [orderOf_pow' _ (by norm_num), h]; norm_num
    have hcomm : g ^ 5 * g = g * g ^ 5 := (Commute.self_pow g _).symm.eq
    rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes _ hs2 with hx | ht
    · exact hno ⟨_, hx, hcomm⟩
    · exact hno (twoB_of_order10 h ht)
  · exact Or.inl h
  · exact Or.inr h

end CFSG.LeanEval.Ore.M.L5B
