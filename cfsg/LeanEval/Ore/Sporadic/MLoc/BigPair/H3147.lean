module

public import LeanEval.Ore.Sporadic.BMBridge
public import LeanEval.Ore.Sporadic.B.Slp31.Fact
public import LeanEval.Ore.Sporadic.B.Slp47.Fact
public import LeanEval.Ore.Sporadic.B.Primes.P31Final
public import LeanEval.Ore.Sporadic.MLoc.BigPairC
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent5B
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Final13Pairs

/-!
# BigPair: normaliser pairs for `p = 31, 47` in `Gmat`, from the Baby Monster

`B31_witness_ok` (`t` of order `31`, `x t x⁻¹ = t⁹`, `9` of order `15`) and `B47_witness_ok`
(`47:23`) live in `B = C(2A)/⟨2A⟩`.  Lifting along `BM.πB : C(tGmat) → B` (kernel of order `2`,
central) and taking odd parts gives `y g : Gmat` with `orderOf y = p`, `g y g⁻¹ = y ^ k`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Tri CFSG.Blueprint
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- abstract lift: `f : H → K` surjective with kernel of exponent two, central -/
theorem lift_aux {H K : Type*} [Group H] [Group K] (f : H →* K) (hf : Function.Surjective f)
    (hker : ∀ u : H, f u = 1 → u * u = 1 ∧ ∀ w, Commute u w) {p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (h : ∃ t x : K, orderOf t = p ∧ x * t * x⁻¹ = t ^ k) :
    ∃ y g : H, orderOf y = p ∧ g * y * g⁻¹ = y ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, x, ht, hx⟩ := h
  obtain ⟨a, ha⟩ := hf t
  obtain ⟨b, hb⟩ := hf x
  obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have htp : t ^ p = 1 := ht ▸ pow_orderOf_eq_one t
  have hy1 : f (a ^ (p + 1)) = t := by
    rw [map_pow, ha, pow_succ, htp, one_mul]
  have hyp : (a ^ (p + 1)) ^ p = 1 := by
    have hv : f (a ^ p) = 1 := by rw [map_pow, ha, htp]
    obtain ⟨hv2, -⟩ := hker _ hv
    rw [← pow_mul, mul_comm, pow_mul, show p + 1 = 2 * (m + 1) by omega, pow_mul, sq, hv2, one_pow]
  have hyo : orderOf (a ^ (p + 1)) = p := by
    refine orderOf_eq_prime hyp ?_
    intro h1
    rw [h1, map_one] at hy1
    rw [← hy1, orderOf_one] at ht
    exact hp.one_lt.ne ht
  generalize a ^ (p + 1) = y at hy1 hyp hyo
  obtain ⟨hu2, huc⟩ := hker ((y ^ k)⁻¹ * (b * y * b⁻¹)) (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, hy1, hb, hx]
    simp)
  refine ⟨y, b, hyo, ?_⟩
  set u := (y ^ k)⁻¹ * (b * y * b⁻¹) with hu
  have hwu : b * y * b⁻¹ = y ^ k * u := by rw [hu]; group
  have hwp : (b * y * b⁻¹) ^ p = 1 := by
    rw [conj_pow, hyp]; simp
  have hup : u ^ p = u := by
    rw [hm, pow_succ, pow_mul, sq, hu2, one_pow, one_mul]
  have hu0 : u = 1 := by
    have : (b * y * b⁻¹) ^ p = u := by
      rw [hwu, ((huc _).symm).mul_pow, ← pow_mul, mul_comm, pow_mul, hyp, one_pow, one_mul, hup]
    rw [← this, hwp]
  rw [hwu, hu0, mul_one]

/-- an odd-prime-order normaliser pair of `B` lifts to `Gmat` -/
theorem ny_of_B {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ∃ t x : NativeSporadic.B, orderOf t = p ∧ x * t * x⁻¹ = t ^ k) :
    ∃ y g : Gmat, orderOf y = p ∧ g * y * g⁻¹ = y ^ k := by
  have hτ2 : (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) ^ 2 = 1 := by
    apply Subtype.ext
    have := pow_orderOf_eq_one tGmat
    rw [orderOf_tGmat] at this
    simpa using this
  have hτc : ∀ w : ↥(cent tGmat),
      Commute (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) w :=
    fun w => Subtype.ext ((Subgroup.mem_centralizer_singleton_iff (k := (w : Gmat)) (g := tGmat)).1 w.2).symm
  have hker : ∀ u : ↥(cent tGmat), BM.πB u = 1 → u * u = 1 ∧ ∀ w, Commute u w := by
    intro u hu
    have hu' : u ∈ Subgroup.zpowers
        (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) := by
      rw [← BM.πB_ker]; exact hu
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu'
    refine ⟨?_, fun w => (hτc w).zpow_left n⟩
    rw [← zpow_add, ← two_mul, zpow_mul, zpow_ofNat, hτ2, one_zpow]
  obtain ⟨y, g, hy, hg⟩ := lift_aux BM.πB BM.πB_surj hker hp hp2 h
  refine ⟨(y : Gmat), (g : Gmat), ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe] at hy; exact hy
  · have := congrArg Subtype.val hg
    simpa using this

theorem not_commute_five_31 {z y : Gmat} (hz : orderOf z = 5) (hy : orderOf y = 31) :
    z * y ≠ y * z := by
  by_cases hI : InvertedByTwoA z
  · exact not_commute_five_A hz hI (by norm_num) (by norm_num) hy (by norm_num)
  · exact not_commute_five_B cent5BDvd hz hI hy (by norm_num)

/-- odd-order lift along a map with central exponent-two kernel -/
theorem lift_odd {H K : Type*} [Group H] [Group K] (f : H →* K)
    (hker : ∀ u : H, f u = 1 → u * u = 1 ∧ ∀ w, Commute u w) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {a : H} (ha : orderOf (f a) = p) :
    ∃ y : H, f y = f a ∧ orderOf y = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have htp : (f a) ^ p = 1 := ha ▸ pow_orderOf_eq_one (f a)
  have hy1 : f (a ^ (p + 1)) = f a := by
    rw [map_pow, pow_succ, htp, one_mul]
  have hyp : (a ^ (p + 1)) ^ p = 1 := by
    have hv : f (a ^ p) = 1 := by rw [map_pow, htp]
    obtain ⟨hv2, -⟩ := hker _ hv
    rw [← pow_mul, mul_comm, pow_mul, show p + 1 = 2 * (m + 1) by omega, pow_mul, sq, hv2, one_pow]
  refine ⟨a ^ (p + 1), hy1, orderOf_eq_prime hyp ?_⟩
  intro h1
  rw [h1, map_one] at hy1
  rw [← hy1, orderOf_one] at ha
  exact hp.one_lt.ne ha

/-- commuting odd-prime-order elements lift to commuting elements of the same orders -/
theorem lift_comm {H K : Type*} [Group H] [Group K] (f : H →* K) (hf : Function.Surjective f)
    (hker : ∀ u : H, f u = 1 → u * u = 1 ∧ ∀ w, Commute u w) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) {u v : K} (hu : orderOf u = p) (hv : orderOf v = q)
    (huv : Commute u v) :
    ∃ x y : H, orderOf x = p ∧ orderOf y = q ∧ Commute x y := by
  obtain ⟨a, ha⟩ := hf u
  obtain ⟨b, hb⟩ := hf v
  obtain ⟨x, hx1, hxo⟩ := lift_odd f hker hp hp2 (a := a) (by rw [ha, hu])
  obtain ⟨y, hy1, hyo⟩ := lift_odd f hker hq hq2 (a := b) (by rw [hb, hv])
  rw [ha] at hx1
  rw [hb] at hy1
  refine ⟨x, y, hxo, hyo, ?_⟩
  obtain ⟨hc2, hcc⟩ := hker (y⁻¹ * (x * y * x⁻¹)) (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hx1, hy1, huv.eq]; group)
  obtain ⟨n, hn⟩ := hq.eq_two_or_odd'.resolve_left hq2
  have hyq : y ^ q = 1 := hyo ▸ pow_orderOf_eq_one y
  set c := y⁻¹ * (x * y * x⁻¹) with hc
  have hxy : x * y * x⁻¹ = y * c := by rw [hc]; group
  have hcq : c ^ q = c := by
    rw [hn, pow_succ, pow_mul, sq, hc2, one_pow, one_mul]
  have h1 : (x * y * x⁻¹) ^ q = 1 := by rw [conj_pow, hyq]; simp
  have hc1 : c = 1 := by
    rw [hxy, ((hcc y).symm).mul_pow, hyq, one_mul, hcq] at h1
    exact h1
  rw [hc1, mul_one] at hxy
  exact mul_inv_eq_iff_eq_mul.1 hxy

open CFSG.Monster.Tri in
theorem hker_B : ∀ u : ↥(cent tGmat), BM.πB u = 1 → u * u = 1 ∧ ∀ w, Commute u w := by
  have hτ2 : (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) ^ 2 = 1 := by
    apply Subtype.ext
    have := pow_orderOf_eq_one tGmat
    rw [orderOf_tGmat] at this
    simpa using this
  have hτc : ∀ w : ↥(cent tGmat),
      Commute (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) w :=
    fun w => Subtype.ext ((Subgroup.mem_centralizer_singleton_iff (k := (w : Gmat))
      (g := tGmat)).1 w.2).symm
  intro u hu
  have hu' : u ∈ Subgroup.zpowers
      (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ : ↥(cent tGmat)) := by
    rw [← BM.πB_ker]; exact hu
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu'
  refine ⟨?_, fun w => (hτc w).zpow_left n⟩
  rw [← zpow_add, ← two_mul, zpow_mul, zpow_ofNat, hτ2, one_zpow]

theorem lift_comm_B {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    {u v : NativeSporadic.B} (hu : orderOf u = p) (hv : orderOf v = q) (huv : Commute u v) :
    ∃ x y : Gmat, orderOf x = p ∧ orderOf y = q ∧ Commute x y := by
  obtain ⟨x, y, hx, hy, hxy⟩ := lift_comm BM.πB BM.πB_surj hker_B hp hq hp2 hq2 hu hv huv
  refine ⟨(x : Gmat), (y : Gmat), ?_, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe] at hx; exact hx
  · rw [← Subgroup.orderOf_coe] at hy; exact hy
  · exact congrArg Subtype.val hxy.eq

open CFSG.Monster.B.Pinned in
/-- `31 ∤ |C_B(zFive)|`: a commuting 31-element would lift to an element of order 31 commuting
with an element of order 5 of the Monster -/
theorem not_dvd_cent_zFive_31 : ¬ 31 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) := by
  intro h
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) 31 h
  have hwc : Commute zFive (w : NativeSporadic.B) :=
    (Subgroup.mem_centralizer_singleton_iff.1 w.2).symm
  have hw' : orderOf (w : NativeSporadic.B) = 31 := by rw [Subgroup.orderOf_coe]; exact hw
  obtain ⟨x, y, hx, hy, hxy⟩ := lift_comm_B (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    orderOf_zFive hw' hwc
  exact not_commute_five_31 hx hy hxy.eq

theorem ny31 : ∃ y g : Gmat, orderOf y = 31 ∧ g * y * g⁻¹ = y ^ 9 :=
  ny_of_B (by norm_num) (by norm_num) CFSG.LeanEval.Ore.Slp31.B31_witness_ok

theorem ny47 : ∃ y g : Gmat, orderOf y = 47 ∧ g * y * g⁻¹ = y ^ 2 :=
  ny_of_B (by norm_num) (by norm_num) CFSG.LeanEval.Ore.Slp47.B47_witness_ok



open CFSG.LeanEval.Ore in
/-- `|C_B(s)| ≤ 31` for `s` of order `31` -/
theorem hB31 : ∀ s : NativeSporadic.B, orderOf s = 31 →
    Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 31 := by
  obtain ⟨t, x, ht, hx⟩ := Slp31.B31_witness_ok
  obtain ⟨t47, x47, h47, hx47⟩ := Slp47.B47_witness_ok
  exact B31_centralizer_le t x t47 x47 ht hx h47 hx47 not_dvd_cent_zFive_31

open CFSG.LeanEval.Ore in
/-- `|C_B(s)| ≤ 47` for `s` of order `47` -/
theorem hB47 : ∀ s : NativeSporadic.B, orderOf s = 47 →
    Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 47 := by
  obtain ⟨t47, x47, h47, hx47⟩ := Slp47.B47_witness_ok
  exact fun s hs => (B47_card_centralizer_all t47 x47 h47 hx47 hs).le

/-- **`h3147`** for the Monster: no element of order divisible by `31` or `47` has order divisible
by another prime of `bigPrimes13'`. -/
theorem h3147_Gmat : ∀ g : Gmat, ∀ p ∈ ({31, 47} : Finset ℕ), ∀ q ∈ bigPrimes13',
    p ∣ orderOf g → q ∣ orderOf g → p = q := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  intro g p hp q hq hpg hqg
  by_contra hne
  have hp' : p = 31 ∨ p = 47 := by simpa using hp
  have hqp : q ≠ p := fun h => hne h.symm
  have hq' : q.Prime ∧ 7 ≤ q := by
    simp only [bigPrimes13', Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num⟩
  rcases hp' with rfl | rfl
  · exact CFSG.LeanEval.Ore.M.bigpair_31_47 (Or.inl rfl) hq'.1 hq'.2 hqp
      hB31 two_A_product_le_six hpg hqg
  · exact CFSG.LeanEval.Ore.M.bigpair_31_47 (Or.inr rfl) hq'.1 hq'.2 hqp
      hB47 two_A_product_le_six hpg hqg

end CFSG.LeanEval.Ore.M.BigPair
