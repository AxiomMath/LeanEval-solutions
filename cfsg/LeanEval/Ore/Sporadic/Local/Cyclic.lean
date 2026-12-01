module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Group
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Cyclic Sylow centralisers

Exact upper bounds `|C_G(z)| ≤ c` for an element `z` of prime order `p` with `p ∥ |G|`, without
counting class sums:

* `card_centralizer_eq_of_no_commute` (idea (b)): if no element of prime order `q ≠ p` commutes
  with `z`, then `|C_G(z)| = p`.
* `exists_prime_commute_of_dvd`: every prime `q ∣ |C_G(z)|` gives an element of order `q`
  commuting with `z` (Cauchy); `card_centralizer_dvd_of_primes` turns "the primes of `|C_G(z)|` lie
  in `M`" into `|C_G(z)| ∣ M`.
* `sylow_normalizer_arith` (Sylow + one normaliser witness `x z x⁻¹ = z ^ k`):
  `|C_G(z)| · e · i = |G|` with `e ∣ p - 1`, `orderOf (k : ZMod p) ∣ e` and `i ≡ 1 [MOD p]`.
* `card_centralizer_le_of_arith`: the combination, ending in a finite arithmetic check over the
  divisors of `M`.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic

open Subgroup

variable {G : Type*} [Group G]

/-- `C_G(z)` is the centraliser of `⟨z⟩`. -/
theorem centralizer_zpowers_eq (z : G) :
    centralizer (zpowers z : Set G) = centralizer {z} := by
  ext x
  simp only [mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, SetLike.mem_coe]
  constructor
  · intro h; exact h z (mem_zpowers z)
  · intro h y hy
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hy
    exact ((show Commute z x from h).zpow_left n).eq

/-- Cauchy in `C_G(z)`: a prime `q ∣ |C_G(z)|` is the order of an element commuting with `z`. -/
theorem exists_prime_commute_of_dvd [Finite G] (z : G) {q : ℕ} (hq : q.Prime)
    (h : q ∣ Nat.card (centralizer ({z} : Set G))) : ∃ u : G, orderOf u = q ∧ Commute u z := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' q h
  refine ⟨u, by rw [Subgroup.orderOf_coe]; exact hu, ?_⟩
  have := (mem_centralizer_iff.1 u.2) z rfl
  exact this.symm

/-- If `z` commutes with `u`, then `orderOf z ∣ |C_G(u)|`. -/
theorem orderOf_dvd_card_centralizer_of_commute [Finite G] {u z : G} (h : Commute u z) :
    orderOf z ∣ Nat.card (centralizer ({u} : Set G)) := by
  have hz : z ∈ centralizer ({u} : Set G) := by
    rw [mem_centralizer_iff]; rintro _ rfl; exact h.eq
  have := Subgroup.orderOf_dvd_natCard (centralizer ({u} : Set G)) hz
  exact this

/-- `|C_G(z)| ∣ M` as soon as every prime divisor of `|C_G(z)|` divides `M`, for a Hall-type
divisor `M` of `|G|` (`M` coprime to `|G| / M`). -/
theorem card_centralizer_dvd_of_primes [Finite G] (z : G) {M : ℕ} (hM : M ∣ Nat.card G)
    (hcop : Nat.Coprime M (Nat.card G / M))
    (h : ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set G)) → q ∣ M) :
    Nat.card (centralizer ({z} : Set G)) ∣ M := by
  set n := Nat.card (centralizer ({z} : Set G))
  have hn : n ∣ M * (Nat.card G / M) := by
    rw [Nat.mul_div_cancel' hM]; exact Subgroup.card_subgroup_dvd_card _
  have hc : Nat.Coprime n (Nat.card G / M) := by
    apply Nat.coprime_of_dvd
    intro q hq hqn hqK
    have h1 : q ∣ Nat.gcd M (Nat.card G / M) := Nat.dvd_gcd (h q hq hqn) hqK
    rw [hcop.gcd_eq_one] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  exact hc.dvd_of_dvd_mul_right hn

/-- Idea (b): if no element of prime order `q ≠ p` commutes with `z` (of order `p`, `p ∥ |G|`),
then `C_G(z) = ⟨z⟩`, i.e. `|C_G(z)| = p`. -/
theorem card_centralizer_eq_of_no_commute [Finite G] {z : G} {p : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    (h : ∀ u : G, (orderOf u).Prime → orderOf u ≠ p → ¬ Commute u z) :
    Nat.card (centralizer ({z} : Set G)) = p := by
  set n := Nat.card (centralizer ({z} : Set G))
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ n → d = p := by
    intro d hd hdn
    obtain ⟨u, hu, hc⟩ := exists_prime_commute_of_dvd z hd hdn
    by_contra hne
    exact h u (hu ▸ hd) (hu ▸ hne) hc
  have hpn : p ∣ n := by
    rw [← hz]
    exact orderOf_dvd_card_centralizer_of_commute (Commute.refl z)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hn0 huniq
  have hnG : n ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  generalize n.primeFactorsList.length = a at hpow
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with h0 | h1 | h2
  · rw [h0, pow_zero] at hpow
    rw [hpow] at hpn
    exact absurd (Nat.dvd_one.1 hpn) hp.one_lt.ne'
  · rw [hpow, h1, pow_one]
  · rw [hpow] at hnG
    exact absurd ((pow_dvd_pow p h2).trans hnG) hnd

/-- Idea (b), class-level form: the hypothesis "no `u` of prime order `q ≠ p` commutes with `z`"
follows from "`p ∤ |C_G(u)|` for every `u` of prime order `q ≠ p`". -/
theorem card_centralizer_eq_of_not_dvd [Finite G] {z : G} {p : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hnd : ¬ p ^ 2 ∣ Nat.card G)
    (h : ∀ u : G, (orderOf u).Prime → orderOf u ≠ p →
      ¬ p ∣ Nat.card (centralizer ({u} : Set G))) :
    Nat.card (centralizer ({z} : Set G)) = p :=
  card_centralizer_eq_of_no_commute hp hz hnd fun u hu hne hc =>
    h u hu hne (hz ▸ orderOf_dvd_card_centralizer_of_commute hc)

/-- `⟨z⟩` is a Sylow `p`-subgroup when `orderOf z = p` and `p ∥ |G|`. -/
theorem exists_sylow_eq_zpowers [Finite G] {z : G} {p : ℕ} [hp : Fact p.Prime]
    (hz : orderOf z = p) (hnd : ¬ p ^ 2 ∣ Nat.card G) :
    ∃ P : Sylow p G, (P : Subgroup G) = zpowers z := by
  have hN : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hdvd : p ∣ Nat.card G := hz ▸ orderOf_dvd_natCard z
  have hfac : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p :=
      (hp.out.pow_dvd_iff_le_factorization hN).1 (by simpa using hdvd)
    by_contra hne
    exact hnd ((hp.out.pow_dvd_iff_le_factorization hN).2 (by omega))
  have hcard : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, hz]
  have hpg : IsPGroup p (zpowers z) := IsPGroup.of_card (n := 1) (by simpa using hcard)
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  refine ⟨P, ?_⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge hP
  rw [hcard, Sylow.card_eq_multiplicity, hfac]; simp

/-- Conjugation by `x` with `x z x⁻¹ = z ^ k` normalises `⟨z⟩`. -/
theorem mem_normalizer_of_conj_eq_pow [Finite G] {z x : G} {k : ℕ} (hx : x * z * x⁻¹ = z ^ k) :
    x ∈ normalizer (zpowers z : Set G) := by
  set H := zpowers z
  have hle : H.map (MulAut.conj x).toMonoidHom ≤ H := by
    rw [Subgroup.map_le_iff_le_comap]
    intro h hh
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hh
    show x * z ^ n * x⁻¹ ∈ H
    rw [← conj_zpow, hx, ← zpow_natCast, ← zpow_mul]
    exact zpow_mem (mem_zpowers z) _
  have heq : H.map (MulAut.conj x).toMonoidHom = H := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Subgroup.card_map_of_injective (MulAut.conj x).injective]
  rw [mem_normalizer_iff]
  intro h
  constructor
  · intro hh; exact hle ⟨h, hh, rfl⟩
  · intro hh
    rw [← heq] at hh
    obtain ⟨h', hh', he⟩ := hh
    have : h' = h := by
      simpa [MulAut.conj_apply] using he
    exact this ▸ hh'

/-- Sylow + one normaliser witness. For `z` of order `p` with `p ∥ |G|` and `x z x⁻¹ = z ^ k`:
`|C_G(z)| · e · i = |G|` where `e = |N(⟨z⟩) : C(⟨z⟩)|` divides `p - 1` and is a multiple of the
multiplicative order of `k` mod `p`, and `i = n_p ≡ 1 (mod p)`. -/
theorem sylow_normalizer_arith [Finite G] {z : G} {p : ℕ} (hp : p.Prime) (hz : orderOf z = p)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {x : G} {k : ℕ} (hx : x * z * x⁻¹ = z ^ k) :
    ∃ e i : ℕ, e ∣ p - 1 ∧ orderOf (k : ZMod p) ∣ e ∧
      Nat.card (centralizer ({z} : Set G)) * e * i = Nat.card G ∧ i % p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  set H := zpowers z with hH
  obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hz hnd
  set N := normalizer (H : Set G)
  set φ := H.normalizerMonoidHom
  refine ⟨Nat.card φ.range, N.index, ?_, ?_, ?_, ?_⟩
  · -- `e ∣ |Aut ⟨z⟩| = p - 1`
    have h1 := Subgroup.card_subgroup_dvd_card φ.range
    rwa [IsCyclic.card_mulAut, Nat.card_zpowers, hz, Nat.totient_prime hp] at h1
  · -- the witness `x` gives an element of order `ord_p(k)` in the image
    have hxN : x ∈ N := mem_normalizer_of_conj_eq_pow hx
    set a : φ.range := ⟨φ ⟨x, hxN⟩, ⟨_, rfl⟩⟩
    have hpowx : ∀ j : ℕ, x ^ j * z * (x ^ j)⁻¹ = z ^ (k ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, mul_inv_rev, show x ^ j * x * z * (x⁻¹ * (x ^ j)⁻¹) =
          x ^ j * (x * z * x⁻¹) * (x ^ j)⁻¹ by group, hx, ← conj_pow, ih, ← pow_mul]
    have hord : orderOf (k : ZMod p) ∣ orderOf a := by
      apply orderOf_dvd_of_pow_eq_one
      have ha : (φ ⟨x, hxN⟩) ^ orderOf a = 1 := by
        have := pow_orderOf_eq_one a
        exact congrArg Subtype.val this
      have hz' : x ^ orderOf a * z * (x ^ orderOf a)⁻¹ = z := by
        have := congrArg (fun f : MulAut H => ((f ⟨z, mem_zpowers z⟩ : H) : G)) ha
        simp only [MulAut.one_apply] at this
        rw [← map_pow, normalizerMonoidHom_apply_apply_coe] at this
        simpa using this
      rw [hpowx] at hz'
      have hm : k ^ orderOf a ≡ 1 [MOD orderOf z] := by
        rw [← pow_eq_pow_iff_modEq, pow_one]; exact hz'
      rw [hz] at hm
      rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact hm
    exact hord.trans (orderOf_dvd_natCard a)
  · -- `|N| = |C| · |range|` and `|G| = |N| · index`
    have hCN : centralizer (H : Set G) ≤ N := by
      intro c hc
      rw [mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have e := (mem_centralizer_iff.1 hc) h hh
        rwa [← e, mul_inv_cancel_right]
      · intro hh
        have e := (mem_centralizer_iff.1 hc) _ hh
        have e' : c * h = c * (c * h * c⁻¹) := by simpa [mul_assoc] using e
        have : c * h * c⁻¹ = h := (mul_left_cancel e').symm
        rwa [this] at hh
    have hker := Subgroup.normalizerMonoidHom_ker H
    have h1 : Nat.card N = Nat.card φ.ker * Nat.card φ.range := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker, mul_comm,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    have h2 : Nat.card φ.ker = Nat.card (centralizer ({z} : Set G)) := by
      rw [hker, ← centralizer_zpowers_eq,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv]
    rw [← h2, ← h1, Subgroup.card_mul_index]
  · -- Sylow's congruence
    have h1 := card_sylow_modEq_one p G
    rw [Sylow.card_eq_index_normalizer P] at h1
    have h2 : N.index ≡ 1 [MOD p] := by
      convert h1 using 4
      exact (congrArg (fun K : Subgroup G => (K : Set G)) hP).symm
    rw [h2, Nat.one_mod_eq_one.2 hp.one_lt.ne']

/-! ### The arithmetic check -/

/-- Product of a list of prime powers `(q, a) ↦ q ^ a`. -/
@[expose] def ppProd (l : List (ℕ × ℕ)) : ℕ := (l.map fun qa => qa.1 ^ qa.2).prod

/-- The divisors of `ppProd l` (with repetitions), for `l` a list of prime powers. -/
@[expose] def ppDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (q, a) :: l => ((List.range (a + 1)).map (q ^ ·)).flatMap fun u => (ppDivs l).map (u * ·)

theorem mem_ppDivs : ∀ (l : List (ℕ × ℕ)), (∀ qa ∈ l, qa.1.Prime) →
    ∀ d, d ∣ ppProd l → d ∈ ppDivs l
  | [], _, d, hd => by
    simp only [ppProd, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    simp [ppDivs, hd]
  | (q, a) :: l, hl, d, hd => by
    simp only [ppProd, List.map_cons, List.prod_cons] at hd
    obtain ⟨y, w, hy, hw, rfl⟩ := Nat.dvd_mul.1 hd
    have hq : q.Prime := hl (q, a) (by simp)
    obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow hq).1 hy
    have hw' := mem_ppDivs l (fun qa h => hl qa (by simp [h])) w hw
    simp only [ppDivs, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨q ^ b, ⟨b, by omega, rfl⟩, w, hw', rfl⟩

/-- The Boolean check: every divisor `d` of `M = ppProd l` that is compatible with Sylow's
theorem for some `e ∣ p - 1` with `e0 ∣ e` (i.e. `d e ∣ N` and `N / (d e) ≡ 1 (mod p)`)
satisfies `d ≤ c`. -/
@[expose] def arithOK (N p e0 c : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (ppDivs l).all fun d => (List.range p).all fun e =>
    !((p - 1) % e == 0 && e % e0 == 0 && e != 0 && N % (d * e) == 0 && N / (d * e) % p == 1)
      || decide (d ≤ c)

/-- Exact centraliser bound from Sylow + one normaliser witness, given `|C_G(z)| ∣ ppProd l`
(`l` a list of prime powers; see `card_centralizer_dvd_of_primes`, `dvd_ppProd_of_parts`).
`he0` is the order of `k` mod `p` (or a divisor of it). -/
theorem card_centralizer_le_of_arith_dvd [Finite G] {z : G} {p N e0 c : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hG : Nat.card G = N) (hnd : ¬ p ^ 2 ∣ N) {x : G} {k : ℕ}
    (hx : x * z * x⁻¹ = z ^ k) (he0 : e0 ∣ orderOf (k : ZMod p)) (l : List (ℕ × ℕ))
    (hl : ∀ qa ∈ l, qa.1.Prime) (hdM : Nat.card (centralizer ({z} : Set G)) ∣ ppProd l)
    (hok : arithOK N p e0 c l = true) :
    Nat.card (centralizer ({z} : Set G)) ≤ c := by
  subst hG
  obtain ⟨e, i, he, hke, hcard, hi⟩ := sylow_normalizer_arith hp hz hnd hx
  set d := Nat.card (centralizer ({z} : Set G))
  have hd := mem_ppDivs l hl d hdM
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he0' : e ≠ 0 := by rintro rfl; simp at he; omega
  have hep : e < p := by have := Nat.le_of_dvd hp1 he; omega
  have hd0 : 0 < d := Nat.card_pos
  have hde : 0 < d * e := Nat.mul_pos hd0 (Nat.pos_of_ne_zero he0')
  unfold arithOK at hok
  rw [List.all_eq_true] at hok
  have h2 := hok d hd
  rw [List.all_eq_true] at h2
  have h3 := h2 e (List.mem_range.2 hep)
  have hN : Nat.card G / (d * e) = i := by
    rw [← hcard, Nat.mul_div_cancel_left _ hde]
  have hmod : Nat.card G % (d * e) = 0 := by
    rw [← hcard]; exact Nat.mul_mod_right _ _
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    bne_eq_false_iff_eq, decide_eq_true_eq] at h3
  rcases h3 with ((((h | h) | h) | h) | h) | h
  · exact absurd (Nat.mod_eq_zero_of_dvd he) h
  · exact absurd (Nat.mod_eq_zero_of_dvd (he0.trans hke)) h
  · exact absurd h he0'
  · exact absurd hmod h
  · exact absurd (hN ▸ hi) h
  · exact h

/-- `card_centralizer_le_of_arith_dvd` for a Hall divisor `M = ppProd l` of `|G|` containing all
primes of `|C_G(z)|` (`hsupp`; discharge it with `supp_of_no_commute`). -/
theorem card_centralizer_le_of_arith [Finite G] {z : G} {p N e0 c : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hG : Nat.card G = N) (hnd : ¬ p ^ 2 ∣ N) {x : G} {k : ℕ}
    (hx : x * z * x⁻¹ = z ^ k) (he0 : e0 ∣ orderOf (k : ZMod p)) (l : List (ℕ × ℕ))
    (hl : ∀ qa ∈ l, qa.1.Prime) (hM : ppProd l ∣ N) (hcop : Nat.Coprime (ppProd l) (N / ppProd l))
    (hsupp : ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set G)) → q ∣ ppProd l)
    (hok : arithOK N p e0 c l = true) :
    Nat.card (centralizer ({z} : Set G)) ≤ c :=
  card_centralizer_le_of_arith_dvd hp hz hG hnd hx he0 l hl
    (card_centralizer_dvd_of_primes z (hG ▸ hM) (hG ▸ hcop) hsupp) hok

theorem pow_dvd_ppProd {l : List (ℕ × ℕ)} {qa : ℕ × ℕ} (h : qa ∈ l) :
    qa.1 ^ qa.2 ∣ ppProd l :=
  List.dvd_prod (List.mem_map.2 ⟨qa, h, rfl⟩)

/-- `n ∣ ppProd l` from: every prime of `n` occurs in `l`, and for `(q, a) ∈ l`,
`q ^ (a + 1) ∤ n` (local `q`-part bounds; e.g. for B, `|C(17A)|₂ ≤ 2 ^ 9`). -/
theorem dvd_ppProd_of_parts {n : ℕ} (hn : n ≠ 0) (l : List (ℕ × ℕ)) (hl : ∀ qa ∈ l, qa.1.Prime)
    (hsupp : ∀ q, q.Prime → q ∣ n → ∃ a, (q, a) ∈ l)
    (hpart : ∀ qa ∈ l, ¬ qa.1 ^ (qa.2 + 1) ∣ n) : n ∣ ppProd l := by
  have hM : ppProd l ≠ 0 := by
    unfold ppProd
    rw [Ne, List.prod_eq_zero_iff]
    simp only [List.mem_map, not_exists, not_and]
    intro qa hqa h0
    exact (hl qa hqa).ne_zero (pow_eq_zero_iff'.1 h0).1
  rw [← Nat.factorization_le_iff_dvd hn hM]
  intro q
  by_cases hq : q.Prime
  · by_cases hqn : q ∣ n
    · obtain ⟨a, ha⟩ := hsupp q hq hqn
      have h1 : n.factorization q ≤ a := by
        by_contra hlt
        exact hpart _ ha ((hq.pow_dvd_iff_le_factorization hn).2 (by simp; omega))
      have h2 : a ≤ (ppProd l).factorization q :=
        (hq.pow_dvd_iff_le_factorization hM).1 (pow_dvd_ppProd ha)
      exact h1.trans h2
    · rw [Nat.factorization_eq_zero_of_not_dvd hqn]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]; exact Nat.zero_le _

/-- An upper bound `|C_G(u)| < p q` for `u` of prime order `q ≠ p` already excludes a commuting
`z` of order `p` (e.g. Th: 13A with `|C| ≤ 39 < 13·19`). -/
theorem not_commute_of_card_lt [Finite G] {u z : G} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hz : orderOf z = p) (hu : orderOf u = q)
    (hlt : Nat.card (centralizer ({u} : Set G)) < p * q) : ¬ Commute u z := by
  intro hc
  have h1 : p ∣ Nat.card (centralizer ({u} : Set G)) :=
    hz ▸ orderOf_dvd_card_centralizer_of_commute hc
  have h2 : q ∣ Nat.card (centralizer ({u} : Set G)) :=
    hu ▸ orderOf_dvd_card_centralizer_of_commute (Commute.refl u)
  have h3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) h1 h2
  exact absurd (Nat.le_of_dvd Nat.card_pos h3) (by omega)

/-! ### All elements of order `p` have the same centraliser order -/

theorem card_centralizer_conj (x u : G) :
    Nat.card (centralizer ({x * u * x⁻¹} : Set G)) = Nat.card (centralizer ({u} : Set G)) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj x).toEquiv fun c => ?_)
  simp only [mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulAut.conj_apply]
  have e1 : x * c * x⁻¹ * (x * u * x⁻¹) = x * (c * u) * x⁻¹ := by group
  have e2 : x * u * x⁻¹ * (x * c * x⁻¹) = x * (u * c) * x⁻¹ := by group
  rw [e1, e2]
  constructor
  · intro h; rw [h]
  · intro h; simpa using h

/-- For `p ∥ |G|` all elements of order `p` have centralisers of the same order. -/
theorem card_centralizer_eq_of_orderOf_eq [Finite G] {p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card G) {z u : G} (hz : orderOf z = p) (hu : orderOf u = p) :
    Nat.card (centralizer ({u} : Set G)) = Nat.card (centralizer ({z} : Set G)) := by
  have hdvd : p ∣ Nat.card G := hz ▸ orderOf_dvd_natCard z
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq hp hdvd hnd hu hz
  rw [← card_centralizer_conj x u, ← centralizer_zpowers_eq, ← centralizer_zpowers_eq, hx]

/-- The prime support of `|C_G(z)|` from "no element of prime order `q ∤ M` commutes with `z`". -/
theorem supp_of_no_commute [Finite G] (z : G) (M : ℕ)
    (h : ∀ u : G, (orderOf u).Prime → Commute u z → orderOf u ∣ M) :
    ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set G)) → q ∣ M := by
  intro q hq hd
  obtain ⟨u, hu, hc⟩ := exists_prime_commute_of_dvd z hq hd
  exact hu ▸ h u (hu ▸ hq) hc

/-- `orderOf (k : ZMod p) = e` from a decidable test. -/
theorem orderOf_zmod_eq {p k e : ℕ} [NeZero p] (he : 0 < e) (h1 : k ^ e % p = 1 % p)
    (h2 : ∀ r ∈ e.primeFactors, k ^ (e / r) % p ≠ 1 % p) : orderOf (k : ZMod p) = e := by
  apply orderOf_eq_of_pow_and_pow_div_prime he
  · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']; exact h1
  · intro r hr hrd
    rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff']
    exact h2 r (Nat.mem_primeFactors.2 ⟨hr, hrd, he.ne'⟩)

/-- `card_centralizer_le_of_arith` with `c = p`, in the "no commuting element" form: then
`|C_G(z)| = p`. -/
theorem card_centralizer_eq_of_arith [Finite G] {z : G} {p N e0 : ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hG : Nat.card G = N) (hnd : ¬ p ^ 2 ∣ N) {x : G} {k : ℕ}
    (hx : x * z * x⁻¹ = z ^ k) (he0 : e0 ∣ orderOf (k : ZMod p)) (l : List (ℕ × ℕ))
    (hl : ∀ qa ∈ l, qa.1.Prime) (hM : ppProd l ∣ N) (hcop : Nat.Coprime (ppProd l) (N / ppProd l))
    (hcomm : ∀ u : G, (orderOf u).Prime → Commute u z → orderOf u ∣ ppProd l)
    (hok : arithOK N p e0 p l = true) :
    Nat.card (centralizer ({z} : Set G)) = p := by
  apply le_antisymm
    (card_centralizer_le_of_arith hp hz hG hnd hx he0 l hl hM hcop
      (supp_of_no_commute z _ hcomm) hok)
  exact Nat.le_of_dvd Nat.card_pos (hz ▸ orderOf_dvd_card_centralizer_of_commute (Commute.refl z))

end CFSG.LeanEval.Ore.Cyclic
