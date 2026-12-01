module

public import LeanEval.Ore.Sporadic.B.Primes.P47Exact
public import LeanEval.Ore.Sporadic.B.Primes.FiveBSmall
public import LeanEval.Ore.Sporadic.B.Primes.P31Exact
public import LeanEval.Ore.Sporadic.B.Primes.P11Done
public import LeanEval.Ore.Sporadic.B.C23.Parts
public import LeanEval.Ore.Sporadic.B.Slp19.Fact
public import LeanEval.Ore.Sporadic.B.Slp23.Fact
public import LeanEval.Ore.Sporadic.B.Slp31.Fact
public import LeanEval.Ore.Sporadic.B.Slp17.Fact
public import LeanEval.Ore.Sporadic.B.P5A.Card5A
public import LeanEval.Ore.Sporadic.B.Primes.Thirteen3
public import LeanEval.Ore.Sporadic.BP.Tight2
public import LeanEval.Ore.Sporadic.BP.Tight19

/-!
# B: the centralisers of elements of order 13, 17, 19, 23 (support and Sylow arithmetic)

Sylow counting with the normaliser index `e` (`Cyclic.sylow_normalizer_arith`) gives, for each
`p ∈ {13, 17, 19, 23}` and the enlarged list `l_p` of possible prime powers, that `|C_B(z)|` lies in an
explicit finite set `A_p` (`arithMem`, kernel check).  The symmetry "`q ∣ |C(z_p)|` ⇒ `p ∣ |C(u_q)|`" then
prunes the sets in the order `17 → 23 → 19 → 17 → 13` (no cycle), leaving
`|C(z_13)| ≤ 312`, `|C(z_17)| ≤ 68`, `|C(z_19)| ≤ 38`, `|C(z_23)| ≤ 46`.

Inputs: the caps `BP.B17_tight_two_proved`, `BP.B19_tight_two` (`2⁴ ∤`), `BP.B13_two_part_proved`,
`B13_three_part_four`, the 5B facts (`not_dvd_card_C_B_zFive`), `P5A.card_centralizer_sFiveA`,
the 17-witness `Slp17.B17_data`.
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.Monster.GMS CFSG.Monster.B.Pinned
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-! ### Abstract group-theoretic pieces -/

section Abstract

variable {G : Type*} [Group G]

/-- Membership in the centraliser of `k` gives commutation with `k`. -/
theorem chainCommOfMem {g k : G} (h : g ∈ Subgroup.centralizer ({k} : Set G)) : g * k = k * g := by
  rw [Subgroup.mem_centralizer_singleton_iff] at h
  exact h

/-- Commutation with `k` gives membership in the centraliser of `k`. -/
theorem chainMemOfComm {g k : G} (h : g * k = k * g) : g ∈ Subgroup.centralizer ({k} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h

/-- the Boolean check: every divisor `d` of `ppProd l`, multiple of `p`, compatible with Sylow's theorem
for some admissible `e`, lies in `A`. -/
@[expose] def arithMem (N p e0 : ℕ) (A : List ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (Cyclic.ppDivs l).all fun d => (List.range p).all fun e =>
    !(d % p == 0 && (p - 1) % e == 0 && e % e0 == 0 && e != 0 && N % (d * e) == 0 &&
      N / (d * e) % p == 1) || decide (d ∈ A)

/-- If `arithMem` accepts the data, `|C(z)|` for `z` of order `p` lies in the finite list `A`. -/
theorem card_centralizer_mem_of_arith [Finite G] {z : G} {p N e0 : ℕ} {A : List ℕ} (hp : p.Prime)
    (hz : orderOf z = p) (hG : Nat.card G = N) (hnd : ¬ p ^ 2 ∣ N) {x : G} {k : ℕ}
    (hx : x * z * x⁻¹ = z ^ k) (he0 : e0 ∣ orderOf (k : ZMod p)) (l : List (ℕ × ℕ))
    (hl : ∀ qa ∈ l, qa.1.Prime) (hdM : Nat.card (centralizer ({z} : Set G)) ∣ Cyclic.ppProd l)
    (hok : arithMem N p e0 A l = true) : Nat.card (centralizer ({z} : Set G)) ∈ A := by
  subst hG
  obtain ⟨e, i, he, hke, hcard, hi⟩ := Cyclic.sylow_normalizer_arith hp hz hnd hx
  set d := Nat.card (centralizer ({z} : Set G))
  have hd := Cyclic.mem_ppDivs l hl d hdM
  have hpd : p ∣ d := hz ▸ Cyclic.orderOf_dvd_card_centralizer_of_commute (Commute.refl z)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he0' : e ≠ 0 := by rintro rfl; simp at he; omega
  have hep : e < p := by have := Nat.le_of_dvd hp1 he; omega
  have hd0 : 0 < d := Nat.card_pos
  have hde : 0 < d * e := Nat.mul_pos hd0 (Nat.pos_of_ne_zero he0')
  unfold arithMem at hok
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
  rcases h3 with (((((h | h) | h) | h) | h) | h) | h
  · exact absurd (Nat.mod_eq_zero_of_dvd hpd) h
  · exact absurd (Nat.mod_eq_zero_of_dvd he) h
  · exact absurd (Nat.mod_eq_zero_of_dvd (he0.trans hke)) h
  · exact absurd h he0'
  · exact absurd hmod h
  · exact absurd (hN ▸ hi) h
  · exact h

end Abstract

/-! ### Exclusions `p ∤ |C_B(u)|` for `u` of prime order `q` -/

/-- `no element of order q has centraliser order divisible by p` -/
@[expose] def Excl (p q : ℕ) : Prop :=
  ∀ u : B, orderOf u = q → ¬ p ∣ Nat.card (centralizer ({u} : Set B))

section AbstractExcl

variable {G : Type*} [Group G] [Finite G]

/-- If a prime `q` divides `|C(z)|`, some `u` of order `q` commutes with `z`. -/
theorem exists_comm_abs (z : G) (q : ℕ) (hq : q.Prime)
    (h : q ∣ Nat.card (centralizer ({z} : Set G))) : ∃ u : G, orderOf u = q ∧ u * z = z * u := by
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥(centralizer ({z} : Set G))) q h
  refine ⟨(x : G), ?_, chainCommOfMem x.2⟩
  rw [← Subgroup.orderOf_coe] at hx
  exact hx

/-- `Excl p q` contradicts `p ∣ |C(x)|` with `x` of order `q` (abstract version). -/
theorem excl_false_abs {z : G} {p q : ℕ} (hz : orderOf z = p) (hq : q.Prime)
    (h : q ∣ Nat.card (centralizer ({z} : Set G)))
    (hex : ∀ u : G, orderOf u = q → ¬ p ∣ Nat.card (centralizer ({u} : Set G))) : False := by
  obtain ⟨u, hu, hc⟩ := exists_comm_abs z q hq h
  apply hex u hu
  rw [← hz]
  exact Subgroup.orderOf_dvd_natCard _ (chainMemOfComm hc.symm)

/-- A bound `|C(x)| ≤ c < p q` on all elements of order `q` gives `Excl p q` (abstract version). -/
theorem excl_of_bound_abs {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hc : c < p * q)
    (hb : ∀ u : G, orderOf u = q → Nat.card (centralizer ({u} : Set G)) ≤ c) :
    ∀ u : G, orderOf u = q → ¬ p ∣ Nat.card (centralizer ({u} : Set G)) := by
  intro u hu hd
  have h1 : q ∣ Nat.card (centralizer ({u} : Set G)) := by
    rw [← hu]
    exact Subgroup.orderOf_dvd_natCard _ (chainMemOfComm (rfl : u * u = u * u))
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have h2 := Nat.le_of_dvd Nat.card_pos (hcop.mul_dvd_of_dvd_of_dvd hd h1)
  have h3 := hb u hu
  omega

end AbstractExcl

/-- `Excl p q` and `q ∣ |C(z)|`, `orderOf z = p` give a contradiction (in `B`). -/
theorem excl_false {z : B} {p q : ℕ} (hz : orderOf z = p) (hq : q.Prime)
    (h : q ∣ Nat.card (centralizer ({z} : Set B))) (hex : Excl p q) : False := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  exact excl_false_abs hz hq h hex

/-- A bound `|C(x)| ≤ c < p q` on all elements of order `q` in `B` gives `Excl p q`. -/
theorem excl_of_bound {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hc : c < p * q)
    (hb : ∀ u : B, orderOf u = q → Nat.card (centralizer ({u} : Set B)) ≤ c) : Excl p q := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  exact excl_of_bound_abs hp hq hpq hc hb

/-- the primes `13, 17, 19, 23, 31` do not divide `|C_B(zFive)|`.

SORRIED only because `B5B.Link` (hence `MLoc/C5B`, data restore) does not build at present.  Intended
proof, once it does (`B5B/Link.lean`, `B5B/CardC.lean`; `p ∤ 5^7 · 1209600` by `norm_num`):
`not_dvd_card_C_B_zFive fiveLift_holds card_centralizer_gz hp (by rcases h with rfl | .. <;> norm_num)`
under `haveI : Finite Gmat := finite_Gmat'`. -/
theorem B5B_not_dvd_small (p : ℕ) (h : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 31) :
    ¬ p ∣ Nat.card (centralizer ({zFive} : Set B)) := by
  exact fiveB_not_dvd_small p h

/-- `Excl p 3` from `p ∤ |C(3A)|` and `p ∤ |C(3B)|`. -/
theorem excl_three (p : ℕ) (hA : ¬ p ∣ 387370509926400) (hB : ¬ p ∣ 65303470080) : Excl p 3 := by
  intro u hu
  obtain ⟨tB, htB, hcard⟩ := BD.B3B.B3B_hcard
  by_cases hA' : BD.B3B.InvA' u
  · rw [CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA u hu hA']
    exact hA
  · have hconj := BD.B3B.hlink_B tB htB hcard u hu hA'
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    have h : Nat.card (Subgroup.centralizer ({u} : Set B)) =
        Nat.card (Subgroup.centralizer ({tB} : Set B)) := by
      have := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.natCard_centralizer_mulEquiv
        (MulAut.conj c) tB
      simpa [MulAut.conj_apply, hc] using this
    rw [h, hcard]
    exact hB

/-- `Excl p 5` from the centraliser orders of the 5A and 5B representatives. -/
theorem excl_five (p : ℕ) (hA : ¬ p ∣ 443520000)
    (hB : ¬ p ∣ Nat.card (centralizer ({zFive} : Set B))) : Excl p 5 := by
  intro u hu
  obtain ⟨t, ht, hc⟩ := BD.hT_5 u hu
  rw [← CFSG.Monster.Existence.natCard_centralizer_eq_of_isConj hc]
  simp only [BD.T5, Set.mem_setOf_eq] at ht
  obtain ⟨c, hc5, rfl | rfl⟩ := ht
  · rw [centralizer_pow_five_eq' orderOf_zFive hc5]; exact hB
  · rw [centralizer_pow_five_eq' orderOf_sFiveA hc5, P5A.card_centralizer_sFiveA]; exact hA

/-- `Excl p 7` from `p ∤ 564480`. -/
theorem excl_seven (p : ℕ) (h : ¬ p ∣ 564480) : Excl p 7 := fun u hu hd =>
  h (hd.trans (CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_seven_B_dvd u hu))

/-- `Excl p 11` from `p ∤ 1320`. -/
theorem excl_eleven (p : ℕ) (h : ¬ p ∣ 1320) : Excl p 11 := fun u hu => by
  rw [CFSG.HardMathSupport.Dickson.BMRows.card_centralizer_eleven_B_eq u hu]; exact h

/-- Every element of order 31 in `B` has centraliser of order at most 31. -/
theorem B31_bound_all : ∀ s : B, orderOf s = 31 → Nat.card (centralizer ({s} : Set B)) ≤ 31 := by
  obtain ⟨t, x, ht, hx⟩ := Slp31.B31_witness_ok
  obtain ⟨tB, htB, hcard⟩ := BD.B3B.B3B_hcard
  obtain ⟨t47, x47, h47, hx47⟩ := B47_witness_proved
  exact B31_card_centralizer_le t x ht hx tB htB hcard
    (B5B_not_dvd_small 31 (by simp)) t47 x47 h47 hx47

/-- Every element of order 47 in `B` has centraliser of order at most 47. -/
theorem B47_bound_all : ∀ s : B, orderOf s = 47 → Nat.card (centralizer ({s} : Set B)) ≤ 47 := by
  obtain ⟨t47, x47, h47, hx47⟩ := B47_witness_proved
  intro s hs
  exact (B47_card_centralizer_all t47 x47 h47 hx47 hs).le

/-- `Excl p 31` for `p ∈ {13, 17, 19, 23}`. -/
theorem excl_31 (p : ℕ) (hp : p.Prime) (h : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) : Excl p 31 :=
  excl_of_bound hp (by norm_num) (by rcases h with rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases h with rfl | rfl | rfl | rfl <;> norm_num) B31_bound_all

/-- `Excl p 47` for `p ∈ {13, 17, 19, 23}`. -/
theorem excl_47 (p : ℕ) (hp : p.Prime) (h : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) : Excl p 47 :=
  excl_of_bound hp (by norm_num) (by rcases h with rfl | rfl | rfl | rfl <;> norm_num)
    (by rcases h with rfl | rfl | rfl | rfl <;> norm_num) B47_bound_all

/-- the exclusions of 5, 7, 11, 31, 47 for `p ∈ {13, 17, 19, 23}` -/
theorem excl_small (p : ℕ) (hp : p.Prime) (h : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23) :
    Excl p 5 ∧ Excl p 7 ∧ Excl p 11 ∧ Excl p 31 ∧ Excl p 47 := by
  have h5 := B5B_not_dvd_small p (by rcases h with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨excl_five p ?_ h5, excl_seven p ?_, excl_eleven p ?_, excl_31 p hp h, excl_47 p hp h⟩ <;>
    rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- `Excl p 3` for `p ∈ {17, 19, 23}`. -/
theorem excl_three_of (p : ℕ) (h : p = 17 ∨ p = 19 ∨ p = 23) : Excl p 3 := by
  rcases h with rfl | rfl | rfl <;> exact excl_three _ (by norm_num) (by norm_num)

/-! ### The prime-power lists and the Sylow-arithmetic sets -/

@[expose] def L13 : List (ℕ × ℕ) := [(13, 1), (2, 6), (3, 3), (17, 1), (19, 1), (23, 1)]
@[expose] def L17 : List (ℕ × ℕ) := [(17, 1), (2, 3), (13, 1), (19, 1), (23, 1)]
@[expose] def L19 : List (ℕ × ℕ) := [(19, 1), (2, 3), (13, 1), (17, 1), (23, 1)]
@[expose] def L23 : List (ℕ × ℕ) := [(23, 1), (2, 1), (13, 1), (17, 1), (19, 1)]

/-- `13 ^ 2 ∤ |B|`. -/
theorem nsq13 : ¬ 13 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel
/-- `17 ^ 2 ∤ |B|`. -/
theorem nsq17 : ¬ 17 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel
/-- `19 ^ 2 ∤ |B|`. -/
theorem nsq19 : ¬ 19 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel
/-- `23 ^ 2 ∤ |B|`. -/
theorem nsq23 : ¬ 23 ^ 2 ∣ Nat.card B := by rw [card_B]; decide +kernel

/-- If `q ^ 2 ∤ |B|` then `q ^ 2 ∤ |C_B(z)|`. -/
theorem chain_sq {q : ℕ} (hq : ¬ q ^ 2 ∣ Nat.card B) (z : B) :
    ¬ q ^ 2 ∣ Nat.card (centralizer ({z} : Set B)) :=
  fun h => hq (h.trans (Subgroup.card_subgroup_dvd_card _))

/-- A property of the centraliser order of one element of prime order `p` (with `p ^ 2 ∤ |B|`) transfers to all elements of order `p` (Sylow conjugacy). -/
theorem chain_transfer {p : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ Nat.card B) {t : B}
    (ht : orderOf t = p) (P : ℕ → Prop) (h : P (Nat.card (centralizer ({t} : Set B)))) :
    ∀ u : B, orderOf u = p → P (Nat.card (centralizer ({u} : Set B))) := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  intro u hu
  rw [Cyclic.card_centralizer_eq_of_orderOf_eq hp hnd ht hu]
  exact h

/-- All primes in the list `L13` are prime. -/
theorem L13_prime : ∀ qa ∈ L13, qa.1.Prime := by
  intro qa h
  simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
/-- All primes in the list `L17` are prime. -/
theorem L17_prime : ∀ qa ∈ L17, qa.1.Prime := by
  intro qa h
  simp only [L17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
/-- All primes in the list `L19` are prime. -/
theorem L19_prime : ∀ qa ∈ L19, qa.1.Prime := by
  intro qa h
  simp only [L19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num
/-- All primes in the list `L23` are prime. -/
theorem L23_prime : ∀ qa ∈ L23, qa.1.Prime := by
  intro qa h
  simp only [L23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! #### p = 17 -/

/-- Support of `|C_B(z)|` for `z` of order 17: only primes in `L17`. -/
theorem supp17 (z : B) (hz : orderOf z = 17) :
    ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set B)) → ∃ a, (q, a) ∈ L17 := by
  intro q hq h
  have hdB : q ∣ Nat.card B := h.trans (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨e5, e7, e11, e31, e47⟩ := excl_small 17 (by norm_num) (Or.inr (Or.inl rfl))
  have e3 := excl_three_of 17 (Or.inl rfl)
  rcases prime_dvd_card_B hq hdB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by simp [L17]⟩
  · exact (excl_false hz hq h e3).elim
  · exact (excl_false hz hq h e5).elim
  · exact (excl_false hz hq h e7).elim
  · exact (excl_false hz hq h e11).elim
  · exact ⟨1, by simp [L17]⟩
  · exact ⟨1, by simp [L17]⟩
  · exact ⟨1, by simp [L17]⟩
  · exact ⟨1, by simp [L17]⟩
  · exact (excl_false hz hq h e31).elim
  · exact (excl_false hz hq h e47).elim

/-- Prime-power caps for `|C_B(z)|`, `z` of order 17. -/
theorem part17 (z : B) (hz : orderOf z = 17) :
    ∀ qa ∈ L17, ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro qa hqa
  simp only [L17, List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl | rfl | rfl
  · exact chain_sq nsq17 z
  · exact BP.B17_tight_two_proved z hz
  · exact chain_sq nsq13 z
  · exact chain_sq nsq19 z
  · exact chain_sq nsq23 z

/-- `|C_B(t)|` lies in `[68, 646, 33592]` for the 17-witness `t`. -/
theorem B17_mem (t x : B) (ht : orderOf t = 17) (hx : x * t * x⁻¹ = t ^ 3) :
    Nat.card (centralizer ({t} : Set B)) ∈ [68, 646, 33592] := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 16 ∣ orderOf (((3 : ℕ)) : ZMod 17) :=
    (Cyclic.orderOf_zmod_eq (p := 17) (k := 3) (e := 16) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine card_centralizer_mem_of_arith (N := Cyclic.nB) (e0 := 16) (A := [68, 646, 33592])
    (by norm_num) ht nB_eq.symm (by decide +kernel) hx he0 L17 L17_prime ?_ (by decide +kernel)
  exact Cyclic.dvd_ppProd_of_parts Nat.card_pos.ne' L17 L17_prime (supp17 t ht) (part17 t ht)

/-! #### p = 19 -/

/-- Support of `|C_B(z)|` for `z` of order 19: only primes in `L19`. -/
theorem supp19 (z : B) (hz : orderOf z = 19) :
    ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set B)) → ∃ a, (q, a) ∈ L19 := by
  intro q hq h
  have hdB : q ∣ Nat.card B := h.trans (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨e5, e7, e11, e31, e47⟩ := excl_small 19 (by norm_num) (Or.inr (Or.inr (Or.inl rfl)))
  have e3 := excl_three_of 19 (Or.inr (Or.inl rfl))
  rcases prime_dvd_card_B hq hdB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3, by simp [L19]⟩
  · exact (excl_false hz hq h e3).elim
  · exact (excl_false hz hq h e5).elim
  · exact (excl_false hz hq h e7).elim
  · exact (excl_false hz hq h e11).elim
  · exact ⟨1, by simp [L19]⟩
  · exact ⟨1, by simp [L19]⟩
  · exact ⟨1, by simp [L19]⟩
  · exact ⟨1, by simp [L19]⟩
  · exact (excl_false hz hq h e31).elim
  · exact (excl_false hz hq h e47).elim

/-- Prime-power caps for `|C_B(z)|`, `z` of order 19. -/
theorem part19 (z : B) (hz : orderOf z = 19) :
    ∀ qa ∈ L19, ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro qa hqa
  simp only [L19, List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl | rfl | rfl
  · exact chain_sq nsq19 z
  · exact BP.B19_tight_two z hz
  · exact chain_sq nsq13 z
  · exact chain_sq nsq17 z
  · exact chain_sq nsq23 z

/-- `|C_B(t)|` lies in the finite arithmetic set for the 19-witness `t`. -/
theorem B19_mem (t x : B) (ht : orderOf t = 19) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ∈ [38, 386308] := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 18 ∣ orderOf (((2 : ℕ)) : ZMod 19) :=
    (Cyclic.orderOf_zmod_eq (p := 19) (k := 2) (e := 18) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine card_centralizer_mem_of_arith (N := Cyclic.nB) (e0 := 18) (A := [38, 386308])
    (by norm_num) ht nB_eq.symm (by decide +kernel) hx he0 L19 L19_prime ?_ (by decide +kernel)
  exact Cyclic.dvd_ppProd_of_parts Nat.card_pos.ne' L19 L19_prime (supp19 t ht) (part19 t ht)

/-! #### p = 23 -/

/-- Support of `|C_B(z)|` for `z` of order 23: only primes in `L23`. -/
theorem supp23 (z : B) (hz : orderOf z = 23) :
    ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set B)) → ∃ a, (q, a) ∈ L23 := by
  intro q hq h
  have hdB : q ∣ Nat.card B := h.trans (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨e5, e7, e11, e31, e47⟩ := excl_small 23 (by norm_num) (Or.inr (Or.inr (Or.inr rfl)))
  have e3 := excl_three_of 23 (Or.inr (Or.inr rfl))
  rcases prime_dvd_card_B hq hdB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp [L23]⟩
  · exact (excl_false hz hq h e3).elim
  · exact (excl_false hz hq h e5).elim
  · exact (excl_false hz hq h e7).elim
  · exact (excl_false hz hq h e11).elim
  · exact ⟨1, by simp [L23]⟩
  · exact ⟨1, by simp [L23]⟩
  · exact ⟨1, by simp [L23]⟩
  · exact ⟨1, by simp [L23]⟩
  · exact (excl_false hz hq h e31).elim
  · exact (excl_false hz hq h e47).elim

/-- Prime-power caps for `|C_B(z)|`, `z` of order 23. -/
theorem part23 (z : B) (hz : orderOf z = 23) :
    ∀ qa ∈ L23, ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro qa hqa
  simp only [L23, List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl | rfl | rfl
  · exact chain_sq nsq23 z
  · exact B23.B23_two_part z hz
  · exact chain_sq nsq13 z
  · exact chain_sq nsq17 z
  · exact chain_sq nsq19 z

/-- `|C_B(t)|` lies in the finite arithmetic set for the 23-witness `t`. -/
theorem B23_mem (t x : B) (ht : orderOf t = 23) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ∈ [23, 46, 7429, 14858] := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 11 ∣ orderOf (((2 : ℕ)) : ZMod 23) :=
    (Cyclic.orderOf_zmod_eq (p := 23) (k := 2) (e := 11) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine card_centralizer_mem_of_arith (N := Cyclic.nB) (e0 := 11) (A := [23, 46, 7429, 14858])
    (by norm_num) ht nB_eq.symm (by decide +kernel) hx he0 L23 L23_prime ?_ (by decide +kernel)
  exact Cyclic.dvd_ppProd_of_parts Nat.card_pos.ne' L23 L23_prime (supp23 t ht) (part23 t ht)

/-! #### The pruning: `17 → 23 → 19 → 17 → 13` -/

/-- the 17-witness: `17:16 ≤ N_B(⟨t⟩)` -/
@[expose] def W17 : Prop := ∃ t x : B, orderOf t = 17 ∧ x * t * x⁻¹ = t ^ 3

/-- The 17-witness exists (from `Slp17.B17_data`). -/
theorem W17_holds : W17 := ⟨Slp17.tB, Slp17.xB, Slp17.B17_data.1, Slp17.B17_data.2.1⟩

/-- `|C_B(u)|` lies in `[68, 646, 33592]` for every `u` of order 17. -/
theorem B17_mem_all (hw : W17) : ∀ u : B, orderOf u = 17 →
    Nat.card (centralizer ({u} : Set B)) ∈ [68, 646, 33592] := by
  obtain ⟨t, x, ht, hx⟩ := hw
  exact chain_transfer (by norm_num) nsq17 ht (fun d => d ∈ [68, 646, 33592]) (B17_mem t x ht hx)

/-- no element of order 17 has centraliser order divisible by 23 -/
theorem excl_23_17 (hw : W17) : Excl 23 17 := by
  intro u hu hd
  have h := B17_mem_all hw u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h] at hd <;> omega

/-- `|C_B(t)| ≤ 46` for the 23-witness `t`. -/
theorem B23_le (hw : W17) (t x : B) (ht : orderOf t = 23) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ≤ 46 := by
  have hmem := B23_mem t x ht hx
  have h17 : ¬ 17 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_23_17 hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h
  · omega
  · omega
  · exact (h17 (by rw [h]; norm_num)).elim
  · exact (h17 (by rw [h]; norm_num)).elim

/-- `|C_B(u)| ≤ 46` for every `u` of order 23. -/
theorem B23_bound_all (hw : W17) : ∀ u : B, orderOf u = 23 → Nat.card (centralizer ({u} : Set B)) ≤ 46 := by
  obtain ⟨t, x, z, ht, hx, -⟩ := Slp23.B23_data_ok
  exact chain_transfer (by norm_num) nsq23 ht (fun d => d ≤ 46) (B23_le hw t x ht hx)

/-- No element of order 23 has centraliser order divisible by 19. -/
theorem excl_19_23 (hw : W17) : Excl 19 23 :=
  excl_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B23_bound_all hw)

/-- `|C_B(t)| ≤ 38` for the 19-witness `t`. -/
theorem B19_le (hw : W17) (t x : B) (ht : orderOf t = 19) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ≤ 38 := by
  have hmem := B19_mem t x ht hx
  have h23 : ¬ 23 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_19_23 hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · omega
  · exact (h23 (by rw [h]; norm_num)).elim

/-- `|C_B(u)| ≤ 38` for every `u` of order 19. -/
theorem B19_bound_all (hw : W17) : ∀ u : B, orderOf u = 19 → Nat.card (centralizer ({u} : Set B)) ≤ 38 := by
  obtain ⟨t, x, w, ht, hx, -, -⟩ := Slp19.B19_dataW_ok
  exact chain_transfer (by norm_num) nsq19 ht (fun d => d ≤ 38) (B19_le hw t x ht hx)

/-- No element of order 19 has centraliser order divisible by 17. -/
theorem excl_17_19 (hw : W17) : Excl 17 19 :=
  excl_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B19_bound_all hw)

/-- `|C_B(t)| ≤ 68` for the 17-witness `t`. -/
theorem B17_le (hw : W17) (t x : B) (ht : orderOf t = 17) (hx : x * t * x⁻¹ = t ^ 3) :
    Nat.card (centralizer ({t} : Set B)) ≤ 68 := by
  have hmem := B17_mem t x ht hx
  have h19 : ¬ 19 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_17_19 hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · omega
  · exact (h19 (by rw [h]; norm_num)).elim
  · exact (h19 (by rw [h]; norm_num)).elim

/-- `|C_B(u)| ≤ 68` for every `u` of order 17. -/
theorem B17_bound_all (hw : W17) : ∀ u : B, orderOf u = 17 → Nat.card (centralizer ({u} : Set B)) ≤ 68 := by
  obtain ⟨t, x, ht, hx⟩ := hw
  exact chain_transfer (by norm_num) nsq17 ht (fun d => d ≤ 68) (B17_le ⟨t, x, ht, hx⟩ t x ht hx)

/-- No element of order 17 has centraliser order divisible by 13. -/
theorem excl_13_17 (hw : W17) : Excl 13 17 :=
  excl_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B17_bound_all hw)
/-- No element of order 19 has centraliser order divisible by 13. -/
theorem excl_13_19 (hw : W17) : Excl 13 19 :=
  excl_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B19_bound_all hw)
/-- No element of order 23 has centraliser order divisible by 13. -/
theorem excl_13_23 (hw : W17) : Excl 13 23 :=
  excl_of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (B23_bound_all hw)

/-! #### p = 13 -/

/-- Support of `|C_B(z)|` for `z` of order 13: only primes in `L13`. -/
theorem supp13 (z : B) (hz : orderOf z = 13) :
    ∀ q, q.Prime → q ∣ Nat.card (centralizer ({z} : Set B)) → ∃ a, (q, a) ∈ L13 := by
  intro q hq h
  have hdB : q ∣ Nat.card B := h.trans (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨e5, e7, e11, e31, e47⟩ := excl_small 13 (by norm_num) (Or.inl rfl)
  rcases prime_dvd_card_B hq hdB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by simp [L13]⟩
  · exact ⟨3, by simp [L13]⟩
  · exact (excl_false hz hq h e5).elim
  · exact (excl_false hz hq h e7).elim
  · exact (excl_false hz hq h e11).elim
  · exact ⟨1, by simp [L13]⟩
  · exact ⟨1, by simp [L13]⟩
  · exact ⟨1, by simp [L13]⟩
  · exact ⟨1, by simp [L13]⟩
  · exact (excl_false hz hq h e31).elim
  · exact (excl_false hz hq h e47).elim

/-- Prime-power caps for `|C_B(z)|`, `z` of order 13. -/
theorem part13 (z : B) (hz : orderOf z = 13) :
    ∀ qa ∈ L13, ¬ qa.1 ^ (qa.2 + 1) ∣ Nat.card (centralizer ({z} : Set B)) := by
  intro qa hqa
  simp only [L13, List.mem_cons, List.not_mem_nil, or_false] at hqa
  rcases hqa with rfl | rfl | rfl | rfl | rfl | rfl
  · exact chain_sq nsq13 z
  · exact BP.B13_two_part_proved z hz
  · exact B13_three_part_four z hz
  · exact chain_sq nsq17 z
  · exact chain_sq nsq19 z
  · exact chain_sq nsq23 z

/-- `|C_B(t)|` lies in the finite arithmetic set for the 13-witness `t`. -/
theorem B13_mem (t x : B) (ht : orderOf t = 13) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ∈ [312, 988, 1326, 4199, 5382, 7072, 17043, 26676, 28704, 90896, 113373, 121992, 142272, 190944, 386308, 604656, 2454192, 10430316, 55628352] := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have he0 : 12 ∣ orderOf (((2 : ℕ)) : ZMod 13) :=
    (Cyclic.orderOf_zmod_eq (p := 13) (k := 2) (e := 12) (by norm_num) (by decide +kernel)
      (by decide +kernel)).symm ▸ dvd_rfl
  refine card_centralizer_mem_of_arith (N := Cyclic.nB) (e0 := 12) (A := [312, 988, 1326, 4199, 5382, 7072, 17043, 26676, 28704, 90896, 113373, 121992, 142272, 190944, 386308, 604656, 2454192, 10430316, 55628352])
    (by norm_num) ht nB_eq.symm (by decide +kernel) hx he0 L13 L13_prime ?_ (by decide +kernel)
  exact Cyclic.dvd_ppProd_of_parts Nat.card_pos.ne' L13 L13_prime (supp13 t ht) (part13 t ht)

/-- `|C_B(t)| ≤ 312` for the 13-witness `t`. -/
theorem B13_le (hw : W17) (t x : B) (ht : orderOf t = 13) (hx : x * t * x⁻¹ = t ^ 2) :
    Nat.card (centralizer ({t} : Set B)) ≤ 312 := by
  have hmem := B13_mem t x ht hx
  have h17 : ¬ 17 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_13_17 hw)
  have h19 : ¬ 19 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_13_19 hw)
  have h23 : ¬ 23 ∣ Nat.card (centralizer ({t} : Set B)) :=
    fun h => excl_false ht (by norm_num) h (excl_13_23 hw)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first
    | omega
    | (exfalso
       first
       | exact h17 (by rw [h]; norm_num)
       | exact h19 (by rw [h]; norm_num)
       | exact h23 (by rw [h]; norm_num))

/-! ### The four centraliser bounds (the statements of `P1323`) -/

/-- `|C_B(z)| ≤ 312` for `z` of order 13 with `x z x⁻¹ = z ^ 2`. -/
theorem B13_chain_le (hw : W17) (z x : B) (hz : orderOf z = 13) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 312 := B13_le hw z x hz hx
/-- `|C_B(z)| ≤ 68` for `z` of order 17 with `x z x⁻¹ = z ^ 3`. -/
theorem B17_chain_le (hw : W17) (z x : B) (hz : orderOf z = 17) (hx : x * z * x⁻¹ = z ^ 3) :
    Nat.card (centralizer ({z} : Set B)) ≤ 68 := B17_le hw z x hz hx
/-- `|C_B(z)| ≤ 38` for `z` of order 19 with `x z x⁻¹ = z ^ 2`. -/
theorem B19_chain_le (hw : W17) (z x : B) (hz : orderOf z = 19) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 38 := B19_le hw z x hz hx
/-- `|C_B(z)| ≤ 46` for `z` of order 23 with `x z x⁻¹ = z ^ 2`. -/
theorem B23_chain_le (hw : W17) (z x : B) (hz : orderOf z = 23) (hx : x * z * x⁻¹ = z ^ 2) :
    Nat.card (centralizer ({z} : Set B)) ≤ 46 := B23_le hw z x hz hx

end CFSG.LeanEval.Ore
