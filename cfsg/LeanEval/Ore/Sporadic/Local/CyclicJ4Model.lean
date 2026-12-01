module

public import LeanEval.Ore.Sporadic.Local.CyclicJ4
public import LeanEval.Ore.Sporadic.Local.CyclicJ4Fix
public import CFSG.Sporadic.J4
public import CFSG.Sporadic.J4.Simple
public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4Cent
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4ThreeClass
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4CentCEQuasisimple
public import CFSG.Sporadic.J4.QT2LocX0Main
public import Certificates.Kernel.J4Count.Fix5
public import CFSG.Sporadic.Mathieu.M22
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# J4 (corpus model `CFSG.Sporadic.J4.J`): big-prime centralisers, primes 2, 3, 5 discharged

`j4_big_centralizers` instantiated in the corpus model. The exclusion of the primes 2, 3, 5 comes
from the corpus:
* 2: `SimsSporJ4.no_inv_commute` (|C(2A)|, |C(2B)| have no big prime);
* 3: `exists_conj_cE_of_orderThree` and |C(cE)| = 6·|M22| = 2661120 (`centralizer_cE_quasisimple`);
* 5: `C(fiveElt) = X0Sub`, |X0Sub| = 6720 (`centralizer_fiveElt_eq'`, `card_X0Sub_J4`); since
  5 ∥ |J4|, every 5-element has the same centraliser order.
Remaining hypotheses: the prime 11 (`h11`) and the four normaliser witnesses.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.J4Model

open Subgroup CFSG.Sporadic.J4

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem card_centralizer_cE :
    Nat.card (centralizer ({CFSG.Quasithin.J4M2.cE} : Set J)) = 2661120 := by
  obtain ⟨-, hz, ⟨hm⟩⟩ := CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.centralizer_cE_quasisimple
    CFSG.Sporadic.J4.j4Facts
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center ↥(Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J)))
  rw [Nat.card_congr hm.toEquiv, CFSG.Sporadic.Mathieu.card_M22, hz] at h
  omega

theorem j4_big_centralizers_J_of_h11
    (h11 : ∀ u z : J, (orderOf z = 29 ∨ orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 43) →
      orderOf u = 11 → ¬ Commute u z)
    {z29 x29 z31 x31 z37 x37 z43 x43 : J} {k29 k31 k37 k43 : ℕ}
    (h29 : orderOf z29 = 29) (hx29 : x29 * z29 * x29⁻¹ = z29 ^ k29)
    (hk29 : 28 ∣ orderOf (k29 : ZMod 29))
    (h31 : orderOf z31 = 31) (hx31 : x31 * z31 * x31⁻¹ = z31 ^ k31)
    (hk31 : 10 ∣ orderOf (k31 : ZMod 31))
    (h37 : orderOf z37 = 37) (hx37 : x37 * z37 * x37⁻¹ = z37 ^ k37)
    (hk37 : 12 ∣ orderOf (k37 : ZMod 37))
    (h43 : orderOf z43 = 43) (hx43 : x43 * z43 * x43⁻¹ = z43 ^ k43)
    (hk43 : 14 ∣ orderOf (k43 : ZMod 43)) :
    ∀ u : J, (orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43) →
      Nat.card (centralizer ({u} : Set J)) = orderOf u := by
  have hG : Nat.card J = nJ4 := card_J CFSG.Sporadic.J4.j4Facts
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  refine j4_big_centralizers hG ?_ h29 hx29 hk29 h31 hx31 hk31 h37 hx37 hk37 h43 hx43 hk43
  intro u z hz hu h7 h23 h29' h31' h37' h43' hc
  -- `orderOf z` is one of the big primes, so it divides none of the small centraliser orders
  have hbig : ∀ n : ℕ, Nat.Coprime (29 * 31 * 37 * 43) n → ¬ orderOf z ∣ n := by
    intro n hn hd
    have hp : orderOf z ∣ 29 * 31 * 37 * 43 := by
      rcases hz with e | e | e | e <;> rw [e] <;> norm_num
    have h1 := Nat.dvd_gcd hp hd
    rw [hn.gcd_eq_one, Nat.dvd_one] at h1
    rcases hz with e | e | e | e <;> omega
  have hdz := CFSG.LeanEval.Ore.Cyclic.orderOf_dvd_card_centralizer_of_commute hc
  -- the prime `orderOf u` divides `|J4|`
  have hdvd : orderOf u ∣ 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43 := by
    have := orderOf_dvd_natCard u
    rw [hG] at this
    exact this
  have hq : orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5 ∨ orderOf u = 11 := by
    simp only [hu.dvd_mul] at hdvd
    rcases hdvd with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (hu.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_three).1
        (hu.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_five).1 h)))
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h7
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1
        (hu.dvd_of_dvd_pow h))))
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h23
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h29'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h31'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h37'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h43'
  rcases hq with e | e | e | e
  · -- involutions
    refine CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4.no_inv_commute
      CFSG.Sporadic.J4.j4Facts rfl (hbig _ (by norm_num)) (hbig _ (by norm_num)) u e hc.eq
  · -- order 3: conjugate to `cE`
    obtain ⟨g, hg⟩ := CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.exists_conj_cE_of_orderThree u
      (e ▸ pow_orderOf_eq_one u) (by rintro rfl; rw [orderOf_one] at e; omega)
    rw [← CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj g u, hg, card_centralizer_cE] at hdz
    exact hbig _ (by norm_num) hdz
  · -- order 5: `5 ∥ |J4|`, compare with `fiveElt`
    have h5 := CFSG.LeanEval.Ore.Cyclic.card_centralizer_eq_of_orderOf_eq (by norm_num)
      (by rw [hG]; decide) CFSG.Sporadic.J4.QT2.orderOf_fiveElt_J4 e
    rw [h5, CertificateChecks.KernelJ4Count.Five.centralizer_fiveElt_eq',
      CFSG.Sporadic.J4.QT2.card_X0Sub_J4] at hdz
    exact hbig _ (by norm_num) hdz
  · exact h11 u z hz e hc

open CFSG.Sporadic.J4Schreier in
/-- Fixed spaces: elements of order 29, 43 fix no nonzero vector; elements of order 31, 37 have
fixed spaces of dimension 2, 4. -/
theorem fix_data (p : ℕ) (hp : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 43) :
    ∃ z x : J, orderOf z = p ∧ (∃ k, x * z * x⁻¹ = z ^ k ∧
      (p = 29 → k = 18) ∧ (p = 31 → k = 29) ∧ (p = 37 → k = 8) ∧ (p = 43 → k = 22)) ∧
      Module.finrank (ZMod 2) (rowFix (φ z)) =
        (if p = 31 then 2 else if p = 37 then 4 else 0) := by
  have hpr : p.Prime := by rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  haveI : Fact p.Prime := ⟨hpr⟩
  rcases hp with rfl | rfl | rfl | rfl
  · obtain ⟨z, x, h1, h2, h3, h4⟩ := CFSG.LeanEval.Ore.Cyclic.J4Wit.witness29
    exact ⟨z, x, orderOf_eq_prime h1 h2, ⟨18, h3, by omega⟩, by simpa using h4⟩
  · obtain ⟨z, x, h1, h2, h3, h4⟩ := CFSG.LeanEval.Ore.Cyclic.J4Wit.witness31
    exact ⟨z, x, orderOf_eq_prime h1 h2, ⟨29, h3, by omega⟩, by simpa using h4⟩
  · obtain ⟨z, x, h1, h2, h3, h4⟩ := CFSG.LeanEval.Ore.Cyclic.J4Wit.witness37
    exact ⟨z, x, orderOf_eq_prime h1 h2, ⟨8, h3, by omega⟩, by simpa using h4⟩
  · obtain ⟨z, x, h1, h2, h3, h4⟩ := CFSG.LeanEval.Ore.Cyclic.J4Wit.witness43
    exact ⟨z, x, orderOf_eq_prime h1 h2, ⟨22, h3, by omega⟩, by simpa using h4⟩

open CFSG.Sporadic.J4Schreier CFSG.LeanEval.Ore.Cyclic.J4Fix in
theorem pair_no_commute {p q : ℕ} (hpq : (p = 29 ∧ q = 31) ∨ (p = 29 ∧ q = 37) ∨ (p = 43 ∧ q = 37))
    (u z : J) (hz : orderOf z = p) (hu : orderOf u = q) : ¬ Commute u z := by
  intro hc
  have hG : Nat.card J = nJ4 := card_J CFSG.Sporadic.J4.j4Facts
  have hpp : p.Prime := by rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hqp : q.Prime := by rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hpnd : ¬ p ^ 2 ∣ Nat.card J := by
    rw [hG]; rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have hqnd : ¬ q ^ 2 ∣ Nat.card J := by
    rw [hG]; rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have hp4 : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 43 := by omega
  have hq4 : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43 := by omega
  obtain ⟨zp, -, hzp, -, hfp⟩ := fix_data p hp4
  obtain ⟨zq, -, hzq, -, hfq⟩ := fix_data q hq4
  have hFz : rowFix (φ z) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [finrank_fix_of_order hpp hpnd hzp hz, hfp]
    rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hdu : Module.finrank (ZMod 2) (rowFix (φ u)) = if q = 31 then 2 else 4 := by
    rw [finrank_fix_of_order hqp hqnd hzq hu, hfq]
    rcases hpq with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  refine no_commute_of_fix hc hpp (hz ▸ pow_orderOf_eq_one z) hFz ?_ ?_
  · intro h
    rw [h, finrank_bot] at hdu
    split_ifs at hdu <;> omega
  · rw [hdu]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **J4: `C(z) = ⟨z⟩` for every element of order 29, 31, 37, 43** (unconditional). -/
theorem j4_big_centralizers_J :
    ∀ u : J, (orderOf u = 29 ∨ orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 43) →
      Nat.card (centralizer ({u} : Set J)) = orderOf u := by
  have hG : Nat.card J = nJ4 := card_J CFSG.Sporadic.J4.j4Facts
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  obtain ⟨z29, x29, h29, ⟨k29, hx29, hk29, -, -, -⟩, -⟩ := fix_data 29 (by norm_num)
  obtain ⟨z31, x31, h31, ⟨k31, hx31, -, hk31, -, -⟩, -⟩ := fix_data 31 (by norm_num)
  obtain ⟨z37, x37, h37, ⟨k37, hx37, -, -, hk37, -⟩, -⟩ := fix_data 37 (by norm_num)
  obtain ⟨z43, x43, h43, ⟨k43, hx43, -, -, -, hk43⟩, -⟩ := fix_data 43 (by norm_num)
  rw [hk29 rfl] at hx29
  rw [hk31 rfl] at hx31
  rw [hk37 rfl] at hx37
  rw [hk43 rfl] at hx43
  have hord : ∀ {p e k : ℕ}, p.Prime → 0 < e → e ≤ 42 → ((k : ℕ) : ZMod p) ^ e = 1 →
      (∀ r < 43, r.Prime → r ∣ e → ((k : ℕ) : ZMod p) ^ (e / r) ≠ 1) →
      e ∣ orderOf ((k : ℕ) : ZMod p) := by
    intro p e k hp he he42 h1 h2
    haveI : Fact p.Prime := ⟨hp⟩
    apply dvd_of_eq
    symm
    exact orderOf_eq_of_pow_and_pow_div_prime he h1 fun r hr hrd =>
      h2 r (by have := Nat.le_of_dvd he hrd; omega) hr hrd
  have hk29' : 28 ∣ orderOf ((18 : ℕ) : ZMod 29) := hord (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  have hk31' : 10 ∣ orderOf ((29 : ℕ) : ZMod 31) := hord (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  have hk37' : 12 ∣ orderOf ((8 : ℕ) : ZMod 37) := hord (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  have hk43' : 14 ∣ orderOf ((22 : ℕ) : ZMod 43) := hord (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  refine j4_big_centralizers2 hG ?_
    (fun u z hz hu => pair_no_commute (Or.inl ⟨rfl, rfl⟩) u z hz hu)
    (fun u z hz hu => pair_no_commute (Or.inr (Or.inl ⟨rfl, rfl⟩)) u z hz hu)
    (fun u z hz hu => pair_no_commute (Or.inr (Or.inr ⟨rfl, rfl⟩)) u z hz hu)
    h29 hx29 hk29' h31 hx31 hk31' h37 hx37 hk37' h43 hx43 hk43'
  intro u z hz hu h7 h11 h23 h29' h31' h37' h43' hc
  have hbig : ∀ n : ℕ, Nat.Coprime (29 * 31 * 37 * 43) n → ¬ orderOf z ∣ n := by
    intro n hn hd
    have hp : orderOf z ∣ 29 * 31 * 37 * 43 := by
      rcases hz with e | e | e | e <;> rw [e] <;> norm_num
    have h1 := Nat.dvd_gcd hp hd
    rw [hn.gcd_eq_one, Nat.dvd_one] at h1
    rcases hz with e | e | e | e <;> omega
  have hdz := CFSG.LeanEval.Ore.Cyclic.orderOf_dvd_card_centralizer_of_commute hc
  have hdvd : orderOf u ∣ 2 ^ 21 * 3 ^ 3 * 5 * 7 * 11 ^ 3 * 23 * 29 * 31 * 37 * 43 := by
    have := orderOf_dvd_natCard u
    rw [hG] at this
    exact this
  have hq : orderOf u = 2 ∨ orderOf u = 3 ∨ orderOf u = 5 := by
    simp only [hu.dvd_mul] at hdvd
    rcases hdvd with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).1 (hu.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_three).1
        (hu.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_five).1 h))
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h7
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 (hu.dvd_of_dvd_pow h)) h11
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h23
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h29'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h31'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h37'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hu (by norm_num)).1 h) h43'
  rcases hq with e | e | e
  · exact CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.SimsSporJ4.no_inv_commute
      CFSG.Sporadic.J4.j4Facts rfl (hbig _ (by norm_num)) (hbig _ (by norm_num)) u e hc.eq
  · obtain ⟨g, hg⟩ := CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.exists_conj_cE_of_orderThree u
      (e ▸ pow_orderOf_eq_one u) (by rintro rfl; rw [orderOf_one] at e; omega)
    rw [← CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj g u, hg, card_centralizer_cE] at hdz
    exact hbig _ (by norm_num) hdz
  · have h5 := CFSG.LeanEval.Ore.Cyclic.card_centralizer_eq_of_orderOf_eq (by norm_num)
      (by rw [hG]; decide +kernel) CFSG.Sporadic.J4.QT2.orderOf_fiveElt_J4 e
    rw [h5, CertificateChecks.KernelJ4Count.Five.centralizer_fiveElt_eq',
      CFSG.Sporadic.J4.QT2.card_X0Sub_J4] at hdz
    exact hbig _ (by norm_num) hdz


/-! ### Exports in the shape of `J4D/Inputs.lean` -/

theorem J4_witness_29 : ∃ z x : J, ∃ k : Nat, orderOf z = 29 ∧ x * z * x⁻¹ = z ^ k ∧ 0 < k ∧
    28 ∣ orderOf (k : ZMod 29) := by
  obtain ⟨z, x, h, ⟨k, hx, hk, -⟩, -⟩ := fix_data 29 (by norm_num)
  obtain rfl := hk rfl
  refine ⟨z, x, 18, h, hx, by norm_num, ?_⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [orderOf_eq_of_pow_and_pow_div_prime (n := 28) (by norm_num) (by decide) (fun r hr hrd => by
    have : r ≤ 28 := Nat.le_of_dvd (by norm_num) hrd
    interval_cases r <;> first | decide | (exfalso; omega) | (exfalso; norm_num at hr))]

theorem J4_witness_31 : ∃ z x : J, ∃ k : Nat, orderOf z = 31 ∧ x * z * x⁻¹ = z ^ k ∧ 0 < k ∧
    10 ∣ orderOf (k : ZMod 31) := by
  obtain ⟨z, x, h, ⟨k, hx, -, hk, -⟩, -⟩ := fix_data 31 (by norm_num)
  obtain rfl := hk rfl
  refine ⟨z, x, 29, h, hx, by norm_num, ?_⟩
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  rw [orderOf_eq_of_pow_and_pow_div_prime (n := 10) (by norm_num) (by decide) (fun r hr hrd => by
    have : r ≤ 10 := Nat.le_of_dvd (by norm_num) hrd
    interval_cases r <;> first | decide | (exfalso; omega) | (exfalso; norm_num at hr))]

theorem J4_witness_37 : ∃ z x : J, ∃ k : Nat, orderOf z = 37 ∧ x * z * x⁻¹ = z ^ k ∧ 0 < k ∧
    12 ∣ orderOf (k : ZMod 37) := by
  obtain ⟨z, x, h, ⟨k, hx, -, -, hk, -⟩, -⟩ := fix_data 37 (by norm_num)
  obtain rfl := hk rfl
  refine ⟨z, x, 8, h, hx, by norm_num, ?_⟩
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [orderOf_eq_of_pow_and_pow_div_prime (n := 12) (by norm_num) (by decide) (fun r hr hrd => by
    have : r ≤ 12 := Nat.le_of_dvd (by norm_num) hrd
    interval_cases r <;> first | decide | (exfalso; omega) | (exfalso; norm_num at hr))]

theorem J4_witness_43 : ∃ z x : J, ∃ k : Nat, orderOf z = 43 ∧ x * z * x⁻¹ = z ^ k ∧ 0 < k ∧
    14 ∣ orderOf (k : ZMod 43) := by
  obtain ⟨z, x, h, ⟨k, hx, -, -, -, hk⟩, -⟩ := fix_data 43 (by norm_num)
  obtain rfl := hk rfl
  refine ⟨z, x, 22, h, hx, by norm_num, ?_⟩
  have : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  rw [orderOf_eq_of_pow_and_pow_div_prime (n := 14) (by norm_num) (by decide) (fun r hr hrd => by
    have : r ≤ 14 := Nat.le_of_dvd (by norm_num) hrd
    interval_cases r <;> first | decide | (exfalso; omega) | (exfalso; norm_num at hr))]

end CFSG.LeanEval.Ore.Cyclic.J4Model
