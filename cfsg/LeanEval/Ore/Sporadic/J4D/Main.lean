module

public import LeanEval.Ore.Sporadic.J4D.Inputs
public import Mathlib.Tactic.NormNum.Prime

/-!
# J4: `commutatorSet J = univ` from the inputs of `Inputs.lean`

`T p = {u | orderOf u = p}` for every odd prime; the covering `HOddT p u` is proved for `p = 23`
(`J4_P23`, s-J4-P) and `p ∈ {29, 31, 37, 43}` (`j4_big_centralizers`, s-cyclic), and comes from the
named inputs for `p ∈ {3, 5, 7, 11}`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4 CFSG.LeanEval.Ore.Cyclic CFSG.LeanEval.Ore.Cyclic.J4Model CFSG.LeanEval.Ore.J4Loc
  CFSG.LeanEval.Ore.J4P

theorem prime_dvd_card_J {q : Nat} (hq : q.Prime) (h : q ∣ Nat.card J) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43 := by
  rw [card_J',
    show (86775571046077562880 : Nat) =
      ([2 ^ 21, 3 ^ 3, 5, 7, 11 ^ 3, 23, 29, 31, 37, 43] : List Nat).prod by norm_num] at h
  obtain ⟨r, hr, hqr⟩ := hq.prime.exists_mem_multiset_dvd
    (s := (↑([2 ^ 21, 3 ^ 3, 5, 7, 11 ^ 3, 23, 29, 31, 37, 43] : List Nat) : Multiset Nat))
    (by simpa using h)
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hp : ∀ (r e : Nat), r.Prime → q ∣ r ^ e → q = r := fun r e hr hd =>
    (Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hd)
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (hp 2 21 (by norm_num) hqr)
  · exact Or.inr (Or.inl (hp 3 3 (by norm_num) hqr))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hp 11 3 (by norm_num) hqr)))))
  all_goals
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr
    omega

theorem hoddT_big (p : Nat) (hp : p.Prime)
    (hdvd : p ∣ Nat.card J) (hnd : ¬ p ^ 2 ∣ Nat.card J) (hmem : p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 43)
    {z x : J} {k N : Nat} (hz : orderOf z = p) (hx : x * z * x⁻¹ = z ^ k) (hk0 : 0 < k) (hN : 1 < N)
    (hk : N ∣ orderOf (k : ZMod p)) : ∀ u : J, orderOf u = p → HOddT p u := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  refine hoddT_all_of_cyclic hp hdvd hnd hz hx (coprime_pred_of_order hp hN hk0 hk) fun u hu => ?_
  rw [j4_big_centralizers_J u (by rcases hmem with rfl | rfl | rfl | rfl <;> simp [hu]), hu]

theorem hodd_all {p : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ Nat.card J) :
    ∀ u : J, orderOf u = p → HOddT p u := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  rcases prime_dvd_card_J hp hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hp2
  · exact HOddT.of_reps hT_3 hodd_3
  · exact hoddT_all_of_base hp hd (by rw [card_J']; decide +kernel) CFSG.Sporadic.J4.QT2.orderOf_fiveElt_J4 hodd_5_t5
  · exact hoddT_all_of_base hp hd (by rw [card_J']; decide +kernel) orderOf_x7 hodd_7_x7
  · exact HOddT.of_reps hT_11 hodd_11
  · exact hoddT_all_of_base hp hd (by rw [card_J']; decide +kernel) orderOf_x23 J4_P23
  · obtain ⟨z, x, k, hz, hx, hk0, hk⟩ := J4_witness_29
    exact hoddT_big 29 hp hd (by rw [card_J']; decide +kernel) (by simp) hz hx hk0 (N := 28)
      (by norm_num) hk
  · obtain ⟨z, x, k, hz, hx, hk0, hk⟩ := J4_witness_31
    exact hoddT_big 31 hp hd (by rw [card_J']; decide +kernel) (by simp) hz hx hk0 (N := 10)
      (by norm_num) hk
  · obtain ⟨z, x, k, hz, hx, hk0, hk⟩ := J4_witness_37
    exact hoddT_big 37 hp hd (by rw [card_J']; decide +kernel) (by simp) hz hx hk0 (N := 12)
      (by norm_num) hk
  · obtain ⟨z, x, k, hz, hx, hk0, hk⟩ := J4_witness_43
    exact hoddT_big 43 hp hd (by rw [card_J']; decide +kernel) (by simp) hz hx hk0 (N := 14)
      (by norm_num) hk

theorem commutatorSet_J : commutatorSet J = Set.univ := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  refine commutatorSet_eq_univ_of_prio H2 hsyl h2_elements (fun p => {u : J | orderOf u = p})
    (fun p _ _ s hs => ⟨s, hs, IsConj.refl s⟩) ?_
  intro p hp hp2 t ht hto
  exact hodd_all hp hp2 (hto ▸ orderOf_dvd_natCard t) t hto

end CFSG.LeanEval.Ore.J4D
