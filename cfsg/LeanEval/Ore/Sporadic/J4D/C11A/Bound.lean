module

public import LeanEval.Ore.Sporadic.J4D.C11A.Abstract
public import LeanEval.Ore.Sporadic.J4D.C11A.NoInv
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4NoPrimeCommute

/-!
# J4: `|C(11A)| ≤ 31944`

`X = C_J(qz)` for the central element `qz` of the Sylow `11`-subgroup `Q = 11^{1+2}`.
* prime support: no element of order `5, 7, 23, 29, 31, 37, 43` commutes with `qz`
  (`NormalizerAction.not_commute_qz_of_prime`), so `|X| ∣ 2^21·3^3·11^3`;
* `|C_X(q)| ∣ 121` for `q ∈ Q ∖ ⟨qz⟩` (`card_cent_dvd`);
* `Hyp` (`Abstract.lean`): Sylow `11`-subgroups of `X` meet in `⟨qz⟩`, so `n_11(X) ≡ 1 (mod 121)`,
  hence `n_11(X) = 1`, `Q ⊴ X` and `X` acts semiregularly-mod-`C_X(q)` on `Q ∖ ⟨qz⟩`:
  `|X| ∣ 121·1320`. With the prime support, `|X| ∣ 2^3·3·11^3 = 31944`.
-/

public section

namespace CFSG.LeanEval.Ore.J4D.C11A

open Subgroup

theorem card_centralizer_subgroupOf {G : Type*} [Group G] (X : Subgroup G) (q : X) :
    Nat.card (centralizer ({q} : Set X)) =
      Nat.card (centralizer ({(q : G)} : Set G) ⊓ X : Subgroup G) := by
  have e : centralizer ({q} : Set X) = (centralizer ({(q : G)} : Set G)).subgroupOf X := by
    ext c
    rw [mem_centralizer_singleton_iff, mem_subgroupOf, mem_centralizer_singleton_iff,
      Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul]
  rw [e, ← Subgroup.subgroupOf_map_subtype, Subgroup.card_map_of_injective X.subtype_injective]

/-- The abstract assembly. -/
theorem card_dvd_abs {G : Type*} [Group G] [Finite G] {Q11 : Subgroup G} {qz : G}
    (hQ : Nat.card Q11 = 11 ^ 3) (qz_mem : qz ∈ Q11) (hoz : orderOf qz = 11)
    (hcen : ∀ g ∈ Q11, qz * g = g * qz)
    (hcent : ∀ q ∈ Q11, q ∉ zpowers qz →
      Nat.card (centralizer ({q} : Set G) ⊓ centralizer ({qz} : Set G) : Subgroup G) ∣ 121)
    (hX : Nat.card (centralizer ({qz} : Set G)) ∣ 2 ^ 21 * 3 ^ 3 * 11 ^ 3) :
    Nat.card (centralizer ({qz} : Set G)) ∣ 31944 := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  set X := centralizer ({qz} : Set G) with hXdef
  have hQX : Q11 ≤ X := fun g hg => mem_centralizer_singleton_iff.2 (hcen g hg).symm
  have hzX : qz ∈ X := mem_centralizer_singleton_iff.2 rfl
  set Q' : Subgroup X := Q11.subgroupOf X
  have hQ' : Nat.card Q' = 11 ^ 3 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQX).toEquiv, hQ]
  have hfac : (Nat.card X).factorization 11 = 3 := by
    have hX0 : Nat.card X ≠ 0 := Nat.card_pos.ne'
    have h3 : 11 ^ 3 ∣ Nat.card X := hQ' ▸ Subgroup.card_subgroup_dvd_card Q'
    have h1 := ((Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).nat_prime.pow_dvd_iff_le_factorization
      hX0).1 h3
    by_contra hne
    have h4 : 11 ^ 4 ∣ Nat.card X :=
      ((Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).nat_prime.pow_dvd_iff_le_factorization
        hX0).2 (by omega)
    exact absurd (h4.trans hX) (by norm_num)
  let Q : Sylow 11 X := Sylow.ofCard Q' (by rw [hQ', hfac])
  have hQc : (Q : Subgroup X) = Q' := rfl
  set z' : X := ⟨qz, hzX⟩
  have H : Hyp 11 Q z' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hQc, hQ']
    · rw [hQc, mem_subgroupOf]; exact qz_mem
    · rw [mem_center_iff]
      intro g
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact (mem_centralizer_singleton_iff.1 g.2)
    · rw [← Subgroup.orderOf_coe]; exact hoz
    · intro q hq hqZ
      rw [card_centralizer_subgroupOf]
      refine hcent q (by rw [hQc, mem_subgroupOf] at hq; exact hq) ?_
      intro h
      obtain ⟨n, hn⟩ := mem_zpowers_iff.1 h
      apply hqZ
      refine mem_zpowers_iff.2 ⟨n, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow]; exact hn
  have hN := H.normal_of_dvd (by
    intro d hd hdm
    have hdM : d ∣ CFSG.LeanEval.Ore.Cyclic.ppProd [(2, 21), (3, 3), (11, 3)] :=
      hd.trans (hX.trans (by decide))
    have hmem := CFSG.LeanEval.Ore.Cyclic.mem_ppDivs _ (by decide) d hdM
    have hall : (CFSG.LeanEval.Ore.Cyclic.ppDivs [(2, 21), (3, 3), (11, 3)]).all
        (fun d => d % 121 != 1 || d == 1) = true := by decide +kernel
    have := List.all_eq_true.1 hall d hmem
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    norm_num at hdm
    omega)
  have h1 := H.card_dvd_of_normal hN
  have h2 : Nat.card X ∣ Nat.gcd (11 ^ 2 * (11 ^ 3 - 11)) (2 ^ 21 * 3 ^ 3 * 11 ^ 3) :=
    Nat.dvd_gcd h1 hX
  rwa [show Nat.gcd (11 ^ 2 * (11 ^ 3 - 11)) (2 ^ 21 * 3 ^ 3 * 11 ^ 3) = 31944 by norm_num] at h2

theorem prime_dvd_of_card {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 86775571046077562880)
    {q : ℕ} (hq : q.Prime) (h : q ∣ Nat.card G) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 43 := by
  rw [hG, show (86775571046077562880 : Nat) =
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

/-- Prime support: `|C(qz)| ∣ 2^21·3^3·11^3`. -/
theorem card_dvd_supp_abs {G : Type*} [Group G] [Finite G] {qz : G}
    (hG : Nat.card G = 86775571046077562880)
    (hnc : ∀ {r : ℕ}, r ∈ ({5, 7, 23, 29, 31, 37, 43} : Finset ℕ) → ∀ {c : G}, orderOf c = r →
      c * qz ≠ qz * c) :
    Nat.card (centralizer ({qz} : Set G)) ∣ 2 ^ 21 * 3 ^ 3 * 11 ^ 3 := by
  refine CFSG.LeanEval.Ore.Cyclic.card_centralizer_dvd_of_primes qz
    (by rw [hG]; norm_num) (by rw [hG]; norm_num) ?_
  intro q hq hd
  obtain ⟨u, hu, hc⟩ := CFSG.LeanEval.Ore.Cyclic.exists_prime_commute_of_dvd qz hq hd
  have hqG : q ∣ Nat.card G := hd.trans (Subgroup.card_subgroup_dvd_card _)
  rcases prime_dvd_of_card hG hq hqG with h | h | h | h | h | h | h | h | h | h <;> subst h
  all_goals first
    | exact absurd hc.eq (hnc (by decide) hu)
    | norm_num

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier in
/-- **`|C_J4(11A)| ≤ 31944`**, for `qz` the central element of the Sylow `11`-subgroup `Q11`. -/
theorem card_centralizer_qz_dvd :
    Nat.card (centralizer ({qz} : Set J)) ∣ 31944 := by
  haveI : Finite J := CertificateChecks.KernelJ4Hub.finite_J
  exact card_dvd_abs card_Q11 qz_mem orderOf_qz hcen (fun q hq hqZ => card_cent_dvd hq hqZ)
    (card_dvd_supp_abs j4Facts.cardJ
      (fun hr _ hc => CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.not_commute_qz_of_prime hr hc))

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier in
theorem card_centralizer_qz_le :
    Nat.card (centralizer ({qz} : Set J)) ≤ 31944 :=
  Nat.le_of_dvd (by norm_num) card_centralizer_qz_dvd

end CFSG.LeanEval.Ore.J4D.C11A
