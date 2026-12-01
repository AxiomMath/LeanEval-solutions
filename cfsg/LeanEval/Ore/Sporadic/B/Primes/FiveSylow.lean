module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentA
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentRes
public import CFSG.RankThree.OddKernel.SporadicKernelRestrictionB
public import CFSG.Sporadic.HS

/-!
# Baby Monster, `p = 5`: `5^5 ∣ |C_B(zFive)|`

Take a Sylow 5-subgroup `P` (order `5^6`).  A central element `c` of order 5 of `P` is conjugate to a
power of `zFive` or of `sFiveA` (`tabBFive_hconj`).  In the second case `P ≤ C_B(sFiveA)`, but
`|C_B(sFiveA)| = |HS| · idx` with `idx < 15` (`tabBFiveACard_holds`, `tabBFiveAHS_of_cert`), whose
5-part is at most `5^4`: contradiction.  In the first case `P ≤ C_B(zFive^c) = C_B(zFive)` up to conjugacy.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Monster.B.Pinned CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271

/-- Centraliser orders are conjugation invariant. -/
private theorem cardCentConj {G : Type*} [Group G] (g x : G) :
    Nat.card (Subgroup.centralizer ({g * x * g⁻¹} : Set G)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  symm
  refine Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv fun u => ?_)
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulAut.conj_apply]
  constructor
  · intro hx
    calc g * u * g⁻¹ * (g * x * g⁻¹) = g * (u * x) * g⁻¹ := by group
      _ = g * (x * u) * g⁻¹ := by rw [hx]
      _ = g * x * g⁻¹ * (g * u * g⁻¹) := by group
  · intro hx
    calc u * x = g⁻¹ * (g * u * g⁻¹ * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * x * g⁻¹ * (g * u * g⁻¹)) * g := by rw [hx]
      _ = x * u := by group

/-- `5^6 ∤ |C_B(sFiveA)|` -/
theorem not_five_pow_six_dvd_cent_sFiveA :
    ¬ 5 ^ 6 ∣ Nat.card (Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B)) := by
  intro hdvd
  obtain ⟨E, hEC, ⟨eE⟩⟩ := tabBFiveAHS_of_cert
  have hlt := TabBFiveCent.tabBFiveACard_holds
  unfold TabBFiveACard at hlt
  set C := Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) with hC
  have hEcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr eE.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  have hsub : Nat.card (E.subgroupOf C) = 44352000 := by
    rw [← hEcard]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hEC).toEquiv
  have hmul := Subgroup.card_mul_index (E.subgroupOf C)
  rw [hsub] at hmul
  set idx := (E.subgroupOf C).index with hidx
  have hfin : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  have hpos : 0 < idx := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hidx15 : idx < 15 := by
    by_contra hge
    push Not at hge
    have : 15 * 44352000 ≤ 44352000 * idx := by nlinarith
    omega
  rw [← hmul] at hdvd
  interval_cases idx <;> omega

/-- a nontrivial Sylow 5-subgroup is centralised by an element of order 5 (generic) -/
theorem exists_central_five {G : Type*} [Group G] [Finite G] (P : Sylow 5 G)
    (hnt : Nontrivial (P : Subgroup G)) :
    ∃ y : G, orderOf y = 5 ∧ (P : Subgroup G) ≤ Subgroup.centralizer ({y} : Set G) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hpg : IsPGroup 5 (P : Subgroup G) := P.isPGroup'
  haveI := hpg.center_nontrivial
  obtain ⟨c0, hc0⟩ := exists_ne (1 : ↥(Subgroup.center (P : Subgroup G)))
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 (hpg.to_subgroup _)) c0
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, pow_zero, orderOf_eq_one_iff] at hk
    exact hc0 hk
  have hc1o : orderOf (c0 ^ (5 ^ (k - 1))) = 5 := by
    rw [orderOf_pow_of_dvd (by positivity) (by rw [hk]; exact pow_dvd_pow 5 (by omega)), hk]
    have : 5 ^ k = 5 * 5 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, Nat.mul_div_cancel _ (by positivity)]
  refine ⟨(((c0 ^ (5 ^ (k - 1)) : ↥(Subgroup.center (P : Subgroup G))) : ↥(P : Subgroup G)) : G), ?_, ?_⟩
  · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hc1o
  · intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := Subgroup.mem_center_iff.1 (c0 ^ (5 ^ (k - 1))).2 ⟨x, hx⟩
    have h2 := congrArg (fun u : ↥(P : Subgroup G) => (u : G)) this
    exact h2

/-- `5 ^ 5` divides `|C_B(zFive)|`. -/
theorem five_pow_five_dvd_card_cent_zFive :
    5 ^ 5 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 NativeSporadic.B) := inferInstance
  have hP : Nat.card (P : Subgroup NativeSporadic.B) = 5 ^ 6 := by
    rw [P.card_eq_multiplicity, CFSG.RankThree.OddKernel.card_B_eq]
    have : (4154781481226426191177580544000000 : ℕ) = 5 ^ 6 * 265906014798491276235365154816 := by
      norm_num
    rw [this, Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num), add_zero]
  haveI : Nontrivial (P : Subgroup NativeSporadic.B) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hP]; norm_num
  obtain ⟨y, hyo, hPle⟩ := exists_central_five P inferInstance
  have hdvd : 5 ^ 6 ∣ Nat.card (Subgroup.centralizer ({y} : Set NativeSporadic.B)) := by
    have h := Subgroup.card_dvd_of_le hPle
    rwa [hP] at h
  obtain ⟨c, hc, g, h | h⟩ := tabBFive_hconj y hyo
  · rw [← h, cardCentConj, TabMFive.centralizer_pow_eq_of_five orderOf_zFive hc] at hdvd
    exact (pow_dvd_pow 5 (by norm_num)).trans hdvd
  · exfalso
    rw [← h, cardCentConj, TabMFive.centralizer_pow_eq_of_five orderOf_sFiveA hc] at hdvd
    exact not_five_pow_six_dvd_cent_sFiveA hdvd

end CFSG.LeanEval.Ore
