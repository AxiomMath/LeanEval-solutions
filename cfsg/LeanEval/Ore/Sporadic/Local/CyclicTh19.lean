module

public import LeanEval.Ore.Sporadic.Local.CyclicThB
public import LeanEval.Ore.Sporadic.Local.CyclicTh19Data
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
public import Certificates.Kernel.ThCent.LGlue
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThThree
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSeven
public import Certificates.Kernel.ThCent.Leaves
public import Certificates.Certificate17400
public import Certificates.Certificate1021
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Th: `|C(19A)| = 19` in the corpus model

Route (B) of `th_card_centralizer_19`: the normaliser witness (`prog19`, kernel-checked
`y ^ 19 = 1`, `y ≠ 1`, `x y = y ^ 2 x`) and the exclusion of the primes 2, 5, 7, 13, 31 from the
corpus: involutions (`card_centralizer_involution_Th`, 92897280), 5 (`exists_conj_c5`,
`thFive_complete`, 3000), 7 (`exists_conj_z7`, `thSeven_complete`, 1176), 13
(`card_centralizer_13_le`, ≤ 39 < 13·19), 31 (`certificate17400`, ≤ 31 < 31·19).
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.Th19

open Subgroup CFSG.Sporadic.Th CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.ThCent
  CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CertificateChecks.KernelThList CFSG.KD CFSG.KC.Th.Spec.FwdRel

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

/-- Packed value of register `r` of `prog19`. -/
noncomputable abbrev V19 (r : ℕ) : ℕ :=
  runPk ThS.c ThS.rm ThS.ONE prog19 (initPk (ThS.RBf 1) (ThS.RBf 2) ThS.ONE) r

theorem c_pow : Nat.beq (powB ThS.c ThS.rm ThS.ONE (V19 30) 19 5) ThS.ONE = true := by
  decide +kernel

theorem c_ne : neB ThS.c ThS.rm ThS.ONE (V19 30) ThS.ONE = true := by decide +kernel

theorem c_conj : Nat.beq (mulB ThS.c ThS.rm (V19 46) (V19 30))
    (mulB ThS.c ThS.rm (powB ThS.c ThS.rm ThS.ONE (V19 30) 2 2) (V19 46)) = true := by
  decide +kernel

theorem witness : orderOf (slpJ a b prog19 30) = 19 ∧
    slpJ a b prog19 46 * slpJ a b prog19 30 * (slpJ a b prog19 46)⁻¹ =
      slpJ a b prog19 30 ^ 2 := by
  obtain ⟨-, -, -, hk⟩ := CertificateChecks.KernelThCent.fwd_mats
  have hy : 𝕄 (slpJ a b prog19 30) = pkMat (V19 30) := (mat_reg prog19 (by decide +kernel) 30).symm
  have hx : 𝕄 (slpJ a b prog19 46) = pkMat (V19 46) := (mat_reg prog19 (by decide +kernel) 46).symm
  have h19 : slpJ a b prog19 30 ^ 19 = 1 := mat_inj (by
    rw [mat_pow, hy, ← pkMat_powB hk _ _ 5 (by norm_num), Nat.eq_of_beq_eq_true c_pow,
      pkMat_one hk, mat_one])
  have h1 : slpJ a b prog19 30 ≠ 1 := by
    intro e
    apply neB_sound hk c_ne
    rw [← hy, e, mat_one, pkMat_one hk]
  have hxy : slpJ a b prog19 46 * slpJ a b prog19 30 =
      slpJ a b prog19 30 ^ 2 * slpJ a b prog19 46 := mat_inj (by
    rw [mat_mul, mat_mul, mat_pow, hx, hy, ← pkMat_powB hk _ _ 2 (by norm_num),
      ← pkMat_mulB hk, ← pkMat_mulB hk, Nat.eq_of_beq_eq_true c_conj])
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine ⟨orderOf_eq_prime h19 h1, ?_⟩
  rw [hxy, mul_inv_cancel_right]

theorem orderOf_two_zmod19 : 18 ∣ orderOf ((2 : ℕ) : ZMod 19) := by
  have : orderOf ((2 : ℕ) : ZMod 19) = 18 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · decide
    · intro p hp hpd
      have hp18 : p ≤ 18 := Nat.le_of_dvd (by norm_num) hpd
      interval_cases p <;> first | decide | (exfalso; omega) | (exfalso; norm_num at hp)
  rw [this]

/-- **Th: every element of order 19 has centraliser of order 19.** -/
theorem th_card_centralizer_19_J : ∀ u : J, orderOf u = 19 →
    Nat.card (centralizer ({u} : Set J)) = 19 := by
  haveI : Finite J := Nat.finite_of_card_ne_zero (by rw [Max3.natCard_J]; norm_num)
  obtain ⟨hz, hx⟩ := witness
  have hdiv : ∀ {u : J}, Commute u (slpJ a b prog19 30) →
      19 ∣ Nat.card (centralizer ({u} : Set J)) := fun hc =>
    hz ▸ CFSG.LeanEval.Ore.Cyclic.orderOf_dvd_card_centralizer_of_commute hc
  have hB : ∀ u : J, orderOf u = 2 ∨ orderOf u = 5 ∨ orderOf u = 7 ∨ orderOf u = 13 ∨
      orderOf u = 31 → ¬ Commute u (slpJ a b prog19 30) := by
    intro u hu hc
    rcases hu with h | h | h | h | h
    · have := hdiv hc
      rw [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.card_centralizer_involution_Th u h]
        at this
      norm_num at this
    · have := hdiv hc
      obtain ⟨g, hg⟩ := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive.exists_conj_c5 h
      rw [← CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj g u, hg,
        CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive.thFive_complete.2] at this
      norm_num at this
    · have := hdiv hc
      obtain ⟨g, hg⟩ := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSeven.exists_conj_z7 h
      rw [← CFSG.LeanEval.Ore.Cyclic.card_centralizer_conj g u, hg,
        CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSeven.thSeven_complete.2] at this
      norm_num at this
    · exact CFSG.LeanEval.Ore.Cyclic.not_commute_of_card_lt (by norm_num) (by norm_num)
        (by norm_num) hz h (lt_of_le_of_lt (CertificateChecks.KernelThCent.card_centralizer_13_le
          Certificates.th_kernel_facts_ok u h) (by norm_num)) hc
    · obtain ⟨w, hw, hcw⟩ := Certificates.certificate17400
      have hnd : ¬ 31 ^ 2 ∣ Nat.card J := by rw [Max3.natCard_J]; decide
      have e := CFSG.LeanEval.Ore.Cyclic.card_centralizer_eq_of_orderOf_eq (by norm_num) hnd hw h
      exact CFSG.LeanEval.Ore.Cyclic.not_commute_of_card_lt (by norm_num) (by norm_num)
        (by norm_num) hz h (by rw [e]; omega) hc
  have c19 := CFSG.LeanEval.Ore.Cyclic.th_card_centralizer_19 Max3.natCard_J hz hx
    orderOf_two_zmod19 (Or.inr hB)
  intro u hu
  have hnd : ¬ 19 ^ 2 ∣ Nat.card J := by rw [Max3.natCard_J]; decide
  rw [CFSG.LeanEval.Ore.Cyclic.card_centralizer_eq_of_orderOf_eq (by norm_num) hnd hz hu, c19]

end CFSG.LeanEval.Ore.Cyclic.Th19
