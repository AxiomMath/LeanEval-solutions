module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Basic
public import LeanEval.Ore.Sporadic.J4.Loc.EgWord
public import Certificates.Kernel.J4Count.FiveM24

/-!
# `x7`: order 7, `|C(x7) ∩ E| = 4`
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Count
  CertificateChecks.KernelJ4Count.Five CertificateChecks.KernelJ4Q Equiv

@[expose] def x7Fixed : Bool := (wordFixed [2, -3]).length == 4

theorem x7Fixed_ok : x7Fixed = true := by quickRfl

theorem x7_ne_one : x7 ≠ 1 := by
  intro h
  have h1 := wordElt_conj matFacts [2, -3] x7_letters 1
  have h2 : (wordProd xJ [2, -3] : J) = 1 := h
  rw [h2] at h1
  have hm := x7Masks_ok
  unfold chkX7Masks at hm
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at hm
  have h3 : eta uJ 11 1 = eta uJ 11 (([2, -3] : List Int).foldr act 1) := by simpa using h1
  have := eta_inj matFacts _ (by norm_num) _ (hm 1 (by norm_num)) h3
  have hne : ([2, -3] : List Int).foldr act 1 ≠ 1 := by decide +kernel
  exact hne this.symm

theorem orderOf_x7 : orderOf x7 = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact orderOf_eq_prime (x7_pow matFacts) x7_ne_one

theorem card_Eg_x7 :
    Nat.card ↥(Subgroup.centralizer ({x7} : Set J) ⊓ Eg uJ 11) = 4 := by
  have hm := x7Masks_ok
  unfold chkX7Masks at hm
  simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range] at hm
  have hlen : (wordFixed [2, -3]).length = 4 := by
    have := x7Fixed_ok
    simpa [x7Fixed] using this
  exact card_cent_Eg_word matFacts [2, -3] x7_letters hm hlen

end CFSG.LeanEval.Ore.J4Loc
