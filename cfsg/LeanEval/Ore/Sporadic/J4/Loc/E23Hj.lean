module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Basic
public import LeanEval.Ore.Sporadic.J4.Loc.E23Cent
public import LeanEval.Ore.Sporadic.J4.Loc.EgWord
public import Certificates.Kernel.J4Count.FiveM24

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Count
  CertificateChecks.KernelJ4Count.Five CertificateChecks.KernelJ4Q Equiv
  CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs

theorem x23_eq_xJ : x23 = xJ 0 := by simp [x23, wordProd]

theorem x23_ne_one : x23 ≠ 1 := by
  intro h
  have h1 := wordElt_conj matFacts [1] x23_letters 1
  have h2 : (wordProd xJ [1] : J) = 1 := h
  rw [h2] at h1
  have h3 : eta uJ 11 1 = eta uJ 11 (act 1 1) := by simpa using h1
  have := eta_inj matFacts _ (by norm_num) _ (by
    have := x23Masks_ok
    unfold chkX23Masks at this
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at this
    exact this.1.1 1 (by norm_num)) h3
  have hne := x23Masks_ok
  unfold chkX23Masks at hne
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
  exact hne.2 this.symm

theorem orderOf_x23 : orderOf x23 = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact orderOf_eq_prime (x23_pow matFacts) x23_ne_one

theorem card_Eg_x23 :
    Nat.card ↥(Subgroup.centralizer ({x23} : Set J) ⊓ Eg uJ 11) ≤ 1 := by
  have hm := x23Masks_ok
  unfold chkX23Masks at hm
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, beq_iff_eq] at hm
  have hlt : ∀ c < 2048, ([1] : List Int).foldr act c < 2048 := by
    intro c hc; simpa using hm.1.1 c hc
  have hlen : (wordFixed [1]).length = 1 := by
    have := hm.1.2
    simpa [wordFixed, chkX23Masks.wordFixed'] using this
  exact (card_cent_Eg_word matFacts [1] x23_letters hlt hlen).le

theorem card_G24_x23 :
    Nat.card ↥(G24 ⊓ Subgroup.centralizer ({Stars.starHom ⟨x23, x23_mem_Hj⟩} : Set (Perm (Fin 24)))) ≤ 23 := by
  have e : Stars.starHom ⟨x23, x23_mem_Hj⟩ = tauOf 0 := by
    have : (⟨x23, x23_mem_Hj⟩ : Hj) = ⟨xJ 0, xJ_mem (by norm_num)⟩ := Subtype.ext x23_eq_xJ
    rw [this]
    exact Stars.starHom_xJ (by norm_num)
  rw [e]
  have h := card_centralizer_le_of_cycle (tauOf 0) 0 16 tau0_fix tau0_uniq (by decide : (0 : Fin 24) ≠ 16)
    (fun y hy => by obtain ⟨k, hk⟩ := tau0_cover y hy; exact ⟨k, hk⟩)
  refine le_trans (Subgroup.card_le_of_le inf_le_right) ?_
  simpa using h

theorem card_centralizer_x23_Hj_le :
    Nat.card ↥(Subgroup.centralizer ({x23} : Set J) ⊓ Hj) ≤ 23 := by
  have := card_centralizer_Hj_le' (c := x23) x23_mem_Hj (n := 1) (m := 23) card_Eg_x23 card_G24_x23
  simpa using this

end CFSG.LeanEval.Ore.J4Loc
