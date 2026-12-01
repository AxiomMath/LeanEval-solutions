module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.HO

/-!
# C5B-J: `7 ∣ |C_G(w)|`, from an explicit word `a b⁻²` of order dividing 35 whose action matrix has order 7
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData CFSG.LeanEval.Ore.M.C5B.Inst

namespace OddData

/-- the word `a b⁻² ` -/
@[expose] def W7 : List ℕ := [0, 3, 3]

theorem seven_cert :
    mpow (wordMat MA MAi MB MBi W7) 7 = idM ∧ mpow (wordMat MA MAi MB MBi W7) 5 ≠ idM := by
  decide +kernel

end OddData

variable {G : Type*} [Group G] {D : HeisData G}

namespace JSetup

/-- `7 ∣ |C_G(w)|` from `(a b⁻²)^35 = 1` -/
theorem seven_dvd_card_Cs [Finite G] (S : JSetup D) (hMA : S.MA = Inst.MA)
    (hMAi : S.MAi = Inst.MAi) (hMB : S.MB = Inst.MB) (hMBi : S.MBi = Inst.MBi)
    (h35 : (wordElt S.a S.b OddData.W7) ^ 35 = 1) : 7 ∣ Nat.card S.Cs := by
  set W := OddData.W7 with hW
  have hact : Act D (wordElt S.a S.b W) (wordMat Inst.MA Inst.MAi Inst.MB Inst.MBi W) := by
    have := Act_word D S.a S.b S.MA S.MAi S.MB S.MBi S.ha S.hb S.hai S.hbi W
    rw [hMA, hMAi, hMB, hMBi] at this
    exact this
  set g := wordElt S.a S.b W with hg
  have hgC : g ∈ S.Cs := S.wordElt_mem_Cs W
  have c5 : mpow (wordMat Inst.MA Inst.MAi Inst.MB Inst.MBi W) 5 ≠ idM := OddData.seven_cert.2
  have hdvd : orderOf g ∣ 35 := orderOf_dvd_of_pow_eq_one h35
  have h7o : 7 ∣ orderOf g := by
    by_contra hn
    have : orderOf g ∣ 5 := by
      have h35' : (35 : ℕ) = 5 * 7 := by norm_num
      rw [h35'] at hdvd
      exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm
        ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn)) hdvd)
    have hg5 : g ^ 5 = 1 := orderOf_dvd_iff_pow_eq_one.1 this
    have := Act_pow hact 5
    rw [hg5] at this
    exact c5 (Act_unique S.hω (Act_one D) this WFM_idM (WFM_mpow _ _) |>.symm)
  have hfin : Finite S.Cs := inferInstance
  exact h7o.trans (by
    have := orderOf_dvd_natCard (⟨g, hgC⟩ : S.Cs)
    rwa [Subgroup.orderOf_mk] at this)

end JSetup

end CFSG.LeanEval.Ore.M.C5B
