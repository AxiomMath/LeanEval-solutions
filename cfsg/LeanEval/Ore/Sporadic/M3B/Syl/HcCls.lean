module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcCover
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls0
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls1
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls2
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls3
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls4
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls5
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls6
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls7
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls8
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls9
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls10
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls11
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls12
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls13
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls14
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls15
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls16
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls17
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls18
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls19
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls20
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls21
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls22
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls23
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls24
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls25
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls26
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls27
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls28
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls29
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls30
public import LeanEval.Ore.Sporadic.M3B.Syl.HcCls31

/-!
# M-3B P9 (Sylow-2 data): class certificates of the 191 involutions of `T̄`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def clsL : List (ℕ × ℕ × List ℕ) := clsG0 ++ clsG1 ++ clsG2 ++ clsG3 ++ clsG4 ++ clsG5 ++ clsG6 ++ clsG7 ++ clsG8 ++ clsG9 ++ clsG10 ++ clsG11 ++ clsG12 ++ clsG13 ++ clsG14 ++ clsG15 ++ clsG16 ++ clsG17 ++ clsG18 ++ clsG19 ++ clsG20 ++ clsG21 ++ clsG22 ++ clsG23 ++ clsG24 ++ clsG25 ++ clsG26 ++ clsG27 ++ clsG28 ++ clsG29 ++ clsG30 ++ clsG31

theorem clsL_ok : clsL.all (fun r => clsChk r.1 r.2.1 r.2.2) = true := by
  simp only [clsL, List.all_append, clsG0_ok, clsG1_ok, clsG2_ok, clsG3_ok, clsG4_ok, clsG5_ok, clsG6_ok, clsG7_ok, clsG8_ok, clsG9_ok, clsG10_ok, clsG11_ok, clsG12_ok, clsG13_ok, clsG14_ok, clsG15_ok, clsG16_ok, clsG17_ok, clsG18_ok, clsG19_ok, clsG20_ok, clsG21_ok, clsG22_ok, clsG23_ok, clsG24_ok, clsG25_ok, clsG26_ok, clsG27_ok, clsG28_ok, clsG29_ok, clsG30_ok, clsG31_ok, Bool.and_self]

theorem Iv_cover : ∀ v ∈ Iv, ∃ r ∈ clsL, r.1 = v := by
  decide +kernel

/-- the semantic content of a successful class check -/
theorem clsChk_spec (v cls : ℕ) (h : List ℕ) (hv : v < 2 ^ 14)
    (hc : clsChk v cls h = true) :
    (cls = 0 ∧ nfr gT 14 0 v = -1) ∨
    (cls = 4 ∧ nfr gT 14 0 v * evalW g0 h = evalW g0 h * evalW g0 W0W) ∨
    (cls ≠ 0 ∧ cls ≠ 4 ∧ nfr gT 14 0 v * evalW g0 h = evalW g0 h * evalW g0 U0W) := by
  unfold clsChk at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hb, hc2⟩ := hc
  have hb' : ∀ c ∈ h, c / 2 < 3 := fun c hc => of_decide_eq_true (List.all_eq_true.1 hb c hc)
  have hbW : ∀ c ∈ W0W, c / 2 < 3 := by decide +kernel
  have hbU : ∀ c ∈ U0W, c / 2 < 3 := by decide +kernel
  have hX := pk_preW 14 0 v (by norm_num)
  have hH := pk_word h hb'
  have hW := pk_word W0W hbW
  have hU := pk_word U0W hbU
  rw [W0P_eq] at hW
  rw [U0P_eq] at hU
  split_ifs at hc2 with h0 h4
  · left
    refine ⟨h0, ?_⟩
    have := eq_of_beq hc2
    rw [hX, ← NEGP_eq] at this
    have h2 := cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) this
    apply Units.ext
    rw [Units.val_neg, Units.val_one]
    exact h2
  · right; left
    refine ⟨h4, ?_⟩
    have := eq_of_beq hc2
    rw [hX, hH, hW, mmA_cM, mmA_cM] at this
    have h2 := cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) this
    exact Units.ext h2
  · right; right
    refine ⟨h0, h4, ?_⟩
    have := eq_of_beq hc2
    rw [hX, hH, hU, mmA_cM, mmA_cM] at this
    have h2 := cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) this
    exact Units.ext h2

end CFSG.LeanEval.Ore.M3B
