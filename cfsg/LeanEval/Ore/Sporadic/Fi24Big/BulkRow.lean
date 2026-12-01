module

public import LeanEval.Ore.Sporadic.Fi24Big.BulkLab

/-!
# Fi24' bulk evaluation, (a)(2): `lab0Bits` and `labRowBits`
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Perm CFSG.Perm.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `{u | labS u 0 = a}` (corpus coordinates; label `2` ↔ `u = 0`, `0` ↔ level-1 orbit, `1` ↔ rest) -/
@[expose] def lab0Bits (a : ℕ) : ℕ :=
  if a = 0 then lab0O1 else if a = 1 then ((2 ^ 306936 - 1) ^^^ lab0O1) ^^^ 1
  else if a = 2 then 1 else 0

theorem lab0O1_lt : lab0O1 < 2 ^ 306936 := by decide +kernel

theorem lab0Bits_lt (a : ℕ) : lab0Bits a < 2 ^ 306936 := by
  unfold lab0Bits
  have h1 : (1 : ℕ) < 2 ^ 306936 := Nat.one_lt_two_pow (by norm_num)
  have h0 : (2 ^ 306936 - 1 : ℕ) < 2 ^ 306936 := Nat.sub_lt (by positivity) (by norm_num)
  split_ifs
  · exact lab0O1_lt
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h0 lab0O1_lt) h1
  · exact h1
  · positivity

theorem tb_one (u : ℕ) : (1 : ℕ).testBit u = decide (u = 0) := by
  cases u with
  | zero => rfl
  | succ u => simp [Nat.testBit_succ]

theorem inO1B_zero : inO1B (piF 0) = false := by decide +kernel

theorem lab0Bits_0 : lab0Bits 0 = lab0O1 := by simp [lab0Bits]
theorem lab0Bits_1 : lab0Bits 1 = ((2 ^ 306936 - 1) ^^^ lab0O1) ^^^ 1 := by simp [lab0Bits]
theorem lab0Bits_2 : lab0Bits 2 = 1 := by simp [lab0Bits]
theorem lab0Bits_ge {a : ℕ} (h : 3 ≤ a) : lab0Bits a = 0 := by
  unfold lab0Bits
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lab0Bits_bit {a u : ℕ} (hu : u < 306936) :
    (lab0Bits a).testBit u = decide (labS u 0 = a) := by
  have hs := lab0O1_spec u hu
  have h0 : lab0O1.testBit 0 = false := by rw [lab0O1_spec 0 (by norm_num), inO1B_zero]
  have hones : (2 ^ 306936 - 1 : ℕ).testBit u = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp [hu]
  rw [labS_zero hu]
  by_cases hu0 : u = 0
  · subst hu0
    rw [if_pos rfl]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | h
    · rw [lab0Bits_0, h0]; rfl
    · rw [lab0Bits_1, Nat.testBit_xor, Nat.testBit_xor, hones, h0, tb_one]; rfl
    · rw [lab0Bits_2, tb_one]; rfl
    · rw [lab0Bits_ge h, Nat.zero_testBit]
      have : (2 = a) = False := by simp; omega
      simp [this]
  · rw [if_neg hu0]
    cases hb : inO1B (piF u)
    · rw [hb] at hs
      simp only [Bool.false_eq_true, if_false]
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | h
      · rw [lab0Bits_0, hs]; rfl
      · rw [lab0Bits_1, Nat.testBit_xor, Nat.testBit_xor, hones, hs, tb_one]; simp [hu0]
      · rw [lab0Bits_2, tb_one]; simp [hu0]
      · rw [lab0Bits_ge h, Nat.zero_testBit]
        have : (1 = a) = False := by simp; omega
        simp [this]
    · rw [hb] at hs
      simp only [if_true]
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | h
      · rw [lab0Bits_0, hs]; rfl
      · rw [lab0Bits_1, Nat.testBit_xor, Nat.testBit_xor, hones, hs, tb_one]; simp [hu0]
      · rw [lab0Bits_2, tb_one]; simp [hu0]
      · rw [lab0Bits_ge h, Nat.zero_testBit]
        have : (0 = a) = False := by simp; omega
        simp [this]

/-- the label row of the point `evW h 0`: `{w | labS w (evW h 0) = a}` -/
@[expose] noncomputable def labRowBits (h : List ℕ) (a : ℕ) : ℕ := gatherW (invW h) (lab0Bits a)

theorem evW_invW_idx (h : List ℕ) (hh : ∀ l ∈ h, l < 26) {w : ℕ} (hw : w < 306936) :
    evW (invW h) w = idx 306936 (wordElt h)⁻¹ w := by
  rw [← idx_wordElt_ev _ (lt26_invW hh) _ hw, wordElt_invW]

theorem labRowBits_bit (h : List ℕ) (hh : ∀ l ∈ h, l < 26) (a : ℕ) {w : ℕ} (hw : w < 306936) :
    (labRowBits h a).testBit w = decide (labS w (evW h 0) = a) := by
  have hlt : evW (invW h) w < 306936 := (apWord_ev _ (lt26_invW hh) _ hw).2
  have hv : evW h 0 < 306936 := (apWord_ev h hh 0 (by norm_num)).2
  have h0 : evW h 0 = idx 306936 (wordElt h) 0 := (idx_wordElt_ev h hh 0 (by norm_num)).symm
  have h1 : idx 306936 (wordElt h)⁻¹ (idx 306936 (wordElt h) 0) = 0 := by
    have hl : idx 306936 (wordElt h) 0 < 306936 := Fi24Tables.idx_lt (wordElt h) (by norm_num)
    have e : (⟨idx 306936 (wordElt h) 0, hl⟩ : Fin 306936) =
        (wordElt h) • (⟨0, by norm_num⟩ : Fin 306936) := Fin.ext (idx_of_lt (wordElt h) (show (0:ℕ) < 306936 by norm_num))
    rw [idx_of_lt (wordElt h)⁻¹ hl, e, inv_smul_smul]
  have e0 : idx 306936 (wordElt h)⁻¹ (evW h 0) = 0 := by rw [h0]; exact h1
  have key : labS w (evW h 0) = labS (evW (invW h) w) 0 := by
    have := labS_idx (wordElt h)⁻¹ hw hv
    rw [e0] at this
    rw [evW_invW_idx h hh hw]
    exact this.symm
  unfold labRowBits
  rw [gatherW_bit (lt26_invW hh) (lab0Bits_lt a) hw, lab0Bits_bit hlt, key]

end CFSG.LeanEval.Ore.Fi24S
