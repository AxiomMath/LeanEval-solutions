module

public import LeanEval.Ore.Sporadic.HNFix.Data
public import LeanEval.Ore.Sporadic.HNFix.Plane
public import CFSG.Sporadic.HNSchreier.ArchEq

public section

namespace Ore.HNFix

open CFSG.Sporadic.HNSchreier CFSG.Sporadic.HNSchreier.Native

theorem archive_eq : archiveGiantBytes () = KernelBytes.packedFast 9120012 gN := rfl

theorem archBytes_get (i : Nat) :
    archBytes.get! i = if i < 9120012 then UInt8.ofNat (gN >>> (8 * i)) else 0 := by
  rw [archBytes_eq, arraysPayload_decode, archiveGiantBytes_toByteArray, archive_eq,
    KernelBytes.get_toByteArray]
  rfl

theorem gN_high : gN >>> 72960096 = 0 := by decide +kernel

theorem gN_testBit_high {q : Nat} (h : 72960096 ≤ q) : gN.testBit q = false := by
  have := Nat.testBit_shiftRight (x := gN) (i := 72960096) (j := q - 72960096)
  rw [gN_high, show 72960096 + (q - 72960096) = q by omega] at this
  rw [← this]
  simp

theorem le32_eq (k : Nat) (hk : k + 4 ≤ 9120012) :
    le32 archBytes k = (gN >>> (8 * k)) % 2 ^ 32 := by
  unfold le32
  rw [archBytes_get, archBytes_get (k + 1), archBytes_get (k + 2), archBytes_get (k + 3),
    if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  simp only [UInt8.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e1 : 8 * (k + 1) = 8 * k + 8 := by omega
  have e2 : 8 * (k + 2) = 8 * k + 16 := by omega
  have e3 : 8 * (k + 3) = 8 * k + 24 := by omega
  rw [e1, e2, e3, Nat.pow_add, Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  generalize gN / 2 ^ (8 * k) = y
  norm_num [Nat.pow_succ]
  omega

theorem raw_testBit (q : Nat) : raw.testBit q = gN.testBit (96 + q) := by
  show (gN >>> 96).testBit q = _
  rw [Nat.testBit_shiftRight]

theorem raw_bit {r c b : Nat} (hr : r < 1140000) (hc : c < 2) (hb : b < 32) :
    raw.testBit (64 * r + (32 * c + b)) = (le32 archBytes (12 + 8 * r + 4 * c)).testBit b := by
  rw [le32_eq _ (by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, raw_testBit]
  have : 96 + (64 * r + (32 * c + b)) = 8 * (12 + 8 * r + 4 * c) + b := by omega
  rw [this]
  simp [hb]

theorem raw_zero {r c b : Nat} (hr : 1140000 ≤ r) (hc : c < 2) (hb : b < 32) :
    raw.testBit (64 * r + (32 * c + b)) = false := by
  rw [raw_testBit]
  exact gN_testBit_high (by omega)

end Ore.HNFix
