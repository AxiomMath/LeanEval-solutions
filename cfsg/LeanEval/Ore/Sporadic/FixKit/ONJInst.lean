module

public import LeanEval.Ore.Sporadic.FixKit.ONJData
public import LeanEval.Ore.Sporadic.FixKit.Sound
public import LeanEval.Ore.Sporadic.FixKit.PopK18

/-! FixKit instance for the action of `J` (O'Nan) on the 245520 vectors: letters `0 = ga`, `1 = ga⁻¹`,
`2 = gb`, `3 = gb⁻¹`, `4 = ι` (negation). -/

public section

namespace FixKit.ONJ

open FixKit CFSG.KC.YModel.Sch CFSG.KC.Benes

@[expose] noncomputable def R (c : Nat) : Nat :=
  if c = 0 then R0 else if c = 1 then R1 else if c = 2 then R2 else if c = 3 then R3 else R4

@[expose] noncomputable def L (c : Nat) : Nat :=
  if c = 0 then M0 else if c = 1 then M1 else if c = 2 then M2 else if c = 3 then M3 else M4

theorem hz0 : R0 >>> 7856640 = 0 := by decide +kernel
theorem hz1 : R1 >>> 7856640 = 0 := by decide +kernel
theorem hz2 : R2 >>> 7856640 = 0 := by decide +kernel
theorem hz3 : R3 >>> 7856640 = 0 := by decide +kernel
theorem hz4 : R4 >>> 7856640 = 0 := by decide +kernel

theorem hzR {c : Nat} (hc : c < 5) : R c >>> 7856640 = 0 := by
  match c, hc with
  | 0, _ => exact hz0 | 1, _ => exact hz1 | 2, _ => exact hz2 | 3, _ => exact hz3 | 4, _ => exact hz4

theorem chk0 : netChkK 18 245520 32 R0 0 M0 = true := by decide +kernel
theorem chk1 : netChkK 18 245520 32 R1 0 M1 = true := by decide +kernel
theorem chk2 : netChkK 18 245520 32 R2 0 M2 = true := by decide +kernel
theorem chk3 : netChkK 18 245520 32 R3 0 M3 = true := by decide +kernel
theorem chk4 : netChkK 18 245520 32 R4 0 M4 = true := by decide +kernel

theorem chk {c : Nat} (hc : c < 5) : netChkK 18 245520 32 (R c) 0 (L c) = true := by
  match c, hc with
  | 0, _ => exact chk0 | 1, _ => exact chk1 | 2, _ => exact chk2 | 3, _ => exact chk3 | 4, _ => exact chk4

theorem hz_R {c : Nat} (hc : c < 5) : ∀ r, 245520 ≤ r → r < 2 ^ 18 → ∀ b < 18,
    (R c).testBit (32 * r + (32 * 0 + b)) = false := by
  intro r hr _ b hb
  have h := hzR hc
  have := Nat.testBit_shiftRight (x := R c) (i := 7856640) (j := 32 * r + (32 * 0 + b) - 7856640)
  rw [h, show 7856640 + (32 * r + (32 * 0 + b) - 7856640) = 32 * r + (32 * 0 + b) by omega] at this
  rw [← this]; simp

theorem good_L {c : Nat} (hc : c < 5) : Good 18 245520 (L c) ∧
    ∀ r < 245520, benesPerm 18 (L c) r = (R c >>> (32 * r + 32 * 0)) % 2 ^ 18 :=
  net_good (by decide) (by decide) (hz_R hc) (chk hc)

/-- the five permutations of `Fin 245520` given by the nets -/
noncomputable def σ (c : Nat) : Equiv.Perm (Fin 245520) := netPerm 18 245520 (L c)

theorem σ_apply {c : Nat} (hc : c < 5) (x : Fin 245520) :
    (σ c x : Nat) = (R c >>> (32 * x.val)) % 2 ^ 18 := by
  unfold σ
  rw [netPerm_apply (good_L hc).1, (good_L hc).2 x x.isLt]
  simp

theorem fix_sound {w : List Nat} {F : Nat} (h : fixOKP 18 245520 L 5 w F = true) :
    Nat.card {x : Fin 245520 // (w.map σ).prod x = x} = F :=
  fixOKP_sound (by decide) popOK_K18 σ L (fun l hl => ⟨(good_L hl).1, rfl⟩) h

end FixKit.ONJ
