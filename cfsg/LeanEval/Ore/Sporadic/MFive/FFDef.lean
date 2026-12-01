module

public import CFSG.Certificates.Kernel.MonsterPcFive.E3Sound
public import Certificates.Data.Kernel.MonsterPcFive.Census

/-!
# Fixed-point-freeness of the pc automorphism `autW 2` — definitions

Boolean checker `ffB`/`ffOK` for "`autW 2` fixes no nonzero element of the pc model of the Sylow
5-subgroup of the Monster" (`5^9 = 1953125` elements), checked in chunks in `FF00`–`FF24` and assembled in `FFAll`.
-/

public section

namespace CFSG.KC.MonPcFive

/-- `n` is `0`, or the pc automorphism `autW 2` moves `dec n`. -/
@[expose] def ffB (n : Nat) : Bool :=
  n.beq 0 || !((alphaW (autW 2) (dec n)).beq (dec n))

/-- Check `ffB` for the `k` indices `lo, …, lo+k-1`. -/
@[expose] def ffOK (lo k : Nat) : Bool := allBelow (fun i => ffB (lo + i)) k

theorem V9.beq_refl (v : V9) : v.beq v = true := by
  unfold V9.beq RV.beq
  simp

/-- A verified index that is fixed by `autW 2` is `0`. -/
theorem ffB_spec {n : Nat} (h : ffB n = true) (hf : alphaW (autW 2) (dec n) = dec n) : n = 0 := by
  unfold ffB at h
  rw [hf, V9.beq_refl] at h
  simpa using h

end CFSG.KC.MonPcFive
