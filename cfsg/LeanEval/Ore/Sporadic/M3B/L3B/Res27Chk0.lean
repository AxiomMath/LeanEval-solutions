module

public import LeanEval.Ore.Sporadic.M3B.L3B.Exp9Base
public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Lin
public import LeanEval.Ore.Sporadic.M3B.L3B.Res27Data

/-!
# `L3B` order `27`: the Jordan-basis certificate check (definitions and first chunk)

`JChk n`: the matrices decoded from `JPX`, `JQX` at `n` are mutually inverse and conjugate `elt n` to
`J0`.  `jord_ok_0` checks `n < 729` (kernel).
-/

public section

set_option maxRecDepth 1000000
-- no heartbeat limit: kernel-checked certificate (`decide`/`rfl` over large literal tables) exceeds any fixed budget
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M3B.L27

open CFSG.LeanEval.Ore.M3B.N3

/-- digit `n` (base `3^144`) -/
@[expose] def dig (X n : ℕ) : ℕ := X / (3 ^ 144) ^ n % 3 ^ 144

/-- the matrix with trits `c` -/
@[expose] def decM (c : ℕ) : Mat :=
  Matrix.of fun i j => (((c / 3 ^ (12 * i.val + j.val)) % 3 : ℕ) : ZMod 3)

/-- the certificate check at `n` -/
@[expose] def JChk (n : ℕ) : Prop :=
  mm (cMat (decM (dig JQX n))) (mm (elt n) (cMat (decM (dig JPX n)))) = cMat J0 ∧
  mm (cMat (decM (dig JPX n))) (cMat (decM (dig JQX n))) = cId ∧
  mm (cMat (decM (dig JQX n))) (cMat (decM (dig JPX n))) = cId

instance (n : ℕ) : Decidable (JChk n) := by unfold JChk; infer_instance

theorem jord_ok_0 : ∀ i < 729, (mm (mm (elt (0 + i)) (elt (0 + i))) (elt (0 + i)) = cId ∨
    JChk (0 + i)) := by decide +kernel

end CFSG.LeanEval.Ore.M3B.L27
