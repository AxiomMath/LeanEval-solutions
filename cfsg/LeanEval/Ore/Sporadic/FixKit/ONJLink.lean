module

public import LeanEval.Ore.Sporadic.FixKit.ONJInst
public import Certificates.Kernel.Sporadic.ON2.Neg

public section

/-! # FixKit for `O'N`, `J`: slice comparison

`linkSl T R s`: Boolean check that, on the `s`-th slice of 1000 points, the corpus tree `T` agrees
with the packed table `R`.  The slices are verified in `ONJLink0 … ONJLink4` by `decide +kernel`.
-/

namespace FixKit.ONJ

open CFSG.KC.Enum CFSG.KC.Loop CFSG.KS CFSG.KS.ON CertificateChecks.KernelSpor

/-- slice `s` (1000 points): the corpus tree `T` agrees with the packed table `R`. -/
@[expose] noncomputable def linkSl (T : Nat → Nat) (R s : Nat) : Bool :=
  strictB (Nat.mod (Nat.shiftRight R (Nat.mul (nat_lit 32000) s)) (Nat.pow (nat_lit 2) (nat_lit 32000))) fun M =>
    allN (nat_lit 1000) fun d => bIf(Nat.blt (Nat.add (Nat.mul s (nat_lit 1000)) d) (nat_lit 245520),
      Nat.beq (tab T (Nat.add (Nat.mul s (nat_lit 1000)) d))
        (Nat.mod (Nat.shiftRight M (Nat.mul (nat_lit 32) d)) (nat_lit 4294967296)), true)

end FixKit.ONJ
