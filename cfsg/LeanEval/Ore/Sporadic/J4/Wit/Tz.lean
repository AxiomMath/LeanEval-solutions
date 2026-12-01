module

public import LeanEval.Ore.Sporadic.J4.Wit.SLP
public import LeanEval.Ore.Sporadic.J4.Wit.TzWords
public import LeanEval.Ore.Sporadic.J4.Wit.TzOps
public import LeanEval.Ore.Sporadic.J4.Wit.TzTZ

/-!
# `t·z0` is a commutator in `J4`

`t = cE = ⁅gE 12, gE 13⁆`-type 3A element, `z0 = η_1131` the central involution of `C(cE) = 6.M22`; both are given as words
over the letters `g5 = [xJ0, xJ1, xJ2, a, b]` (`tzTWord`, `tzZWord`).  The witness is the SLP `TzWords/TzOps`: `Y = x` an involution
inverting `t` and centralising `z0`, `X = W` conjugating `x` to `t z0 · x` (Bray's odd-dihedral trick).
-/

public section

namespace CFSG.LeanEval.Ore.J4Wit

open scoped commutatorElement
open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT2A CFSG.KC.J4Q CFSG.KD.J4Q CertificateChecks.KernelJ4Q CFSG.KS.J4CovTab

theorem tzWords_ne : ∀ w ∈ TzWords, ∀ l ∈ w, l ≠ 0 := by decide +kernel

theorem tz_check : commOK TzWords TzOps TzX TzY TzT = true := by quickRfl

theorem tz_comm_reg :
    ⁅(eltAt TzWords TzOps TzX)⁻¹, (eltAt TzWords TzOps TzY)⁻¹⁆ = eltAt TzWords TzOps TzT :=
  slp_comm TzWords tzWords_ne TzOps TzX TzY TzT tz_check

theorem tzWord_ne : ∀ l ∈ tzTWord ++ tzZWord, l ≠ 0 := by decide +kernel

theorem tz_enc : Nat.beq (regAt TzWords TzOps TzT).1 (wP (tzTWord ++ tzZWord)).1 = true := by
  quickRfl

/-- the register `T` is the product of the words `t` and `z0` -/
theorem tz_elt : eltAt TzWords TzOps TzT = el5 (tzTWord ++ tzZWord) := by
  obtain ⟨-, hI⟩ := run_inv TzOps (TzWords.map wP).toArray (TzWords.map el5).toArray (by simp)
    (base_inv TzWords tzWords_ne)
  have h1 : jRep (regAt TzWords TzOps TzT).1 (eltAt TzWords TzOps TzT) := (hI TzT).1
  have h2 := jRep_el5 (tzTWord ++ tzZWord)
  rw [Nat.eq_of_beq_eq_true tz_enc] at h1
  exact (jModel hK).inj h1 h2

end CFSG.LeanEval.Ore.J4Wit
