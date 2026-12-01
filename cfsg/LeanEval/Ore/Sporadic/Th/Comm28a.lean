module

public import LeanEval.Ore.Sporadic.Th.Class1428

/-!
# Th, class 28a: `el7 645` is a commutator

`el7 645 = ⁅u, el7 3⁆`, where `u = r41 * r42 * r2 * r42` is the normaliser element of `⟨z7⟩`
given by the `conj7` witness for `(a, b) = (2, 5)`.  Found by `numerics/th-21a/commsearch.py`.
-/

public section

namespace CFSG.LeanEval.Ore.Th7

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge TauCeti CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec
  CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks
  CertificateChecks.KernelThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSevenNative
open scoped commutatorElement

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

@[expose] def wU : List ℕ := [41, 42, 2, 42]

@[expose] noncomputable def uJ : J := (wU.map (slpJ a b prog7)).prod

@[expose] noncomputable def Up : ℕ := wordR ThS.c ThS.rm ThS.ONE V7 wU

theorem mat_uJ : 𝕄 uJ = pkMat Up := mat_word mat_R7 (by decide)

@[expose] noncomputable def commOK : Bool :=
  strictF Up fun U => strictF (Wm 3) fun V => strictF (Wm 645) fun X =>
    Nat.beq (mulB ThS.c ThS.rm U V) (mulB ThS.c ThS.rm (mulB ThS.c ThS.rm X V) U)

theorem commOK_ok : commOK = true := by decide +kernel

theorem uJ_comm : uJ * el7 3 = el7 645 * el7 3 * uJ := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  have h := commOK_ok
  unfold commOK at h
  simp only [strictF_eq] at h
  apply mat_inj
  rw [mat_mul, mat_mul, mat_mul, mat_uJ, el7_mat' 3 (by norm_num), el7_mat' 645 (by norm_num),
    ← pkMat_mulB hk, ← pkMat_mulB hk, ← pkMat_mulB hk, Nat.eq_of_beq_eq_true h]

/-- `el7 645` (class 28a) is a commutator in `J`. -/
theorem comm_el7_645 : ⁅uJ, el7 3⁆ = el7 645 := by
  rw [commutatorElement_def, uJ_comm]
  group

end CFSG.LeanEval.Ore.Th7
