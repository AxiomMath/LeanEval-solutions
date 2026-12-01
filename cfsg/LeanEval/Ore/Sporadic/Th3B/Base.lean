module

public import Certificates.Kernel.ThCent.Consumers

/-!
# Th, 3B: the matrices `x1J`, `x2J` as packed integers
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Th3B

open CertificateChecks.KernelThCent CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.KC.Th CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp CFSG.KD

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

@[expose] noncomputable def X1N : ℕ :=
  wordZ ThS.c ThS.rm ThS.ONE (ThS.RBf 1) (ThS.RBf 2) ThS.Bi (Native.abWord Native.x1Str)

@[expose] noncomputable def X2N : ℕ :=
  wordZ ThS.c ThS.rm ThS.ONE (ThS.RBf 1) (ThS.RBf 2) ThS.Bi (Native.abWord Native.x2Str)

theorem mat_x1x2 : 𝕄 ThCent.x1J = pkMat X1N ∧ 𝕄 ThCent.x2J = pkMat X2N := by
  obtain ⟨hA, hB, hBi, hk⟩ := fwd_mats
  have hA2 : pkMat (ThS.RBf 1) * pkMat (ThS.RBf 1) = 1 := by
    rw [← pkMat_mulB hk, Nat.eq_of_beq_eq_true CFSG.KD.ThCent.Pin.a2, pkMat_one hk]
  have hBi' : pkMat (ThS.RBf 2) * pkMat ThS.Bi = 1 := by
    rw [← hB, ← hBi]
    exact mat_mul_inv b
  exact ⟨(pkMat_wordZ hk a b hA hB hA2 hBi' (w := Native.abWord Native.x1Str)
    (by decide +kernel)).symm, (pkMat_wordZ hk a b hA hB hA2 hBi' (w := Native.abWord Native.x2Str)
    (by decide +kernel)).symm⟩

end CFSG.LeanEval.Ore.Th3B
