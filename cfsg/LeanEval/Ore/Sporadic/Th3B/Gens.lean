module

public import LeanEval.Ore.Sporadic.Th3B.Setup
public import LeanEval.Ore.Sporadic.Th3B.Data
public import Certificates.Certificate13651

/-!
# Th, 3B: the generators `c1, c2` of `E ≤ C_J(zJ)`, their action on `X`
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.Th3B

open CertificateChecks.KernelThCent CFSG.Sporadic.Th CFSG.Sporadic.Th.Kernel CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.ThCent
  CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.SectionRank.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp CFSG.KD

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

theorem VOK_VL : VOK VL := by
  constructor
  · decide +kernel
  · intro v hv
    have : (VL.all fun v => Nat.blt v (2 ^ 248)) = true := by decide +kernel
    simpa using List.all_eq_true.1 this v hv

theorem len_VL : VL.length = 729 := by decide +kernel

/-- the action of `J` on the points `0..728` (the vectors `VL`) -/
noncomputable abbrev JA : Act J := JAct VL VOK_VL

@[expose] noncomputable def cJ (l : ℕ) : J := Act.ev LX (CW l)

theorem mat_cJ (l : ℕ) : 𝕄 (cJ l) = pkMat (evN (CW l)) := mat_ev _

theorem chk_c0 : chkAct VL (evN (CW 0)) (PT 0) = true := by decide +kernel
theorem chk_c1 : chkAct VL (evN (CW 1)) (PT 1) = true := by decide +kernel

theorem tabinv (l : ℕ) (hl : l < 2) : ∀ p < 729, look (QT l) p < 729 ∧ look (PT l) (look (QT l) p) = p := by
  interval_cases l
  · have : ((List.range 729).all fun p => Nat.blt (look (QT 0) p) 729 && Nat.beq (look (PT 0) (look (QT 0) p)) p) = true := by
      decide +kernel
    intro p hp
    have := List.all_eq_true.1 this p (List.mem_range.2 hp)
    simpa using this
  · have : ((List.range 729).all fun p => Nat.blt (look (QT 1) p) 729 && Nat.beq (look (PT 1) (look (QT 1) p)) p) = true := by
      decide +kernel
    intro p hp
    have := List.all_eq_true.1 this p (List.mem_range.2 hp)
    simpa using this

theorem hT (l : ℕ) (hl : l < 2) : ∀ p, JA.dom p → JA.rel (cJ l) p (look (PT l) p) := by
  interval_cases l
  · exact rel_of_chk VL VOK_VL _ _ _ (mat_cJ 0) chk_c0
  · exact rel_of_chk VL VOK_VL _ _ _ (mat_cJ 1) chk_c1

theorem hQ (l : ℕ) (hl : l < 2) : ∀ p, JA.dom p → JA.rel (cJ l)⁻¹ p (look (QT l) p) := by
  intro p hp
  have hp' : p < 729 := by simpa [JA, JAct, len_VL] using hp
  obtain ⟨h1, h2⟩ := tabinv l hl p hp'
  have := hT l hl (look (QT l) p) (by simpa [JA, JAct, len_VL] using h1)
  rw [h2] at this
  exact JA.inv this

theorem zN_ne : Nat.beq ZN ThS.ONE = false := by decide +kernel

theorem comm_cz (l : ℕ) (hl : l < 2) : cJ l * ThCent.zJ = ThCent.zJ * cJ l := by
  have h : Nat.beq (mulB ThS.c ThS.rm (evN (CW l)) ZN) (mulB ThS.c ThS.rm ZN (evN (CW l))) = true := by
    interval_cases l <;> decide +kernel
  apply M_inj
  rw [mat_mul, mat_mul, mat_cJ, mat_zJ', ← pkMat_mulB hkC, ← pkMat_mulB hkC, Nat.eq_of_beq_eq_true h]

end CFSG.LeanEval.Ore.Th3B
