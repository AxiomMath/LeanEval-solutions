module

public import LeanEval.Ore.Sporadic.Th.Cent5Ord
public import LeanEval.Ore.Sporadic.ThD.CommKit
import CFSG.Certificates.Kernel.Common.SliceRange
import CFSG.Certificates.Kernel.Common.ForallTree

/-!
# Th: packed-matrix evaluation of words in `a`, `b` (letters `1 = a`, otherwise `b`), and the
order of the class-`20a` commutator word of `ThD/CommW`
-/

public section

namespace CFSG.LeanEval.Ore.Th5

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Max3.AllConj CFSG.Sporadic.Bridge TauCeti
  CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD
  CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks CertificateChecks.KernelThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

set_option maxRecDepth 20000

@[expose] noncomputable def Vab (r : ℕ) : ℕ := if r = 1 then ThS.RBf 1 else ThS.RBf 2

/-- packed matrix of `abProd w` -/
@[expose] noncomputable def abW (w : List ℕ) : ℕ := wordR ThS.c ThS.rm ThS.ONE Vab w

theorem mat_abProd (w : List ℕ) : 𝕄 (abProd w) = pkMat (abW w) := by
  obtain ⟨hA, hB, -, hk⟩ := KernelThCent.fwd_mats
  unfold abProd abW
  refine mat_word (S := w) (fun r _ => ?_) (fun r hr => hr)
  unfold abLetter Vab
  split_ifs
  · exact hA
  · exact hB

theorem orderOf_twenty_of_pk {g : J} {Z : ℕ} (hZ : 𝕄 g = pkMat Z)
    (h20 : Nat.beq (powB ThS.c ThS.rm ThS.ONE Z 20 6) ThS.ONE = true)
    (h10 : neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 10 6) ThS.ONE = true)
    (h4 : neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 4 6) ThS.ONE = true) :
    orderOf g = 20 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  have hne : ∀ m, m < 64 → neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z m 6) ThS.ONE = true →
      g ^ m ≠ 1 := by
    intro m hm h e
    have e' := congrArg (fun g : J => 𝕄 g) e
    simp only [mat_pow, hZ] at e'
    rw [← pkMat_powB hk _ _ 6 (by omega)] at e'
    have h1 : (𝕄 (1 : J)) = pkMat ThS.ONE := (pkMat_one hk).symm
    rw [h1] at e'
    exact neB_sound hk h e'
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
  · apply mat_inj
    rw [mat_pow, hZ, ← pkMat_powB hk _ _ 6 (by norm_num), Nat.eq_of_beq_eq_true h20, pkMat_one hk]
    rfl
  · intro r hr hd
    have hle : r ≤ 20 := Nat.le_of_dvd (by norm_num) hd
    have h25 : r = 2 ∨ r = 5 := by
      interval_cases r <;> first | exact absurd hr (by decide) | exact absurd hd (by decide) | omega
    rcases h25 with rfl | rfl
    · exact hne 10 (by norm_num) h10
    · exact hne 4 (by norm_num) h4

/-- the kernel check for a word -/
@[expose] noncomputable def ck20 (w : List ℕ) : Bool :=
  strictF (abW w) fun Z =>
    Nat.beq (powB ThS.c ThS.rm ThS.ONE Z 20 6) ThS.ONE &&
      neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 10 6) ThS.ONE &&
      neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 4 6) ThS.ONE

theorem orderOf_abProd_of_ck20 {w : List ℕ} (h : ck20 w = true) : orderOf (abProd w) = 20 := by
  unfold ck20 at h
  rw [strictF_eq] at h
  simp only [Bool.and_eq_true] at h
  exact orderOf_twenty_of_pk (mat_abProd w) h.1.1 h.1.2 h.2

end CFSG.LeanEval.Ore.Th5
