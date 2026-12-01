module

public import LeanEval.Ore.Sporadic.Th.Cent7
import CFSG.Certificates.Kernel.Common.SliceRange
import CFSG.Certificates.Kernel.Common.ForallTree

/-!
# Th, class 21a: `x = el7 1` (a register of the `C(z7)` list) has order `21` and `|C_J(x)| ≤ 21`

`x ^ 18 = z7`, and the indices of the list `el7` whose elements commute with `x` are the 21
listed below.
-/

public section

namespace CFSG.LeanEval.Ore.Th7

open CFSG.Sporadic.Th CFSG.Sporadic.Bridge TauCeti CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec
  CFSG.KC.Th.Spec.FwdRel CFSG.KC.ThCent CFSG.KD CFSG.KD.ThCent CFSG.KD.ThCent.L CertificateChecks
  CertificateChecks.KernelThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

/-- Indices `i < 1176` such that `el7 i` commutes with `el7 1`. -/
@[expose] def S21a : List ℕ :=
  [0, 1, 2, 5, 8, 17, 26, 53, 80, 151, 222, 287, 384, 408, 461, 537, 578, 660, 763, 891, 900]

@[expose] noncomputable def chk21a (k : ℕ) : Bool := chkR 1 S21a k

#kc_slice_range CFSG.LeanEval.Ore.Th7.chk21a chk21a_ 0 24

#kc_forall_tree chk21a_all (fun k => CFSG.LeanEval.Ore.Th7.chk21a k = true) 24
  CFSG.LeanEval.Ore.Th7.chk21a_

theorem pow21a : powOK 1 18 = true := by decide +kernel

theorem len21a : S21a.length = 21 := by decide +kernel

/-- `x = el7 1` has the packed order data `x^21 = 1`, `x^3 ≠ 1`, `x^7 ≠ 1`. -/
@[expose] noncomputable def ordOK (u : ℕ) : Bool :=
  strictF (Wm u) fun Z =>
    Nat.beq (powB ThS.c ThS.rm ThS.ONE Z 21 6) ThS.ONE &&
      neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 3 6) ThS.ONE &&
      neB ThS.c ThS.rm ThS.ONE (powB ThS.c ThS.rm ThS.ONE Z 7 6) ThS.ONE

theorem ord21a_ok : ordOK 1 = true := by decide +kernel

theorem orderOf_el7_of_ordOK (u : ℕ) (hu : u < 1176) (h : ordOK u = true) : orderOf (el7 u) = 21 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold ordOK at h
  rw [strictF_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h21, h3⟩, h7⟩ := h
  have h21' := Nat.eq_of_beq_eq_true h21
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ?_ ?_
  · apply mat_inj
    rw [mat_pow, el7_mat' u hu, ← pkMat_powB hk _ _ 6 (by norm_num), h21', mat_one,
      pkMat_one hk]
  · intro p hp hpd
    have : p = 3 ∨ p = 7 := by
      have h21d : p ∣ 3 * 7 := hpd
      rcases (Nat.Prime.dvd_mul hp).1 h21d with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).1 h
    rcases this with rfl | rfl
    · intro e
      have e' := congrArg (fun g : J => 𝕄 g) e
      simp only [mat_pow, el7_mat' u hu, mat_one] at e'
      rw [← pkMat_powB hk _ _ 6 (by norm_num), ← pkMat_one hk] at e'
      exact neB_sound hk h7 e'
    · intro e
      have e' := congrArg (fun g : J => 𝕄 g) e
      simp only [mat_pow, el7_mat' u hu, mat_one] at e'
      rw [← pkMat_powB hk _ _ 6 (by norm_num), ← pkMat_one hk] at e'
      exact neB_sound hk h3 e'

/-- Th, class 21a: `el7 1` has order `21` and centraliser of order at most `21`. -/
theorem Th_cent_21a :
    orderOf (el7 1) = 21 ∧ Nat.card (Subgroup.centralizer ({el7 1} : Set J)) ≤ 21 := by
  refine ⟨orderOf_el7_of_ordOK 1 (by norm_num) ord21a_ok, ?_⟩
  have h := card_centralizer_el7_le 1 18 (by norm_num) (by norm_num) pow21a S21a chk21a_all
  rwa [len21a] at h

end CFSG.LeanEval.Ore.Th7
