module

public import LeanEval.Ore.Sporadic.Suz.Gp
public import LeanEval.Ore.Sporadic.Suz.Data
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp
public import Certificates.Kernel.Sporadic.Suz.Text2306

/-!
# Suz on 1782 points: the generator facts of the certificate data
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.SuzS

open Equiv CFSG.Sporadic.SuzOddCore CFSG.Monster.B.Co2 CFSG.LeanEval.Ore.Sporadic
  CFSG.LeanEval.Ore.CertKitFast CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb
  CertificateChecks.KernelSpor.Suz2306

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- `C` is the packed code of the conjugate (by `5 ↔ 8`) of the packed permutation `B`. -/
@[expose] def chkConj (C B : ℕ) : Bool :=
  (List.range 1782).all fun i => pg 11 (mask 11) C i == sw (pg 11 (mask 11) B (sw i))

/-- `Ci` is the packed inverse of `C`. -/
@[expose] def chkInv (C Ci : ℕ) : Bool :=
  (List.range 1782).all fun i => pg 11 (mask 11) Ci (pg 11 (mask 11) C i) == i

theorem prep_b (B : ℕ) (t : Array ℕ) (σ : Perm (Fin 1782)) (hrep : Rep 1782 t σ)
    (ht : t = unpack 1782 11 B) : PRep 1782 11 B σ := by
  intro x
  rw [← hrep x, ht, unpack_get x.2]

theorem prep_conj (C B : ℕ) (σ : Perm (Fin 1782)) (hB : PRep 1782 11 B σ)
    (h : chkConj C B = true) : PRep 1782 11 C (ρ0 * σ * ρ0⁻¹) := by
  intro x
  unfold chkConj at h
  have := (List.all_eq_true.1 h) x.1 (List.mem_range.2 x.2)
  rw [beq_iff_eq] at this
  rw [this, conj_val]
  rw [hB ⟨sw x, sw_lt x x.2⟩]

theorem prep_inv (C Ci : ℕ) (σ : Perm (Fin 1782)) (hC : PRep 1782 11 C σ)
    (h : chkInv C Ci = true) : PRep 1782 11 Ci σ⁻¹ := by
  intro x
  unfold chkInv at h
  set y := σ⁻¹ x with hy
  have hx : σ y = x := by simp [hy]
  have := (List.all_eq_true.1 h) y.1 (List.mem_range.2 y.2)
  rw [beq_iff_eq] at this
  have hCy : pg 11 (mask 11) C y.1 = x.1 := by rw [hC y, hx]
  rw [← hCy]
  exact this

open CFSG.LeanEval.Ore.CertKitFast.Suz in
theorem chkA_true : chkConj data.CA B0 = true := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Suz in
theorem chkAi_true : chkInv data.CA data.CAi = true := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Suz in
theorem chkB_true : chkConj data.CB B1 = true := by decide +kernel
open CFSG.LeanEval.Ore.CertKitFast.Suz in
theorem chkBi_true : chkInv data.CB data.CBi = true := by decide +kernel

open CFSG.LeanEval.Ore.CertKitFast.Suz in
theorem suzGen : GenFacts data Gp Ag Bg where
  hmn := by decide
  closure := Gp_closure
  hA := prep_conj _ _ _ (prep_b _ _ _ rep_b0 b0Arr_eq) chkA_true
  hAi := prep_inv _ _ _ (prep_conj _ _ _ (prep_b _ _ _ rep_b0 b0Arr_eq) chkA_true) chkAi_true
  hB := prep_conj _ _ _ (prep_b _ _ _ rep_b1 b1Arr_eq) chkB_true
  hBi := prep_inv _ _ _ (prep_conj _ _ _ (prep_b _ _ _ rep_b1 b1Arr_eq) chkB_true) chkBi_true

end CFSG.LeanEval.Ore.SuzS
