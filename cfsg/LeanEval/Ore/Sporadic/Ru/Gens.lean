module

public import LeanEval.Ore.Sporadic.CertKitFast.Pack
public import CFSG.Certificates.Kernel.Spor.RawOrbHead
public import Certificates.Kernel.SporSch.Ru.Gens
public import CFSG.Sporadic.Schreier.RuReps
public import CFSG.Sporadic.Schreier.RuDefs

/-!
# Ru on 4060 points: packed generator codes of the corpus tables `ruArr4060 0/1`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.RuS

open Equiv CFSG.Monster.B.Co2 CFSG.Sporadic.RuSchreier CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb CFSG.KC.Enum
  CertificateChecks.KernelSporSch

/-- `Ci` is the packed inverse of `C`. -/
@[expose] def chkInv (C Ci : ℕ) : Bool :=
  (List.range 4060).all fun i => pg 12 (mask 12) Ci (pg 12 (mask 12) C i) == i

theorem prep_inv (C Ci : ℕ) (σ : Perm (Fin 4060)) (hC : PRep 4060 12 C σ)
    (h : chkInv C Ci = true) : PRep 4060 12 Ci σ⁻¹ := by
  intro x
  unfold chkInv at h
  set y := σ⁻¹ x with hy
  have hx : σ y = x := by simp [hy]
  have := (List.all_eq_true.1 h) y.1 (List.mem_range.2 y.2)
  rw [beq_iff_eq] at this
  have hCy : pg 12 (mask 12) C y.1 = x.1 := by rw [hC y, hx]
  rw [← hCy]
  exact this

theorem prep_of' {a : Array ℕ} {P : ℕ} {g : Perm (Fin 4060)}
    (ha : a = unpack 4060 12 P) (h : Rep 4060 a g) : PRep 4060 12 P g := by
  intro x
  rw [← h x, ha, unpack_get x.2]

theorem prep_A0 : PRep 4060 12 RuG.A0 ruA0 := prep_of' RuG.a0_eq rep_ruA0

theorem prep_A1 : PRep 4060 12 RuG.A1 ruA1 := prep_of' RuG.a1_eq rep_ruA1

end CFSG.LeanEval.Ore.RuS
