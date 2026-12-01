module

public import LeanEval.Ore.Sporadic.MHmat.MTable
public import CFSG.Monster.Existence.BabyW3Co1
import all CFSG.Monster.Existence.Co1Bridge
import all CFSG.Monster.Existence.BabyW3Co1

/-!
# M H-Hmat (HH-2): `thetaM` maps the lifts `A′, B′` to the Co1 seeds
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Existence.Co1Bridge CFSG.Monster.ScalarKernel CFSG.Monster.VisQuot
  CFSG.Monster.VisCert

/-- the first Co1 seed as an element of the native `Co1` -/
@[expose] noncomputable def seedA : NativeSporadic.Co1 :=
  co1EquivJ24.symm ⟨gA24, Subgroup.subset_closure (by simp)⟩

/-- the second Co1 seed as an element of the native `Co1` -/
@[expose] noncomputable def seedB : NativeSporadic.Co1 :=
  co1EquivJ24.symm ⟨gB24, Subgroup.subset_closure (by simp)⟩

theorem coe_seedA : (seedA : Matrix (Fin 24) (Fin 24) (ZMod 2)) = aMat := by
  have := co1EquivJ24_val seedA
  simp only [seedA, MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem coe_seedB : (seedB : Matrix (Fin 24) (Fin 24) (ZMod 2)) = bMat := by
  have := co1EquivJ24_val seedB
  simp only [seedB, MulEquiv.apply_symm_apply] at this
  exact this.symm

theorem co1EquivHvis_seedA : ((co1EquivHvis seedA : Hvis) : GLV) = u1 := by
  show ((jEquivHvis (co1EquivJ24 seedA)) : GLV) = u1
  simp only [seedA, MulEquiv.apply_symm_apply]
  exact conjHom_gA24

theorem co1EquivHvis_seedB : ((co1EquivHvis seedB : Hvis) : GLV) = u2 := by
  show ((jEquivHvis (co1EquivJ24 seedB)) : GLV) = u2
  simp only [seedB, MulEquiv.apply_symm_apply]
  exact conjHom_gB24

theorem thetaM_gP (p : Pvis) (u : Hvis) (hu : modTwoUnit p.1.2 = (u : GLV)) :
    thetaM ⟨gP p, gP_mem p⟩ = co1EquivHvis.symm u := by
  apply co1EquivHvis.injective
  rw [MulEquiv.apply_symm_apply]
  show co1EquivHvis (visQuotEquivCo1 (QuotientGroup.mk (toGvis ⟨gP p, gP_mem p⟩))) = u
  show co1EquivHvis (co1EquivHvis.symm (visQuotEquivHvis (QuotientGroup.mk
    (⟨thetaEquiv p, thetaEquiv_mem_Gvis p⟩ : Gvis)))) = u
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext ((visQuotEquivHvis_mk_theta p).trans hu)

theorem thetaM_gH0_zero : thetaM (gH0 0) = seedA := by
  have h := thetaM_gP lift1 ⟨Co1Bridge.u1, u1_mem_Hvis⟩ lift1_spec
  show thetaM ⟨gP lift1, gP_mem lift1⟩ = seedA
  rw [h]
  apply co1EquivHvis.injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext co1EquivHvis_seedA.symm

theorem thetaM_gH0_one : thetaM (gH0 1) = seedB := by
  have h := thetaM_gP lift2 ⟨Co1Bridge.u2, u2_mem_Hvis⟩ lift2_spec
  show thetaM ⟨gP lift2, gP_mem lift2⟩ = seedB
  rw [h]
  apply co1EquivHvis.injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext co1EquivHvis_seedB.symm

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

theorem QmatG_le_HmatG : QmatG ≤ HmatG := fun x hx =>
  Subgroup.mem_subgroupOf.2 (Qmat_le_Hmat (Subgroup.mem_subgroupOf.1 hx))

theorem xdataM0_gH (k : Fin 2) : xdataM0.gH k = ((gH0 k : HmatG) : Gmat) * (preM2 gH0 MActionTable_gH0).e k :=
  (preM2 gH0 MActionTable_gH0).toXData_gH k

theorem eM_mem (k : Fin 2) : (preM2 gH0 MActionTable_gH0).e k ∈ QmatG :=
  (preM2 gH0 MActionTable_gH0).e_mem k

theorem gHM_mem (k : Fin 2) : xdataM0.gH k ∈ HmatG := by
  rw [xdataM0_gH]
  exact HmatG.mul_mem (gH0 k).2 (QmatG_le_HmatG (eM_mem k))

/-- **HH-2.** the generators `gH` of `xdataM0` map to the Co1 seeds -/
theorem thetaM_gHM (k : Fin 2) : thetaM ⟨xdataM0.gH k, gHM_mem k⟩ = thetaM (gH0 k) := by
  have h : (⟨xdataM0.gH k, gHM_mem k⟩ : HmatG) =
      gH0 k * ⟨(preM2 gH0 MActionTable_gH0).e k, QmatG_le_HmatG (eM_mem k)⟩ :=
    Subtype.ext (xdataM0_gH k)
  have h2 : thetaM ⟨(preM2 gH0 MActionTable_gH0).e k, QmatG_le_HmatG (eM_mem k)⟩ = 1 :=
    (thetaM_eq_one _).2 (eM_mem k)
  rw [h, map_mul, h2, mul_one]

theorem thetaM_gHM_zero : thetaM ⟨xdataM0.gH 0, gHM_mem 0⟩ = seedA :=
  (thetaM_gHM 0).trans thetaM_gH0_zero

theorem thetaM_gHM_one : thetaM ⟨xdataM0.gH 1, gHM_mem 1⟩ = seedB :=
  (thetaM_gHM 1).trans thetaM_gH0_one

end CFSG.LeanEval.Ore.M
