module

public import LeanEval.Ore.Sporadic.MHmat.MXData
public import CFSG.Monster.B.Short.AxisAction
public import CFSG.Monster.Visible.Pair

/-!
# M H-Hmat: conjugation by `thetaEquiv p` on `Qmat/Z` is `modTwoEnd p.2` on `L2`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.Monster.ScalarKernel

/-- `thetaEquiv p` as an element of `Gmat` -/
@[expose] noncomputable def gP (p : Pvis) : Gmat :=
  ⟨thetaEquiv p, Hmat_le_Gmat (thetaEquiv_mem_Gvis p)⟩

theorem gP_mem (p : Pvis) : gP p ∈ HmatG :=
  Subgroup.mem_subgroupOf.2 (thetaEquiv_mem_Gvis p)

theorem rhoM_of_coe (e : QmatG) (s : Q)
    (h : ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = rhoEquiv s⁻¹) : rhoM e = s := by
  have h1 : qToRho e = rhoN s⁻¹ := Subtype.ext (Subtype.ext h)
  show rhoQvisEquivQ' (qToRho e) = s
  rw [h1]
  rw [rhoQvisEquivQ'_rhoN, inv_inv]

theorem coe_eq_rho_inv (e : QmatG) :
    ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = rhoEquiv (rhoM e)⁻¹ := by
  obtain ⟨r, hr⟩ := mem_rhoQ.1 (Subgroup.mem_subgroupOf.1 e.2)
  have h : ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) = rhoEquiv (r⁻¹)⁻¹ := by
    rw [inv_inv]; exact hr.symm
  have := rhoM_of_coe e r⁻¹ h
  rw [this, inv_inv]
  exact hr.symm

theorem rhoM_conj (p : Pvis) (e : QmatG) (h : gP p * (e : Gmat) * (gP p)⁻¹ ∈ QmatG) :
    rhoM ⟨gP p * (e : Gmat) * (gP p)⁻¹, h⟩ = conjQ p (rhoM e) := by
  apply rhoM_of_coe
  show thetaEquiv p * ((e : Gmat) : SpaceB ≃ₗ[ℚ] SpaceB) * (thetaEquiv p)⁻¹ = _
  rw [coe_eq_rho_inv e, Visible.thetaEquiv_conj_rhoEquiv p, map_inv]

theorem toAdd_psiM_conj (p : Pvis) (e : QmatG) (h : gP p * (e : Gmat) * (gP p)⁻¹ ∈ QmatG) :
    Multiplicative.toAdd (psiM ⟨gP p * (e : Gmat) * (gP p)⁻¹, h⟩) =
      modTwoEnd p.1.2 (Multiplicative.toAdd (psiM e)) := by
  rw [psiM_apply, psiM_apply]
  have := rhoM_conj p e h
  change Multiplicative.toAdd (phi (QuotientGroup.mk (rhoM ⟨_, h⟩))) = _
  rw [this]
  exact phi_conjQ p _

end CFSG.LeanEval.Ore.M
