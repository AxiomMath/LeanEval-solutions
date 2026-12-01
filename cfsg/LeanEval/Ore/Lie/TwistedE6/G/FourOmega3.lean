module

public import LeanEval.Ore.Lie.TwistedE6.G.FourOmega2

/-!
# ²E₆(4): the inverter `ω`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k]

theorem z_Om_z (ν : kˣ) (hν3 : ν ^ 3 = 1) :
    HL (levList0 ν) * Om k sbE * HL (levList0 ν) = Om k sbE := by
  apply e6Data_valid.endo_injective k
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, endo_Om]
  refine ext_single fun a => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, endo_z_single, map_smul, nProd_single, map_smul,
    map_smul, endo_z_single]
  have h3 : ∃ m : ℤ, Lz a + Lz (spW sbE a).1 = 3 * m := by
    refine ⟨(Lz a + Lz (spW sbE a).1) / 3, ?_⟩
    have := lz_inv_mod a
    omega
  obtain ⟨m, hm⟩ := h3
  have hprod : ((ν ^ Lz a : kˣ) : k) * ((ν ^ Lz (spW sbE a).1 : kˣ) : k) = 1 := by
    rw [← Units.val_mul, ← zpow_add, hm, zpow_mul]
    simp [hν3]
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination ((spW sbE a).2 : k) * hprod

variable {θ : k →+* k} [Finite k]

/-- **The inverter `ω`** for `²E₆(4)` node 0 (valid for every finite `k`, `θ` an involution):
inverts the central torus element `z = HL (levList0 ν)` (`ν³ = 1`) and commutes with `su6Hom`. -/
theorem four_omega (ν : kˣ) (hν3 : ν ^ 3 = 1) (z : fixedGroup k θ)
    (hz : (z : e6Data_valid.minGroup k) = HL (levList0 ν)) :
    ∃ ω : fixedGroup k θ, ω * z * ω⁻¹ = z⁻¹ ∧ ∀ f : SU6 θ, ω * su6Hom θ f = su6Hom θ f * ω := by
  refine ⟨omegaB θ, ?_, fun f => ?_⟩
  · apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, val_omegaB, hz]
    rw [mul_inv_eq_iff_eq_mul]
    have h := z_Om_z (k := k) ν hν3
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
    exact h
  · apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, val_omegaB, su6Hom_val]
    have h := omegaB_su6phi (k := k) (f : SL(6, k))
    rwa [mul_inv_eq_iff_eq_mul] at h

end CFSG.LeanEval.Ore.TwistedE6Core
