module

public import LeanEval.Ore.Sporadic.MHmat.MEval

/-!
# M3B P13: the action of `h ∈ Hmat` on `Qmat/⟨xmat⟩ = L2` is the matrix of `θ h`

For `h : HmatG` and `e : QmatG`, `ψ(h e h⁻¹) = U_h (ψ e)`, where `U_h : L2 → L2` is the image of
`θ h ∈ Co1` in `Hvis ⊂ GL(L2)` (`co1EquivHvis`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint CFSG.Monster.Existence
  CFSG.Monster.Spin CFSG.Monster.SpinLattice CFSG.Monster.Griess CFSG.Monster.ScalarKernel
  CFSG.Monster.Existence.Co1Bridge CFSG.Monster.VisQuot CFSG.Monster.VisCert CFSG.Monster.ScalarKernel
  CFSG.LeanEval.Ore.M

/-- the linear map of `θ h` on `L2` -/
@[expose] noncomputable def Uh (h : HmatG) : L2 →ₗ[ZMod 2] L2 :=
  ((co1EquivHvis (thetaM h) : Hvis) : GLV)

theorem Uh_action (h : HmatG) (e : QmatG) (he : (h : Gmat) * (e : Gmat) * (h : Gmat)⁻¹ ∈ QmatG) :
    Multiplicative.toAdd (psiM ⟨(h : Gmat) * (e : Gmat) * (h : Gmat)⁻¹, he⟩) =
      Uh h (Multiplicative.toAdd (psiM e)) := by
  obtain ⟨h, hh⟩ := h
  have hH : (h : SpaceB ≃ₗ[ℚ] SpaceB) ∈ Hmat := Subgroup.mem_subgroupOf.1 hh
  obtain ⟨p, hp⟩ := mem_Gvis.1 hH
  have hg : h = gP p := Subtype.ext hp.symm
  subst hg
  obtain ⟨u, hu⟩ : ∃ u : Hvis, (u : GLV) = modTwoUnit p.1.2 :=
    ⟨visQuotEquivHvis (QuotientGroup.mk (⟨thetaEquiv p, thetaEquiv_mem_Gvis p⟩ : Gvis)),
      visQuotEquivHvis_mk_theta p⟩
  have hth : thetaM ⟨gP p, hh⟩ = co1EquivHvis.symm u := thetaM_gP p u hu.symm
  have := toAdd_psiM_conj p e he
  rw [this]
  unfold Uh
  rw [hth, MulEquiv.apply_symm_apply, hu]
  rfl

end CFSG.LeanEval.Ore.M3B
