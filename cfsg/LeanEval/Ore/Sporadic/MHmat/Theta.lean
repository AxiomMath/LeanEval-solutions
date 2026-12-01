module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Monster.Existence.TwoB

/-!
# HH-1: `thetaM : HmatG →* Co1`, onto with kernel `Qmat`

`Hmat = Gvis`, `Qmat = rhoQ`, and `Gvis ⧸ rhoQ ≃* Co1` (`Co1Bridge.visQuotEquivCo1`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Visible CFSG.Blueprint
  CFSG.Monster.Existence

/-- `Qmat` as a subgroup of `Gmat` -/
@[expose] noncomputable def QmatG : Subgroup Gmat := Qmat.subgroupOf Gmat

/-- `HmatG → Gvis` -/
@[expose] noncomputable def toGvis : HmatG →* Gvis where
  toFun h := ⟨(h.1 : Gmat).1, Subgroup.mem_subgroupOf.1 h.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- the quotient map `Hmat → Co1` -/
@[expose] noncomputable def thetaM : HmatG →* NativeSporadic.Co1 :=
  MonoidHom.comp (MulEquiv.toMonoidHom Co1Bridge.visQuotEquivCo1)
    (MonoidHom.comp (QuotientGroup.mk' (rhoQ.subgroupOf Gvis)) toGvis)

theorem thetaM_surjective : Function.Surjective thetaM := by
  intro c
  obtain ⟨q, rfl⟩ := Co1Bridge.visQuotEquivCo1.surjective c
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨⟨⟨y.1, Hmat_le_Gmat y.2⟩, Subgroup.mem_subgroupOf.2 y.2⟩, rfl⟩

theorem thetaM_eq_one (h : HmatG) : thetaM h = 1 ↔ ((h : Gmat) ∈ QmatG) := by
  show Co1Bridge.visQuotEquivCo1 (QuotientGroup.mk (toGvis h)) = 1 ↔ _
  rw [map_eq_one_iff _ (MulEquiv.injective _), QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rfl

end CFSG.LeanEval.Ore.M
