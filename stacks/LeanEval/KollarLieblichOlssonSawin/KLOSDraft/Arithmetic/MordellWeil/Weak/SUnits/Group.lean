module

public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# `units_fg` for number fields: group-theoretic lemmas
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.SUnits

theorem moduleFinite_iff {G : Type*} [CommGroup G] :
    Module.Finite ℤ (Additive G) ↔ Group.FG G := by
  rw [Module.Finite.iff_addGroup_fg]
  exact GroupFG.iff_add_fg.symm

/-- Injective homomorphism into a f.g. commutative group. -/
theorem fg_of_injective {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (hφ : Function.Injective φ) (hH : Group.FG H) : Group.FG G := by
  haveI : Module.Finite ℤ (Additive H) := moduleFinite_iff.2 hH
  haveI : Module.Finite ℤ (Additive G) :=
    Module.Finite.of_injective (MonoidHom.toAdditive φ).toIntLinearMap hφ
  exact moduleFinite_iff.1 inferInstance

/-- Extension of f.g. commutative groups. -/
theorem fg_of_ker {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (hH : Group.FG H) (hk : Group.FG φ.ker) : Group.FG G := by
  haveI : Module.Finite ℤ (Additive H) := moduleFinite_iff.2 hH
  rw [← moduleFinite_iff, Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (MonoidHom.toAdditive φ).toIntLinearMap ?_ ?_
  · exact IsNoetherian.noetherian _
  · rw [inf_of_le_right le_top, AddMonoidHom.coe_toIntLinearMap_ker, MonoidHom.coe_toAdditive_ker,
      Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup,
      ← AddGroup.fg_iff_addSubgroup_fg]
    exact GroupFG.iff_add_fg.1 hk

/-- A subgroup of a f.g. commutative group is f.g. -/
theorem fg_subgroup {G : Type*} [CommGroup G] [Group.FG G] (H : Subgroup G) : Group.FG H :=
  fg_of_injective H.subtype Subtype.val_injective inferInstance

end KLOS.MordellWeil.Weak.SUnits
end
