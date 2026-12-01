module

public import CFSG.Monster.Tri.GmatF1Type
public import CFSG.Monster.B.Final.PinnedBOrder

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000

namespace CFSG.LeanEval.Ore.BM

open CFSG.Monster CFSG.Monster.B CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence
  CFSG.Monster.GMS CFSG.Blueprint
open scoped commutatorElement

/-- `Cbar ≃* B`: `Sbp = Cbarᵐᵒᵖ ≃* B` (corpus), and `Cbar ≃* Cbarᵐᵒᵖ` by inversion. -/
@[expose] noncomputable def cbarEquivB : Cbar ≃* NativeSporadic.B :=
  (MulEquiv.inv' Cbar).trans
    pinned_B_explicit_native_isomorphism_simplicity_and_order.2.1.choose.symm

/-- The bridge `C_Gmat(tStar) → B`. -/
@[expose] noncomputable def πB : ↥(cent tGmat) →* NativeSporadic.B :=
  (cbarEquivB : Cbar →* NativeSporadic.B).comp centToCbar

theorem πB_surj : Function.Surjective πB :=
  cbarEquivB.surjective.comp centToCbar_surjective

theorem πB_ker : πB.ker = Subgroup.zpowers
    (⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩ :
      ↥(cent tGmat)) := by
  have h : πB.ker = centToCbar.ker := by
    ext x
    simp [πB]
  rw [h]
  ext x
  rw [MonoidHom.mem_ker]
  change kappa (centEquivCgen x) = 1 ↔ _
  rw [← MonoidHom.mem_ker, ker_kappa, Zstar, ← centEquivCgen_self]
  simp only [Subgroup.mem_zpowers_iff, ← map_zpow, EmbeddingLike.apply_eq_iff_eq]

theorem πB_commutator {g : ↥(cent tGmat)}
    (hg : g ∈ commutatorSet ↥(cent tGmat)) :
    πB g ∈ commutatorSet NativeSporadic.B := by
  obtain ⟨a, b, rfl⟩ := hg
  exact ⟨πB a, πB b, by simp [commutatorElement_def]⟩

/-- Every commutator of `B` is the image of a commutator of `C`. -/
theorem πB_commutator_lift {b : NativeSporadic.B} (hb : b ∈ commutatorSet NativeSporadic.B) :
    ∃ g ∈ commutatorSet ↥(cent tGmat), πB g = b := by
  obtain ⟨x, y, hxy⟩ := hb
  obtain ⟨a, ha⟩ := πB_surj x
  obtain ⟨c, hc⟩ := πB_surj y
  refine ⟨⁅a, c⁆, ⟨a, c, rfl⟩, ?_⟩
  rw [← hxy, ← ha, ← hc]
  simp [commutatorElement_def]

end CFSG.LeanEval.Ore.BM
