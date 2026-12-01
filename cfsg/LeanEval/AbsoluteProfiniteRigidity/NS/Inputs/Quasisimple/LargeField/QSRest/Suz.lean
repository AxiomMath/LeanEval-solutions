module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Suz
public import CFSG.LieType.Steinberg.CentralExt.SuzukiMultiplier

/-!
# Leaf `Suz`: `Sz(2^{2m+1})`

`Sz(q)` is centrally closed for `m ≥ 2` (`SuzukiClosed.suzuki_exists_section`); `sr_Suz_autCover`
gives `AutCover` for the simple group.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti

universe u

theorem qsr_leaf_Suz : QSRGoal.{u} (fun d => ∃ m, d.1 = .suzuki m) := by
  obtain ⟨K₀, M, h⟩ := SR.sr_Suz_autCover
  refine ⟨max K₀ 8, M, fun d hd hK S _ _ hS e => ?_⟩
  have hE := h d hd (lt_of_le_of_lt (le_max_left _ _) hK)
  have hnab := lie_isNonabSimple d
  haveI := hnab.1
  haveI := hnab.2.1
  obtain ⟨d, hv⟩ := d
  obtain ⟨m, hm⟩ := hd
  simp only at hm
  subst hm
  have hm2 : 2 ≤ m := by
    have h1 : ValidLieTypeIndex.fieldOrder ⟨.suzuki m, hv⟩ = 2 ^ (2 * m + 1) := by
      simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_suzuki]
    by_contra hlt
    have : m ≤ 1 := by omega
    have : 2 ^ (2 * m + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let f := CFSG.BenderSuzuki.Catalog.groupEquivSuzukiMatrixGroup hv
  have c0 : CenClosed.{0} (ValidLieTypeIndex.Group ⟨.suzuki m, hv⟩) :=
    CenClosed.of_mulEquiv f.symm (fun E _ _ π hπ hk =>
      CFSG.LieType.Steinberg.CentralExt.SuzukiClosed.suzuki_exists_section hm2 hπ hk)
  exact qsr_autCover_of_simple_closed hnab.2.2 c0 c0.lift hE hS e

end NikolovSegal.Quasisimple.LargeField.QSRest
