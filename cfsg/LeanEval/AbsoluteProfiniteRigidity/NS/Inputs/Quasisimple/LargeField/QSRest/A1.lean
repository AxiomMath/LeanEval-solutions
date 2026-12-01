module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Goal
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A1.SL2
public import CFSG.Adapters.LinearCatalog
public import CFSG.LieType.Steinberg.CentralExt.SL2CentrallyClosed
public import CFSG.Adapters.SpecialLinearPerfect

/-!
# Leaf `A1`: `PSL₂(q)`, `q ≥ 4`

`SL₂(K)` is centrally closed for `|K| ≥ 5`, `≠ 9` (`sl2_exists_section_of_central`) and perfect for
`|K| ≥ 4`; `A1.sl2_autCover` supplies `AutCover`, and the cover `SL₂ ↠ PSL₂ ≃* d.Group` descends it.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open TauCeti Matrix

universe u

theorem qsr_leaf_A1 : QSRGoal.{u} (fun d => ∃ q, d.1 = .A 1 q) := by
  obtain ⟨K₀, M, h⟩ := A1.sl2_autCover
  refine ⟨max 9 K₀, M, fun d ⟨q, hq⟩ hK S _ _ hS e => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hq
  subst hq
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) =
      ValidLieTypeIndex.fieldOrder ⟨.A 1 q, hv⟩ := by
    rw [GaloisField.card _ _ q.exponent_pos.ne']
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, PrimePower.card_def]
  have hK' : max 9 K₀ < Nat.card (GaloisField q.p q.exponent) := by rw [hcard]; exact hK
  have hK9 : 9 < Nat.card (GaloisField q.p q.exponent) := lt_of_le_of_lt (le_max_left _ _) hK'
  let e0 := CFSG.ClassicalModels.linearCatalogCandidateEquivPSL 1 q hv
  let qh : SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent) →* ValidLieTypeIndex.Group ⟨.A 1 q, hv⟩ :=
    e0.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center _))
  have c0 : CenClosed.{0} (SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) :=
    fun E _ _ π hπ hk => CFSG.LieType.Steinberg.CentralExt.SL2Closed.sl2_exists_section_of_central
      (by omega) (by omega) hπ hk
  have hperf : Group.IsPerfect (SpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) :=
    CFSG.ClassicalModels.specialLinear_isPerfect_two_of_four_le_card _ (by omega)
  refine qsr_autCover_of_centralCover hperf qh ?_ ?_ c0 c0.lift
    (h _ (lt_of_le_of_lt (le_max_right _ _) hK')) hS e
  · exact e0.symm.surjective.comp (QuotientGroup.mk'_surjective _)
  · intro g hg
    have : e0.symm (QuotientGroup.mk' (Subgroup.center _) g) = 1 := hg
    rw [map_eq_one_iff _ e0.symm.injective] at this
    exact (QuotientGroup.eq_one_iff g).1 this

end NikolovSegal.Quasisimple.LargeField.QSRest
