module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicV

set_option maxSynthPendingDepth 3

/-!
# `PicH4Beta`: the prime divisor `B_j ∩ V` of `V`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

/-- A codimension-one point `B` of the normal noetherian integral scheme `S` lies in the regular
locus `V` (its local ring is a DVR), and `divClassV V B` is the class of the corresponding prime
divisor `β` of `V`. -/
theorem exists_beta {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNoetherian S]
    (hnorm : ∀ x : S, IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) (V : S.Opens)
    (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] (Bj : CodimOne S) :
    ∃ β : CodimOne V.toScheme, V.ι β.1 = Bj.1 ∧ divClassV V Bj = ptClass β := by
  have : IsNormal S :=
    { stalk_isDomain := fun x => (hnorm x).1
      stalk_normal := fun x => by have := (hnorm x).2; infer_instance }
  have hdvr : IsDiscreteValuationRing (S.presheaf.stalk Bj.1) :=
    Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk Bj.2
  have hreg : Bj.1 ∈ (V : Set S) := by
    rw [hV]
    exact (inferInstance : IsRegularLocalRing (S.presheaf.stalk Bj.1))
  obtain ⟨y, hy⟩ : Bj.1 ∈ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact hreg
  have hc : Order.coheight y = 1 := by
    rw [← AlgebraicGeometry.coheight_eq_of_isOpenImmersion V.ι]
    exact hy ▸ Bj.2
  refine ⟨⟨y, hc⟩, hy, ?_⟩
  unfold divClassV ptClass
  congr 1
  apply Subtype.ext
  funext W
  rw [OpenWeilRestriction.restrictWeil_apply, OpenWeilRestriction.primeWeil_apply]
  by_cases h : W = codimOneEquivPrimeDivisor V.toScheme ⟨y, hc⟩
  · subst h
    have : OpenWeilRestriction.primeDivisorMap V.ι (codimOneEquivPrimeDivisor V.toScheme ⟨y, hc⟩)
        = codimOneEquivPrimeDivisor S Bj :=
      PrimeDivisor.genericPoint_injective (by
        rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
        simpa using hy)
    rw [this, if_pos rfl, PrimeDivisor.toWeilDivisor_val_self]
  · rw [PrimeDivisor.toWeilDivisor_val_of_ne h, if_neg]
    intro h'
    apply h
    apply OpenWeilRestriction.primeDivisorMap_injective V.ι
    rw [h']
    exact PrimeDivisor.genericPoint_injective (by
        rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
        simpa using hy.symm)

end KLOS.Lsim

end
