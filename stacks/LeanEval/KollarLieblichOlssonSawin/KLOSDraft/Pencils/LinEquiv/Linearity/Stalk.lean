module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

set_option maxSynthPendingDepth 3

/-!
# Stalks at codimension-one points of a normal scheme are valuation rings of `K(X)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem stalk_valuation (hX : IsNormalScheme X) (y : CodimOne X) (z : X.functionField)
    (hz : z ≠ 0) :
    z ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range ∨
      z⁻¹ ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range := by
  haveI := (hX y.1).2
  have hdim : ringKrullDim (X.presheaf.stalk y.1) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, y.2]; rfl
  haveI : Ring.KrullDimLE 1 (X.presheaf.stalk y.1) := by
    rw [Ring.krullDimLE_iff, hdim]; norm_num
  haveI : Ring.DimensionLEOne (X.presheaf.stalk y.1) :=
    ⟨fun {p} hp0 hpp => (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance) p hp0 hpp⟩
  haveI : IsDedekindDomain (X.presheaf.stalk y.1) := {}
  have hnf : ¬ IsField (X.presheaf.stalk y.1) := by
    intro h
    have := ringKrullDim_eq_zero_of_isField h
    rw [hdim] at this
    exact one_ne_zero this
  have hT := IsDiscreteValuationRing.TFAE (X.presheaf.stalk y.1) hnf
  haveI hV : ValuationRing (X.presheaf.stalk y.1) :=
    (hT.out 3 2 (by simp) (by simp)).mp (inferInstance : IsDedekindDomain (X.presheaf.stalk y.1))
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk y.1) z
  have hq0 : algebraMap (X.presheaf.stalk y.1) X.functionField (q : X.presheaf.stalk y.1) ≠ 0 := by
    have : (q : X.presheaf.stalk y.1) ≠ 0 := nonZeroDivisors.ne_zero hq
    simpa using this
  have hp0 : algebraMap (X.presheaf.stalk y.1) X.functionField p ≠ 0 := by
    intro h0; apply hz; rw [h0, zero_div]
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond p q
  · right
    refine ⟨c, ?_⟩
    have : algebraMap (X.presheaf.stalk y.1) X.functionField (q : X.presheaf.stalk y.1) =
        algebraMap _ _ p * algebraMap _ _ c := by rw [← map_mul, hc]
    rw [this] at hq0 ⊢
    field_simp
  · left
    refine ⟨c, ?_⟩
    have : algebraMap (X.presheaf.stalk y.1) X.functionField p =
        algebraMap _ _ (q : X.presheaf.stalk y.1) * algebraMap _ _ c := by rw [← map_mul, hc]
    rw [this]
    field_simp

theorem algebraMap_eq_germ {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (c : k) (x : X) :
    letI := functionFieldAlgebra f
    algebraMap k X.functionField c = algebraMap (X.presheaf.stalk x) X.functionField
      ((X.presheaf.germ ⊤ x trivial).hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) := by
  letI := functionFieldAlgebra f
  show _ = (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom _
  rw [← CommRingCat.comp_apply]
  erw [X.presheaf.germ_stalkSpecializes]
  rfl

theorem algebraMap_mem_range_stalk {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) (c : k)
    (x : X) :
    letI := functionFieldAlgebra f
    algebraMap k X.functionField c ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range :=
  ⟨_, (algebraMap_eq_germ f c x).symm⟩

end KLOS

end
