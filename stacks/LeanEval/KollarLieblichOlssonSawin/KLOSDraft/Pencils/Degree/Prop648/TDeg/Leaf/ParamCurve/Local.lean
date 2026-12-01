module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Residue

set_option maxSynthPendingDepth 3

/-!
# Closed points of a proper regular curve `Γ/k` and valuation subrings of `K(Γ)`

For `Γ` integral, locally noetherian, normal, of dimension one and proper over `k`:
* the stalk at a closed point is a DVR;
* proper valuation subrings of `K(Γ)` containing `k` are exactly the local rings at closed points
  (Stacks `BombieriStepanov.exists_curvePlace_mem_iff`);
* distinct closed points have distinct local rings (separatedness).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ] {k : Type u}
  [Field k]

/-- The stalk of a normal noetherian integral scheme at a point of codimension one is a DVR. -/
theorem isDVR_stalk_of_coheight_one {x : Γ} (hx : Order.coheight x = 1) :
    IsDiscreteValuationRing (Γ.presheaf.stalk x) := by
  haveI : IsDomain (Γ.presheaf.stalk x) := (isNormalScheme_of_isNormal Γ x).1
  haveI : IsIntegrallyClosed (Γ.presheaf.stalk x) := (isNormalScheme_of_isNormal Γ x).2
  haveI : Ring.KrullDimLE 1 (Γ.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  haveI : IsNoetherianRing (Γ.presheaf.stalk x) := inferInstance
  haveI : IsLocalRing (Γ.presheaf.stalk x) := inferInstance
  have hnf : ¬ IsField (Γ.presheaf.stalk x) := by
    intro hF
    have h0 := ringKrullDim_stalk_eq_coheight x
    rw [hx, ringKrullDim_eq_zero_of_isField hF] at h0
    simp at h0
  have T := IsDiscreteValuationRing.TFAE (Γ.presheaf.stalk x) hnf
  have h3 : IsIntegrallyClosed (Γ.presheaf.stalk x) ∧
      ∃! P : Ideal (Γ.presheaf.stalk x), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨inferInstance, IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
    · exact IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
    · have hmax := (Ring.krullDimLE_one_iff_of_isPrime_bot (R := Γ.presheaf.stalk x)).mp
        inferInstance P hP.1 hP.2
      exact IsLocalRing.eq_maximalIdeal hmax
  exact (T.out 4 1 (by simp) (by simp)).mp h3

theorem isCurve_of_proper (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ] (hdim : topologicalKrullDim Γ = 1) : IsCurve k gΓ :=
  { topologicalKrullDim_eq_one := hdim }

/-- **Proper valuation subrings of `K(Γ)` containing `k` are local rings at closed points.** -/
theorem exists_closed_of_valuationSubring (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ] (hdim : topologicalKrullDim Γ = 1)
    (V : ValuationSubring Γ.functionField)
    (hk : ∀ c : k, (fieldToStalk gΓ (genericPoint Γ)).hom c ∈ V) (hV : V ≠ ⊤) :
    ∃ P : CodimOne Γ, ∀ f : Γ.functionField,
      f ∈ V ↔ f ∈ RingHom.range (algebraMap (Γ.presheaf.stalk P.1) Γ.functionField) := by
  haveI := isCurve_of_proper gΓ hdim
  obtain ⟨P, hP⟩ := Stacks.BombieriStepanov.exists_curvePlace_mem_iff gΓ
    (fun x hx => isDVR_stalk_of_coheight_one hx) V hk hV
  exact ⟨P, fun f => (hP f).trans Iff.rfl⟩

/-- **A closed point is determined by its local ring** (separatedness of `Γ`). -/
theorem eq_of_range_eq (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ] {s t : CodimOne Γ}
    (h : RingHom.range (algebraMap (Γ.presheaf.stalk s.1) Γ.functionField) =
      RingHom.range (algebraMap (Γ.presheaf.stalk t.1) Γ.functionField)) : s = t := by
  haveI := isDVR_stalk_of_coheight_one s.2
  haveI := isDVR_stalk_of_coheight_one t.2
  exact Subtype.ext (Stacks.BombieriStepanov.eq_of_forall_algebraMap_iff gΓ fun f => by
    have := SetLike.ext_iff.1 h f
    exact this)

/-- The constants `k ⊂ K(Γ)` lie in every local ring. -/
theorem algebraMap_mem_range (gΓ : Γ ⟶ Spec (.of k)) (t : Γ) (c : k) :
    @algebraMap k Γ.functionField _ _ (KLOS.functionFieldAlgebra gΓ) c ∈
      RingHom.range (algebraMap (Γ.presheaf.stalk t) Γ.functionField) :=
  ⟨(fieldToStalk gΓ t).hom c,
    (Stacks.BombieriStepanov.algebraMap_functionFieldAlgebra gΓ t c).symm⟩

/-- The local ring at a closed point is a proper subring of `K(Γ)`. -/
theorem range_stalk_ne_top (t : CodimOne Γ) :
    RingHom.range (algebraMap (Γ.presheaf.stalk t.1) Γ.functionField) ≠ ⊤ := by
  haveI := isDVR_stalk_of_coheight_one t.2
  intro h
  refine IsDiscreteValuationRing.not_isField (Γ.presheaf.stalk t.1) ?_
  have hb : Function.Bijective (algebraMap (Γ.presheaf.stalk t.1) Γ.functionField) :=
    ⟨IsFractionRing.injective _ _, fun g => by
      have : g ∈ RingHom.range (algebraMap (Γ.presheaf.stalk t.1) Γ.functionField) := by
        rw [h]; trivial
      exact this⟩
  exact (RingEquiv.ofBijective _ hb).toMulEquiv.isField (Field.toIsField _)

end KLOS.Pencil.ParamCurve

end
