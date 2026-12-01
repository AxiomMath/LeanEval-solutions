module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeomSpec

set_option maxSynthPendingDepth 3

/-!
# The base ring of a chart is smooth of dimension one

For a chart `Spec Ab ↪ U ↪ Cb` of the curve `Cb`, `Ab` is smooth of relative dimension one over `k`,
hence `K ⊗_k Ab` is smooth over `K` and `L ⊗_k Ab` has dimension `≤ 1` for every field extension `L/k`
(the inputs `DimLE1`, `Algebra.Smooth K (K ⊗ Ab)` of the relative Weil extension).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open KLOS.Neron.Spec.G
open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Descent.G.WE2

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

theorem smoothRelDim_chart (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k Ab))) := by
  haveI := h.isOpenImmersion
  haveI := h.cbSmooth
  haveI : SmoothOfRelativeDimension (0 + (0 + 1)) (c.ι ≫ j ≫ cb) := inferInstance
  have e : c.ι ≫ j ≫ cb = Spec.map (CommRingCat.ofHom (algebraMap k Ab)) := c.comp
  rw [e] at this
  simpa using this

theorem smooth_chart (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab) :
    Algebra.Smooth k Ab := by
  haveI := smoothRelDim_chart h c
  haveI : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k Ab))) :=
    SmoothOfRelativeDimension.smooth 1 _
  have := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp this
  exact RingHom.smooth_algebraMap.mp this

theorem smooth_baseChange_chart (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab)
    (K : Type u) [Field K] [Algebra k K] : Algebra.Smooth K (K ⊗[k] Ab) := by
  haveI := smooth_chart h c
  infer_instance

theorem dimLE1_chart (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab) : DimLE1 k Ab := by
  refine ⟨fun L _ _ => ?_⟩
  haveI := smoothRelDim_chart h c
  let q := Spec.map (CommRingCat.ofHom (algebraMap k Ab))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
  haveI := KLOS.Neron.Spec.DegConst.smoothOfRelativeDimension_snd q g
  have h1 := KLOS.Neron.Spec.DegConst.topologicalKrullDim_le_one_of_smooth (pullback.snd q g)
  have h2 : topologicalKrullDim (pullback q g : Scheme.{u}) = ringKrullDim (Ab ⊗[k] L) := by
    rw [IsHomeomorph.topologicalKrullDim_eq _ (pullbackSpecIso k Ab L).hom.homeomorph.isHomeomorph]
    exact KLOS.AV.topologicalKrullDim_spec _
  have h3 : ringKrullDim (L ⊗[k] Ab) = ringKrullDim (Ab ⊗[k] L) :=
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm k L Ab).toRingEquiv
  rw [h3, ← h2]
  exact h1

end KLOS.Descent.G.WE2

end
