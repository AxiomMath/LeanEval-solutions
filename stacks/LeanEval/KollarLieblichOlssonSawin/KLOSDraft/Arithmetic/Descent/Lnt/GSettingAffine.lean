module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DimensionZeroWeights

set_option maxSynthPendingDepth 3

/-!
# `GSetting` from an affine curve

For a smooth affine curve `cU : U ⟶ Spec k` over a perfect field `k`, with its smooth projective
compactification `j : U ⟶ Cb` (`exists_smooth_isProjectiveMorphism_compactification_of_perfectField`),
and a family `π : T ⟶ U` smooth projective of relative dimension one with geometrically connected
fibres, we obtain a `GSetting k Cb U T cb j π` with `j ≫ cb = cU`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

/-- **`GSetting` of an affine curve.** -/
theorem GSetting.exists_of_affineCurve {k : Type u} [Field k] [PerfectField k] {U T : Scheme.{u}}
    (cU : U ⟶ Spec (.of k)) [IsCurve k cU] [IsAffine U] (hreg : IsRegular U) {π : T ⟶ U}
    (hsm : SmoothOfRelativeDimension 1 π) (hproj : IsProjectiveMorphism π)
    (hconn : GeomConnectedFibres π) :
    ∃ (Cb : Scheme.{u}) (cb : Cb ⟶ Spec (.of k)) (j : U ⟶ Cb), j ≫ cb = cU ∧
      GSetting k Cb U T cb j π := by
  obtain ⟨-, Y, q, j, hj, hjq, hcurve, hprojq, -, hsmq, -, -⟩ :=
    exists_smooth_isProjectiveMorphism_compactification_of_perfectField k cU hreg
  haveI := hj
  haveI := hcurve
  haveI := hsmq
  haveI : Nonempty U := inferInstance
  refine ⟨Y, q, j, hjq, inferInstance, smoothOfRelativeDimension_one_of_isCurve k q, hprojq, hj,
    inferInstance, ?_, hsm, hproj, hconn⟩
  intro hsurj
  haveI : Surjective j := ⟨hsurj⟩
  haveI : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨hj, inferInstance⟩
  haveI : IsProper q := isProper_of_isProjectiveMorphism q hprojq
  haveI : IsProper cU := by rw [← hjq]; infer_instance
  haveI : IsAffineHom cU := inferInstance
  haveI : IsFinite cU := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have h0 := Stacks.EtaleCohomology.topologicalKrullDim_le_zero_of_isFinite cU
  have h1 := IsCurve.topologicalKrullDim_eq_one (f := cU)
  rw [h1] at h0
  exact absurd h0 (by norm_num)

end KLOS.Descent.Lnt

end
