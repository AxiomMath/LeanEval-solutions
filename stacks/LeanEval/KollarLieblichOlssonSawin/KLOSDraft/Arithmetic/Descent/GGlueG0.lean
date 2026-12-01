module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCMap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB

set_option maxSynthPendingDepth 3

/-!
# Glue, node G0 (generalised base curve): base change of a `GSetting` and the regular model of `T_K`

`GSetting.baseChange`: the base change of a `GSetting` along a field extension `K ⊇ k` is a `GSetting`
over `K`, provided the base curve `Cb` is geometrically integral over `k` (automatic for `k`
algebraically closed).  `exists_kModel_overK'`: `T_K` has a regular projective model over `Cb_K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Descent KLOS.Ji KLOS.Ji.Ext

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.Lnt.GSetting

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **`GSetting` is stable under base change** along a field extension `K ⊇ k`, provided `Cb` is
geometrically integral over `k`. -/
theorem baseChange (h : GSetting k Cb U T cb j π) [GeometricallyIntegral cb]
    (K : Type u) [Field K] [Algebra k K] :
    GSetting K (Bertini.baseChange cb K) (Bertini.baseChange (j ≫ cb) K)
      (Bertini.baseChange (π ≫ j ≫ cb) K) (KLOS.Lefschetz.bcStruct cb K)
      (bcMapEq K j (g := cb) (h' := j ≫ cb) rfl)
      (bcMapEq K π (g := j ≫ cb) (h' := π ≫ j ≫ cb) rfl) := by
  have hj := isPullback_bcMapEq K j (g := cb) (h' := j ≫ cb) rfl
  have hπ := isPullback_bcMapEq K π (g := j ≫ cb) (h' := π ≫ j ≫ cb) rfl
  have hcb := IsPullback.of_hasPullback cb (specK (k := k) K)
  haveI := h.isOpenImmersion
  have hsurj : Function.Surjective (specK (k := k) K) :=
    (KLOS.Ji.BC.surjective_specMap_field (algebraMap k K)).surj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Cb_K` is integral
    have hgi := GeometricallyIntegral.geometrically_isIntegral (f := cb)
    exact hgi (specK (k := k) K) _ _ hcb
  · haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      hcb h.cbSmooth
  · exact KLOS.Ji.BC.isProjectiveMorphism_of_isPullback
      hcb h.cbProjective
  · exact isOpenImmersion_bcMapEq K j (g := cb) (h' := j ≫ cb) rfl
  · obtain ⟨u⟩ := h.nonempty
    have hs : Function.Surjective (KLOS.Lefschetz.bcProj (j ≫ cb) K) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback (IsPullback.of_hasPullback _ _) hsurj
    obtain ⟨y, _⟩ := hs u
    exact ⟨y⟩
  · intro hsurj'
    apply h.notSurjective
    have hpm : Function.Surjective (KLOS.Lefschetz.bcProj cb K) :=
      KLOS.Ji.BC.surjective_fst_of_isPullback hcb hsurj
    intro x
    obtain ⟨w, hw⟩ := hpm x
    obtain ⟨z, hz⟩ := hsurj' w
    refine ⟨KLOS.Lefschetz.bcProj (j ≫ cb) K z, ?_⟩
    have h3 : (bcMapEq K j (g := cb) (h' := j ≫ cb) rfl ≫ KLOS.Lefschetz.bcProj cb K) z =
        (KLOS.Lefschetz.bcProj (j ≫ cb) K ≫ j) z := by rw [hj.w]
    rw [Scheme.Hom.comp_apply, hz, hw] at h3
    exact h3.symm
  · haveI := smoothOfRelativeDimension_isStableUnderBaseChange 1
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hπ.flip h.smooth
  · exact KLOS.Ji.BC.isProjectiveMorphism_of_isPullback hπ.flip h.projective
  · exact KLOS.Ji.BC.geomConnectedFibres_of_isPullback hπ.flip h.connected

end KLOS.Descent.Lnt.GSetting

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **G0′.** `T_K` has a regular projective model over `Cb_K`, with the coherence `M.OverK`
(base change of the `GSetting` via `GSetting.baseChange`, then `Lnt.exists_regularProjectiveModel`). -/
theorem exists_kModel_overK' (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] [CharZero K]
    (h : GSetting k Cb U T cb j π) [GeometricallyIntegral cb] : ∃ M : KModel h K, M.OverK := by
  have hK := h.baseChange K
  obtain ⟨S, f, p, ι, hint, hreg, hproj, hcomp, hι, hpb, hflat, hbij⟩ :=
    Lnt.exists_regularProjectiveModel hK
  have hM : Lnt.IsRegularModel (KLOS.Lefschetz.bcStruct cb K) _ _ f p ι :=
    ⟨hint, hreg, hproj, hcomp, hι, hpb, hflat, hbij⟩
  haveI : IsProper f := isProper_of_isProjectiveHom hproj
  have hcoh : (Iso.refl (Bertini.baseChange (π ≫ j ≫ cb) K)).hom ≫ ι ≫ f =
      pullback.snd (π ≫ j ≫ cb) (specExt k K) := by
    simp only [Iso.refl_hom, Category.id_comp]
    have e1 : ι ≫ f = bcMapEq K π (g := j ≫ cb) (h' := π ≫ j ≫ cb) rfl ≫
        (bcMapEq K j (g := cb) (h' := j ≫ cb) rfl ≫ KLOS.Lefschetz.bcStruct cb K) := by
      calc ι ≫ f = ι ≫ (p ≫ KLOS.Lefschetz.bcStruct cb K) := congrArg (ι ≫ ·) hcomp.symm
        _ = (ι ≫ p) ≫ KLOS.Lefschetz.bcStruct cb K := (Category.assoc _ _ _).symm
        _ = _ := by rw [hpb.w, Category.assoc]
    rw [e1, bcMapEq_snd K j (g := cb) (h' := j ≫ cb) rfl,
      bcMapEq_snd K π (g := j ≫ cb) (h' := π ≫ j ≫ cb) rfl]
    rfl
  refine ⟨{
    Cb' := Bertini.baseChange cb K
    cb' := KLOS.Lefschetz.bcStruct cb K
    U' := Bertini.baseChange (j ≫ cb) K
    T' := Bertini.baseChange (π ≫ j ≫ cb) K
    j' := bcMapEq K j (g := cb) (h' := j ≫ cb) rfl
    π' := bcMapEq K π (g := j ≫ cb) (h' := π ≫ j ≫ cb) rfl
    setting := hK
    eT := Iso.refl _
    S := S
    fS := f
    p := p
    ι := ι
    isIntegral := hint
    isRegular := hreg
    isProper := inferInstance
    projective := hproj
    flat := hflat
    bijective := hbij
    dim := Lnt.topologicalKrullDim_model hK hM
    comp := hcomp
    coh := hcoh
    isOpenImmersion := hι
    isPullback := hpb }, hcoh⟩

end KLOS.Descent.G.Glue
end
