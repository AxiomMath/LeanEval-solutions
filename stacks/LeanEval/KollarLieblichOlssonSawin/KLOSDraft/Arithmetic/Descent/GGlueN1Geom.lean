module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueN1Num
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC

set_option maxSynthPendingDepth 3

/-!
# N1: the fibre of `T_K → U_K` over a `K`-point is an integral closed curve of the regular model
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial KLOS.Neron
  KLOS.Neron.Spec.G.R2 Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart (j ≫ cb) Ab)

/-- The fibre of `T_K → U_K` over a `K`-point maps to `T_K` by a monomorphism. -/
theorem mono_toBaseChange_id (ψ' : Ab →+* K)
    (hθ : (RingHom.id K).comp (algebraMap k K) = ψ'.comp (algebraMap k (Ab))) :
    Mono (toBaseChange (π := π) c K ψ' (RingHom.id K) hθ) := by
  refine ⟨fun {W} a b hab => ?_⟩
  apply pullback.hom_ext
  · have := congrArg (· ≫ pullback.fst _ _) hab
    simpa using this
  · have := congrArg (· ≫ pullback.snd _ _) hab
    simpa using this

/-- **Numerically trivial classes of the model have degree `0` on the fibre over a `K`-point.** -/
theorem pullback_restr_mem_picDegZero (M : KModel h K) (ψ' : Ab →+* K)
    (hθ : (RingHom.id K).comp (algebraMap k K) = ψ'.comp (algebraMap k (Ab)))
    (y : Lnt.Pic M.S) (hy : y ∈ Lnt.numTrivSubgroup M.fS M.dim) :
    pullbackPicardHom (toBaseChange (π := π) c K ψ' (RingHom.id K) hθ) (M.restr y) ∈
      picDegZero (relπ c π ψ') := by
  haveI := h.smooth
  haveI hsm : SmoothOfRelativeDimension 1 (relπ c π ψ') :=
    DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι)
  haveI : Smooth (relπ c π ψ') := SmoothOfRelativeDimension.smooth 1 _
  haveI : ConnectedSpace (relFibre c π ψ') := h.connected K _
  haveI : IsIntegral (relFibre c π ψ') := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (relπ c π ψ')
  have hdim : topologicalKrullDim (relFibre c π ψ' : Scheme.{u}) = 1 := by
    simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 (relπ c π ψ')
  set gF := toBaseChange (π := π) c K ψ' (RingHom.id K) hθ with hgF
  haveI := mono_toBaseChange_id (π := π) c ψ' hθ
  have hcomp : gF ≫ M.eT.hom ≫ M.ι ≫ M.fS = relπ c π ψ' := by
    rw [M.coh, hgF, toBaseChange_snd]
    simp
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsProper (relπ c π ψ') := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI : IsClosedImmersion (gF ≫ M.eT.hom ≫ M.ι) := by
    rw [IsClosedImmersion.iff_isProper_and_mono]
    refine ⟨?_, inferInstance⟩
    haveI : IsProper ((gF ≫ M.eT.hom ≫ M.ι) ≫ M.fS) := by
      rw [Category.assoc, Category.assoc, hcomp]; infer_instance
    exact IsProper.of_comp _ M.fS
  have hcomp' : relπ c π ψ' = (gF ≫ M.eT.hom ≫ M.ι) ≫ M.fS := by
    rw [← hcomp]; simp only [Category.assoc]
  rw [picDegZero, AddSubgroup.mem_iInf]
  intro hp
  rw [AddSubgroup.mem_iInf]
  intro hd
  rw [AddMonoidHom.mem_ker]
  have e1 : pullbackPicardHom gF (M.restr y) =
      Stacks.Picard.schemePullbackClass (gF ≫ M.eT.hom ≫ M.ι) y := by
    simp only [KModel.restr, AddMonoidHom.comp_apply,
      KLOS.Neron.Spec.pullbackPicardHom_eq_schemePullbackClass,
      Stacks.Picard.schemePullbackClass_comp]
  rw [e1]
  exact (Lnt.ofSchemeDegree_congr hcomp' hd hdim.le _).trans
    (Lnt.ofSchemeDegree_numTriv M.fS M.isRegular M.dim (gF ≫ M.eT.hom ≫ M.ι) hdim y hy)

end KLOS.Descent.G.Glue
end
