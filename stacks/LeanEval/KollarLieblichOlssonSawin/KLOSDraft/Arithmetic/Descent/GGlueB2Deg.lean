module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy

set_option maxSynthPendingDepth 3

/-!
# G3-B2: fibrewise degree zero on test rings, and degree constancy
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec.G.R2
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

section Rep

variable (c : Chart (j ≫ cb) Ab) (π : T ⟶ U)

/-- The map `T_L ⟶ T_S` for a ring map `θ : S → L` (`L` a field). -/
def fibreMap {S S' : Type u} [CommRing S] [CommRing S'] (ψ : Ab →+* S)
    (θ : S →+* S') :
    relFibre c π (θ.comp ψ) ⟶ relFibre c π ψ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ)) (by
    rw [pullback.condition]
    simp only [Category.assoc, ← Spec.map_comp_assoc]
    rfl)

/-- `fibreMap` transported along `θ ∘ ψ = ψ'`. -/
def fibreMap' {S S' : Type u} [CommRing S] [CommRing S'] (ψ : Ab →+* S)
    (θ : S →+* S') (ψ' : Ab →+* S') (h : θ.comp ψ = ψ') :
    relFibre c π ψ' ⟶ relFibre c π ψ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom θ)) (by
    subst h
    rw [pullback.condition]
    simp only [Category.assoc, ← Spec.map_comp_assoc]
    rfl)

/-- Classes of `Pic(T_S)` of degree `0` on the fibre `T_L` over every field point `θ : S → L`. -/
def famDegZero {S : Type u} [CommRing S] (ψ : Ab →+* S) :
    AddSubgroup (relFibre c π ψ).picardGroup :=
  ⨅ (L : Type u) (_ : Field L) (θ : S →+* L),
    AddSubgroup.comap (pullbackPicardHom (fibreMap c π ψ θ))
      (picDegZero (relπ c π (θ.comp ψ)))

end Rep

section Deg

theorem preconnected_spec_of_isDomain (S : Type u) [CommRing S] [IsDomain S] :
    PreconnectedSpace (Spec (CommRingCat.of S)) :=
  inferInstanceAs (PreconnectedSpace (PrimeSpectrum S))

variable {π : T ⟶ U}

theorem isPullback_fibreMap (c : Chart (j ≫ cb) Ab) {S S' : Type u} [CommRing S]
    [CommRing S'] (ψ : Ab →+* S) (θ : S →+* S') :
    IsPullback (fibreMap c π ψ θ) (relπ c π (θ.comp ψ)) (relπ c π ψ)
      (Spec.map (CommRingCat.ofHom θ)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (v₁₃ := π) (h₂₂ := Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) ?_ ?_
    (IsPullback.of_hasPullback π _)
  · have e : Spec.map (CommRingCat.ofHom θ) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ c.ι =
        Spec.map (CommRingCat.ofHom (θ.comp ψ)) ≫ c.ι := by
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    have : fibreMap c π ψ θ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [this, e]
    exact IsPullback.of_hasPullback π _
  · exact pullback.lift_snd _ _ _

/-- **Degree constancy on a connected base**: a class on `T_S` that has degree `0` on the fibre over
one field point of a connected `Spec S` has degree `0` on all fibres. -/
theorem mem_famDegZero_of_connected (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab)
    {S : Type u} [CommRing S] [PreconnectedSpace (Spec (CommRingCat.of S))]
    (ψ : Ab →+* S) (x : (relFibre c π ψ).picardGroup)
    {L₀ : Type u} [Field L₀] (θ₀ : S →+* L₀) (ψ' : Ab →+* L₀)
    (hψ : θ₀.comp ψ = ψ')
    (h₀ : pullbackPicardHom (fibreMap' c π ψ θ₀ ψ' hψ) x ∈ picDegZero (relπ c π ψ')) :
    x ∈ famDegZero c π ψ := by
  subst hψ
  have e : fibreMap' c π ψ θ₀ (θ₀.comp ψ) rfl = fibreMap c π ψ θ₀ := rfl
  rw [e] at h₀
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  haveI : Flat π := inferInstance
  haveI : SmoothOfRelativeDimension 1 (relπ c π ψ) :=
    DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  haveI : IsProper (relπ c π ψ) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI : Flat (relπ c π ψ) := inferInstanceAs (Flat (pullback.snd _ _))
  have hfp : FinitePresentation (relπ c π ψ) := ⟨inferInstance, inferInstance, inferInstance⟩
  have hdim := DegConst.topologicalKrullDim_fiber_le_one_of_smooth (relπ c π ψ)
  have hlc := isLocallyConstant_relativeInvertibleDegreeHom (relπ c π ψ) hfp hdim x
  have key : ∀ {L : Type u} [Field L] (θ : S →+* L) [IsProper (relπ c π (θ.comp ψ))]
      (hd : topologicalKrullDim (relFibre c π (θ.comp ψ) : Scheme.{u}) ≤ 1),
      Stacks.Picard.ofSchemeDegree L (relπ c π (θ.comp ψ)) hd
          (Stacks.Picard.schemePullbackClass (fibreMap c π ψ θ) x) =
        relativeInvertibleDegreeHom (relπ c π ψ) hdim x
          ((Spec.map (CommRingCat.ofHom θ)).base (IsLocalRing.closedPoint L)) := by
    intro L _ θ _ hd
    haveI : SmoothOfRelativeDimension 1 (relπ c π (θ.comp ψ)) :=
      DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom (θ.comp ψ)) ≫ c.ι)
    have hdim' := DegConst.topologicalKrullDim_fiber_le_one_of_smooth (relπ c π (θ.comp ψ))
    rw [← DegConst.relativeInvertibleDegreeHomAt_eq (relπ c π (θ.comp ψ)) hd hdim'
      (IsLocalRing.closedPoint L)]
    exact relativeInvertibleDegreeHomAt_schemePullbackClass_of_isPullback
      (isPullback_fibreMap c ψ θ) hdim hdim' _ x
  rw [famDegZero]
  simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  intro L _ θ
  rw [picDegZero, AddSubgroup.mem_iInf]
  intro hp
  rw [AddSubgroup.mem_iInf]
  intro hd
  rw [picDegZero, AddSubgroup.mem_iInf] at h₀
  have h₀' := h₀ inferInstance
  rw [AddSubgroup.mem_iInf] at h₀'
  haveI : SmoothOfRelativeDimension 1 (relπ c π (θ₀.comp ψ)) :=
    DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom (θ₀.comp ψ)) ≫ c.ι)
  have hd₀ : topologicalKrullDim (relFibre c π (θ₀.comp ψ) : Scheme.{u}) ≤ 1 :=
    DegConst.topologicalKrullDim_le_one_of_smooth (relπ c π (θ₀.comp ψ))
  have h₁ := h₀' hd₀
  rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass, key θ₀ hd₀] at h₁
  rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass, key θ hd, ← h₁]
  exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)

end Deg

end KLOS.Descent.G

end
