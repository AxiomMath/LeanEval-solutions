module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportUniq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportSeesawReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Gen

set_option maxSynthPendingDepth 3

/-!
# Export: the rigidified Poincaré bundle satisfies the cocycle condition

`normalise` makes a line bundle on `T_R ×_R J_R` trivial along `σ'_R × id`.  For the two projections
`B ⇉ B ⊗_{A'_a} B`, the normalised Poincaré bundles pull back to the same class
(`normalise_pb_eq`): the difference is rigidified, trivial on every field fibre of
`T_{B⊗B} ×_{B⊗B} J_{B⊗B} → J_{B⊗B}` (`cls_eq_of_generic_pair`, from `genericInv`), hence zero by the
seesaw principle.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading KLOS.Neron.Spec

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G.R2

universe u

namespace KLOS.Neron.Spec.G.R2.Export

section Rigid

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
  (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)
  (R : Type u) [CommRing R] [Algebra Ab' R]

/-- The closed immersion `σ'_R × id : J_R ⟶ T_R ×_R J_R`. -/
def rigidMapR :
    (restrictGrpObj R J).left ⟶ prodScheme c' π J R :=
  pullback.lift
    (pullback.lift ((restrictGrpObj R J).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Ab' R)) ≫ σ')
      (restrictGrpObj R J).hom (by
        rw [Category.assoc, Category.assoc, hσ']))
    (𝟙 _) (by rw [pullback.lift_snd, Category.id_comp])

/-- The projection `T_R ×_R J_R ⟶ J_R`. -/
abbrev projJR : prodScheme c' π J R ⟶ (restrictGrpObj R J).left :=
  pullback.snd _ _

theorem rigidMapR_projJR : rigidMapR c' J σ' hσ' R ≫ projJR c' (π := π) J R = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- `N - pr^*(rigid^* N)`: the normalisation of a line bundle on `T_R ×_R J_R`. -/
def normalise (N : (prodScheme c' π J R).picardGroup) : (prodScheme c' π J R).picardGroup :=
  N - pullbackPicardHom (projJR c' (π := π) J R) (pullbackPicardHom (rigidMapR c' J σ' hσ' R) N)

theorem pullback_rigid_normalise (N : (prodScheme c' π J R).picardGroup) :
    pullbackPicardHom (rigidMapR c' J σ' hσ' R) (normalise c' J σ' hσ' R N) = 0 := by
  unfold normalise
  rw [map_sub, ← pullbackPicardHom_comp_apply, rigidMapR_projJR, pullbackPicardHom_id]
  exact sub_self _


variable {R} {D : Type u} [CommRing D] [Algebra Ab' D]

theorem rigidMapR_natural (β : R →ₐ[Ab'] D) :
    rigidMapR c' J σ' hσ' D ≫ L4Aux.prodMap c' J β =
      L4Aux.jacMap J β ≫ rigidMapR c' J σ' hσ' R := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, L4Aux.prodMap_fst, rigidMapR, pullback.lift_fst_assoc,
        pullback.lift_fst, L4Aux.relMap]
      have hb : Spec.map (CommRingCat.ofHom β.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap Ab' R)) =
          Spec.map (CommRingCat.ofHom (algebraMap Ab' D)) := by
        rw [← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => β.commutes x))
      rw [Category.comp_id, ← Category.assoc (L4Aux.jacMap J β), L4Aux.jacMap_snd, Category.assoc,
        reassoc_of% hb]
    · simp only [Category.assoc, L4Aux.prodMap_fst, rigidMapR, pullback.lift_fst_assoc,
        pullback.lift_snd, pullback.lift_snd_assoc, L4Aux.relMap]
      exact (L4Aux.jacMap_snd J β).symm
  · simp only [Category.assoc, L4Aux.prodMap_snd, rigidMapR, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.comp_id, Category.id_comp]

theorem prodMap_normalise (N : (prodScheme c' π J R).picardGroup) (β : R →ₐ[Ab'] D) :
    pullbackPicardHom (L4Aux.prodMap c' J β) (normalise c' J σ' hσ' R N) =
      pullbackPicardHom (L4Aux.prodMap c' J β) N -
        pullbackPicardHom (projJR c' (π := π) J D)
          (pullbackPicardHom (L4Aux.jacMap J β)
            (pullbackPicardHom (rigidMapR c' J σ' hσ' R) N)) := by
  unfold normalise
  have e : L4Aux.prodMap c' J β ≫ projJR c' (π := π) J R ≫ rigidMapR c' J σ' hσ' R =
      projJR c' (π := π) J D ≫ L4Aux.jacMap J β ≫ rigidMapR c' J σ' hσ' R := by
    rw [← Category.assoc, L4Aux.prodMap_snd, Category.assoc]
  rw [map_sub, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
    ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply]
  simp only [Category.assoc]
  rw [e]

end Rigid

section Cocycle

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {J : Over (Spec (CommRingCat.of Ab'))} [GrpObj J]

/-- A rigidified line bundle on `T_R ×_R J_R` (`R` regular) that is trivial on every field fibre of
`T_R ×_R J_R → J_R` is trivial (seesaw). -/
theorem eq_zero_of_rigidified_of_fibres [IsCommMonObj J] [IsAbelianScheme J]
    (h : GSetting k Cb U T cb j π)
    (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)
    (R : Type u) [CommRing R] [Algebra Ab' R] [IsRegularRing R]
    (Dd : (prodScheme c' π J R).picardGroup)
    (hrig : pullbackPicardHom (rigidMapR c' J σ' hσ' R) Dd = 0)
    (hfib : ∀ {K : Type u} [Field K] (y : Spec (CommRingCat.of K) ⟶ (restrictGrpObj R J).left),
      pullbackPicardHom (pullback.fst (projJR c' (π := π) J R) y) Dd = 0) : Dd = 0 := by
  have hreg : IsRegular (restrictGrpObj R J).left :=
    isRegular_of_smooth_over_regular (R := R) (restrictGrpObj R J).hom
  haveI : IsNormal (restrictGrpObj R J).left := isNormal_of_isRegular _ hreg
  haveI : LocallyOfFiniteType (restrictGrpObj R J).hom := by
    have : LocallyOfFinitePresentation (restrictGrpObj R J).hom := inferInstance
    infer_instance
  haveI : IsLocallyNoetherian (restrictGrpObj R J).left :=
    LocallyOfFiniteType.isLocallyNoetherian (restrictGrpObj R J).hom
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : SmoothOfRelativeDimension 1 (relπ c' π (algebraMap Ab' R)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI : SmoothOfRelativeDimension 1 (projJR c' (π := π) J R) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback _ _) inferInstance
  haveI : Smooth (projJR c' (π := π) J R) := SmoothOfRelativeDimension.smooth 1 _
  haveI : IsProper (projJR c' (π := π) J R) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI : GeometricallyConnected (projJR c' (π := π) J R) := L4Aux.projY_geomConn c' J h
  haveI : Smooth (restrictGrpObj R J).hom := L4Aux.abelianScheme_smooth J |> fun _ => by
    exact L4Aux.abelianScheme_smooth (restrictGrpObj R J)
  haveI : CompactSpace (restrictGrpObj R J).left :=
    (quasiCompact_iff_compactSpace (restrictGrpObj R J).hom).1 inferInstance
  haveI : QuasiCompact (projJR c' (π := π) J R) := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  haveI : IsSeparated (projJR c' (π := π) J R) := inferInstanceAs (IsSeparated (pullback.snd _ _))
  haveI : QuasiSeparated (projJR c' (π := π) J R) := IsSeparated.instQuasiSeparated _
  exact pic_eq_zero_of_section_of_fibres_regular (projJR c' (π := π) J R)
    (restrictGrpObj R J).hom (rigidMapR c' J σ' hσ' R) (rigidMapR_projJR c' J σ' hσ' R) Dd hrig hfib

/-- The cocycle identity, for any two `A'`-algebra maps `B ⇉ R` into a regular `R` along which the
difference of the classifying maps vanishes at every field point of `J_R`. -/
theorem prodMap_normalise_eq [IsCommMonObj J] [IsAbelianScheme J] (h : GSetting k Cb U T cb j π)
    (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)
    {B R : Type u} [CommRing B] [Algebra Ab' B] [CommRing R] [Algebra Ab' R] [IsRegularRing R]
    (PB : (prodScheme c' π J B).picardGroup) (i₁ i₂ : B →ₐ[Ab'] R)
    (hcls : ∀ {L : Type u} [Field L] (γ : R →+* L) (ψ : Ab' →+* L)
      (hψ : γ.comp (algebraMap Ab' R) = ψ) (b : PtsAt J ψ),
      pullbackPicardHom (L4Aux.omega (π := π) c' J γ ψ hψ b) (L4Aux.Ndiff c' J PB i₁ i₂) = 0) :
    pullbackPicardHom (L4Aux.prodMap c' J i₁) (normalise c' J σ' hσ' B PB) =
      pullbackPicardHom (L4Aux.prodMap c' J i₂) (normalise c' J σ' hσ' B PB) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : (restrictGrpObj R J).left.picardGroup,
      Q = pullbackPicardHom (L4Aux.jacMap J i₁)
          (pullbackPicardHom (rigidMapR c' J σ' hσ' B) PB) -
        pullbackPicardHom (L4Aux.jacMap J i₂)
          (pullbackPicardHom (rigidMapR c' J σ' hσ' B) PB) := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd : (prodScheme c' π J R).picardGroup,
      Dd = L4Aux.Ndiff c' J PB i₁ i₂ - pullbackPicardHom (projJR c' (π := π) J R) Q := ⟨_, rfl⟩
  have hDd' : Dd = pullbackPicardHom (L4Aux.prodMap c' J i₁) (normalise c' J σ' hσ' B PB) -
      pullbackPicardHom (L4Aux.prodMap c' J i₂) (normalise c' J σ' hσ' B PB) := by
    rw [prodMap_normalise, prodMap_normalise, hDd, hQ, L4Aux.Ndiff, map_sub]
    exact sub_sub_sub_comm _ _ _ _
  suffices hD0 : Dd = 0 by rw [hDd'] at hD0; exact sub_eq_zero.1 hD0
  have hrig : pullbackPicardHom (rigidMapR c' J σ' hσ' R) Dd = 0 := by
    rw [hDd', map_sub, ← pullbackPicardHom_comp_apply, ← pullbackPicardHom_comp_apply,
      rigidMapR_natural, rigidMapR_natural, pullbackPicardHom_comp_apply,
      pullbackPicardHom_comp_apply, pullback_rigid_normalise, map_zero, map_zero, sub_self]
  refine eq_zero_of_rigidified_of_fibres h σ' hσ' R Dd hrig ?_
  intro K _ y
  obtain ⟨γ, b, rfl⟩ := L4Aux.exists_pt J (D := R) y
  rw [← L4Aux.omega_zero_iff c' J γ _ rfl b, hDd, map_sub, hcls γ _ rfl b, zero_sub, neg_eq_zero,
    ← pullbackPicardHom_comp_apply, L4Aux.omega_snd, pullbackPicardHom_comp_apply]
  haveI := subsingleton_picardGroup_spec_field K
  rw [Subsingleton.elim (pullbackPicardHom _ Q) 0, map_zero]

/-- The two inclusions `B ⇉ B ⊗_{A'_a} B` as `A'`-algebra maps. -/
abbrev tensorB (P : PoincareData c' π J) : Type u :=
  P.cov.B ⊗[Localization.Away P.cov.a] P.cov.B

/-- **Cocycle condition for the normalised Poincaré bundle.**  The two pullbacks of
`normalise PB_B` to `T_{B⊗B} ×_{B⊗B} J_{B⊗B}` along `p₁, p₂ : B → B ⊗_{A'_a} B` coincide. -/
theorem normalise_pb_eq [IsCommMonObj J] [IsAbelianScheme J] (h : GSetting k Cb U T cb j π)
    (P : PoincareData c' π J)
    (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι) :
    pullbackPicardHom (L4Aux.prodMap c' J
        ((Algebra.TensorProduct.includeLeft : P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).restrictScalars Ab'))
      (normalise c' J σ' hσ' P.cov.B P.PB) =
    pullbackPicardHom (L4Aux.prodMap c' J
        ((Algebra.TensorProduct.includeRight : P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).restrictScalars Ab'))
      (normalise c' J σ' hσ' P.cov.B P.PB) := by
  haveI := P.cov.isDomain
  haveI hBreg : IsRegularRing P.cov.B := KLOS.Neron.Spec.G.R2.L6.cover_isRegularRing P.cov
  haveI : Algebra.Etale P.cov.B (tensorB P) := inferInstance
  haveI : IsRegularRing (tensorB P) := Algebra.isRegularRing_of_smooth P.cov.B (tensorB P)
  haveI : Algebra.Etale (Localization.Away P.cov.a) (tensorB P) :=
    Algebra.Etale.comp (Localization.Away P.cov.a) P.cov.B _
  refine prodMap_normalise_eq h σ' hσ' P.PB _ _ ?_
  intro L _ γ ψ hψ b
  have h1 : (γ.comp (Algebra.TensorProduct.includeLeft :
      P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).toRingHom).comp (algebraMap Ab' P.cov.B) = ψ := by
    have e : (Algebra.TensorProduct.includeLeft :
        P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).toRingHom.comp (algebraMap Ab' P.cov.B) =
        algebraMap Ab' (tensorB P) :=
      RingHom.ext fun x => ((Algebra.TensorProduct.includeLeft :
        P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).restrictScalars Ab').commutes x
    rw [RingHom.comp_assoc, e]; exact hψ
  have h2 : (γ.comp (Algebra.TensorProduct.includeRight :
      P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).toRingHom).comp (algebraMap Ab' P.cov.B) = ψ := by
    have e : (Algebra.TensorProduct.includeRight :
        P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).toRingHom.comp (algebraMap Ab' P.cov.B) =
        algebraMap Ab' (tensorB P) :=
      RingHom.ext fun x => ((Algebra.TensorProduct.includeRight :
        P.cov.B →ₐ[Localization.Away P.cov.a] tensorB P).restrictScalars Ab').commutes x
    rw [RingHom.comp_assoc, e]; exact hψ
  rw [← L4Aux.clsFor_sub c' J P.PB _ _ γ ψ hψ h1 h2 b, sub_eq_zero]
  exact cls_eq_of_generic_pair h P (tensorB P) Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight
    (fun {L'} _ γ' ψ' hβ₁ hβ₁' hinj hess b' => P.genericInv _ _ ψ' hβ₁ hβ₁' hinj hess b')
    γ ψ h1 h2 b

end Cocycle

end KLOS.Neron.Spec.G.R2.Export

end
