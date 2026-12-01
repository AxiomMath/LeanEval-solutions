module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportAdd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_FamGeom

set_option maxSynthPendingDepth 3

/-!
# Export: (H1) degree zero everywhere and (H2) `aj (cls y) = y`, from the cover case
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec (PtsAt EssFT)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥]

/-- **(H1)** `cls_ψ(y)` has degree `0` at every field point. -/
theorem cls_degZero_of_descent [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] [IsProper π] [IsDomain Ab']
    (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) (hPB : IsDescentOf c' 𝒥 P PB')
    {L : Type u} [Field L] (ψ : Ab' →+* L) (y : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ) :=
  cls_degZero_of_descent_aux c' 𝒥 h P PB' hPB ψ y

theorem ptsMap_injective' {A K L : Type u} [CommRing A] [Field K] [Field L]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] (ι : K →+* L) {ψ : A →+* K} {ψ' : A →+* L}
    (h : ι.comp ψ = ψ') : Function.Injective (PtsAt.map J ι h) := by
  subst h
  exact PtsAt.map_injective_of_field J ι ψ

theorem essFT_of_comp_right {A D L : Type u} [CommRing A] [CommRing D] [CommRing L]
    (φ : A →+* D) (γ : D →+* L) (h : EssFT (γ.comp φ)) : EssFT γ := by
  letI := φ.toAlgebra
  letI := γ.toAlgebra
  letI := (γ.comp φ).toAlgebra
  haveI : IsScalarTower A D L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType A L := h
  exact Algebra.EssFiniteType.of_comp A D L

theorem essFT_of_finiteType' {A D : Type u} [CommRing A] [CommRing D] [Algebra A D]
    [Algebra.FiniteType A D] : EssFT (algebraMap A D) := by
  have : (algebraMap A D).toAlgebra = (inferInstance : Algebra A D) :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  unfold EssFT
  rw [this]
  exact Algebra.EssFiniteType.of_finiteType A D

/-- `cls` of the cover bundle transported along a lift of a field point. -/
theorem cls_cover_map [IsProper π] (P : PoincareData c' π 𝒥) (PB' : (prodScheme c' π 𝒥 Ab').picardGroup)
    (hPB : IsDescentOf c' 𝒥 P PB') {L L' : Type u} [Field L] [Field L'] (ψ : Ab' →+* L)
    (ρ : L →+* L') (β : P.cov.B →+* L') (hρ : ρ.comp ψ = β.comp (algebraMap Ab' P.cov.B))
    (x : PtsAt 𝒥 ψ) :
    cls c' π 𝒥 P.PB β (PtsAt.map 𝒥 ρ hρ x) =
      pullbackPicardHom (baseFibreMap c' π ρ hρ) (clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) x) := by
  have hβ : β.comp (algebraMap Ab' P.cov.B) = ρ.comp ψ := hρ.symm
  have e1 := clsFor_cover c' 𝒥 P PB' hPB β _ rfl (PtsAt.map 𝒥 ρ hρ x) rfl
  have e2 := clsFor_baseChange c' 𝒥 PB' ψ ρ (β.comp (algebraMap Ab' P.cov.B)) ψ
    (β.comp (algebraMap Ab' P.cov.B)) (RingHom.comp_id ψ) hρ hβ rfl x
  exact e1.trans e2

/-- (H2) at generic points. -/
theorem aj_cls_generic [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) (hPB : IsDescentOf c' 𝒥 P PB')
    (M : ModelAJ c' π 𝒥)
    (hM : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L)
      (hinj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)))
      (hψ : EssFT (β.comp (algebraMap Ab' P.cov.B)))
      (y : PtsAt 𝒥 (β.comp (algebraMap Ab' P.cov.B)))
      (hmem : cls c' π 𝒥 P.PB β y ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B)))),
      M.aj _ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y)
    {L : Type u} [Field L] (ψ : Ab' →+* L) (hinj : Function.Injective ψ) (hψ : EssFT ψ)
    (y : PtsAt 𝒥 ψ)
    (hmem : clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ)) :
    M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI := h.smooth
  obtain ⟨L', _, ρ, β, hβ, hfin⟩ := exists_lift_cover c' 𝒥 P ψ hinj
  have hρ : ρ.comp ψ = β.comp (algebraMap Ab' P.cov.B) := hβ.symm
  have hψ'inj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact ρ.injective.comp hinj
  have hψ'ess : EssFT (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact essFT_comp ψ ρ hψ (essFT_of_finite ρ hfin)
  have hc := cls_cover_map c' 𝒥 P PB' hPB ψ ρ β hρ y
  have hmem' : cls c' π 𝒥 P.PB β (PtsAt.map 𝒥 ρ hρ y) ∈
      picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B))) := by
    rw [hc]; exact pullback_mem_picDegZero c' π ρ hρ _ hmem
  have h1 := hM β hψ'inj hψ'ess (PtsAt.map 𝒥 ρ hρ y) hmem'
  have h2 := M.aj_natural ψ hψ ρ _ hψ'ess hρ ⟨_, hmem⟩ ⟨_, hmem'⟩ hc.symm
  apply ptsMap_injective' 𝒥 ρ hρ
  rw [← h2]
  exact h1

/-- **(H2)** `aj_ψ (cls_ψ y) = y` at EssFT field points, given that `M.aj` inverts `cls_β` of the
cover bundle at generic points (this is how `M` is built from `P`; see `modelAJ_of_poincare_impl`). -/
theorem cls_aj_of_descent [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] [IsProper π] [IsDomain Ab']
    (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) (hPB : IsDescentOf c' 𝒥 P PB')
    (M : ModelAJ c' π 𝒥)
    (hM : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L)
      (hinj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)))
      (hψ : EssFT (β.comp (algebraMap Ab' P.cov.B)))
      (y : PtsAt 𝒥 (β.comp (algebraMap Ab' P.cov.B)))
      (hmem : cls c' π 𝒥 P.PB β y ∈ picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B)))),
      M.aj _ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y)
    {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ) (y : PtsAt 𝒥 ψ)
    (hmem : clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ)) :
    M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI := h.smooth
  obtain ⟨D, _, _, _, _, hD, hinjD, γ, hγ, σ, hσ⟩ := exists_spread_point 𝒥 ψ y
  subst hγ
  subst hσ
  let φ : Ab' →+* D := algebraMap Ab' D
  let x : (ringFibre c' π φ).picardGroup :=
    pullbackPicardHom (L6.secMapG c' π 𝒥 φ φ rfl σ) PB'
  have hxcls : ∀ {L' : Type u} [Field L'] (t : D →+* L'),
      pullbackPicardHom (ringFibreMap c' π φ t) x =
        clsFor c' π 𝒥 PB' (t.comp φ) (t.comp φ) (RingHom.comp_id _) (PtsAt.map 𝒥 t rfl σ) := by
    intro L' _ t
    have e := L6.clsAux_comp_secMapG c' π 𝒥 φ φ rfl t σ
    have e0 : ringFibreMap c' π φ t =
        (letI : Algebra Ab' D := φ.toAlgebra; clsAux c' π t) := rfl
    show pullbackPicardHom (ringFibreMap c' π φ t) (pullbackPicardHom (L6.secMapG c' π 𝒥 φ φ rfl σ) PB') = _
    rw [← pullbackPicardHom_comp_apply, e0, e]
    exact (L2.clsFor_eq c' π 𝒥 PB' (t.comp φ) (t.comp φ) rfl (PtsAt.map 𝒥 t rfl σ)).symm
  have hess : EssFT φ := essFT_of_finiteType'
  have hx : ∀ {L' : Type u} [Field L'] (t : D →+* L'),
      pullbackPicardHom (ringFibreMap c' π φ t) x ∈ picDegZero (baseFibreπ c' π (t.comp φ)) := by
    intro L' _ t
    rw [hxcls t]
    exact cls_degZero_of_descent_aux c' 𝒥 h P PB' hPB (t.comp φ) _
  have hgenS : PtsAt.map 𝒥 (algebraMap D (FractionRing D)) rfl σ =
      M.aj ((algebraMap D (FractionRing D)).comp φ)
        (essFT_comp φ _ hess (essFT_algebraMap_fractionRing D))
        (Multiplicative.ofAdd ⟨_, hx (algebraMap D (FractionRing D))⟩) := by
    have hinjF : Function.Injective ((algebraMap D (FractionRing D)).comp φ) :=
      (IsFractionRing.injective D _).comp hinjD
    have hmemF := cls_degZero_of_descent_aux c' 𝒥 h P PB' hPB
      ((algebraMap D (FractionRing D)).comp φ) (PtsAt.map 𝒥 (algebraMap D (FractionRing D)) rfl σ)
    have h1 := aj_cls_generic c' 𝒥 h P PB' hPB M hM ((algebraMap D (FractionRing D)).comp φ) hinjF
      (essFT_comp φ _ hess (essFT_algebraMap_fractionRing D))
      (PtsAt.map 𝒥 (algebraMap D (FractionRing D)) rfl σ) hmemF
    have hsub : (⟨_, hmemF⟩ : picDegZero (baseFibreπ c' π ((algebraMap D (FractionRing D)).comp φ))) =
        ⟨_, hx (algebraMap D (FractionRing D))⟩ := Subtype.ext (hxcls (algebraMap D (FractionRing D))).symm
    rw [← h1, hsub]
  have hγs : EssFT γ := essFT_of_comp_right φ γ hψ
  have h2 := M.aj_fam φ hess x hx σ hgenS γ hγs
  have hsub : (⟨_, hmem⟩ : picDegZero (baseFibreπ c' π (γ.comp φ))) = ⟨_, hx γ⟩ :=
    Subtype.ext (hxcls γ).symm
  rw [hsub]
  exact h2.symm

end KLOS.Neron.Spec.G.R2.Export

end
