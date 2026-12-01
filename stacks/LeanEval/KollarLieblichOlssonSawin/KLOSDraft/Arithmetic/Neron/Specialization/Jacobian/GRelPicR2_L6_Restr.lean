module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Spec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Abelian

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: restriction of the chart and of the abelian scheme to `D(a')`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

section Fibre

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {Ab'' : Type u} [CommRing Ab''] [Algebra k Ab''] [IsGBase k Ab''] (π : T ⟶ U) (c' : Chart p Ab') (c'' : Chart p Ab'')
  (g : Ab' →+* Ab'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom g) ≫ c'.ι)

/-- `T_ψ` for the restricted chart is `T_{ψ ∘ g}` for the original chart. -/
def fibreIso {L : Type u} [Field L] (ψ : Ab'' →+* L) :
    baseFibre c'' π ψ ≅ baseFibre c' π (ψ.comp g) :=
  pullback.congrHom rfl (by
    rw [hι, ← Category.assoc, ← Spec.map_comp]; rfl)

theorem fibreIso_hom_π {L : Type u} [Field L] (ψ : Ab'' →+* L) :
    (fibreIso π c' c'' g hι ψ).hom ≫ baseFibreπ c' π (ψ.comp g) = baseFibreπ c'' π ψ := by
  unfold fibreIso baseFibreπ
  erw [pullback.congrHom_hom]
  simp only [pullback.map, Category.comp_id]
  exact pullback.lift_snd _ _ _

theorem fibreIso_hom_ι {L : Type u} [Field L] (ψ : Ab'' →+* L) :
    (fibreIso π c' c'' g hι ψ).hom ≫ baseFibreι c' π (ψ.comp g) = baseFibreι c'' π ψ := by
  unfold fibreIso baseFibreι
  erw [pullback.congrHom_hom]
  simp only [pullback.map, Category.comp_id]
  exact pullback.lift_fst _ _ _

end Fibre

section Model

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] {c' : Chart (j ≫ cb) Ab'}
  {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Ab')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Ab') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Ab') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Ab' →+* L)
      (hβ : β.comp (algebraMap (Ab') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Ab') P.cov.B) = ψ),
      β (algebraMap (Ab') P.cov.B s') ≠ 0 →
      β' (algebraMap (Ab') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)
  {Ab'' : Type u} [CommRing Ab''] [Algebra k Ab''] [IsGBase k Ab''] [Algebra (Ab') (Ab'')]
  [IsLocalization.Away (P.cov.a * s * s') (Ab'')]
  (c'' : Chart (j ≫ cb) Ab'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Ab')
    (Ab''))) ≫ c'.ι)
/-- Degree-zero classes of the restricted fibre, transported. -/
def eqv {L : Type u} [Field L] (ψ : Ab'' →+* L) :=
  picDegZeroEquiv (fibreIso π c' c'' (algebraMap (Ab') (Ab''))
    hι ψ) (baseFibreπ c' π (ψ.comp (algebraMap (Ab') (Ab''))))
    (baseFibreπ c'' π ψ) (fibreIso_hom_π π c' c'' _ hι ψ)

variable [CharZero k] {L : Type u} [Field L]

/-- The Abel–Jacobi map of the restricted abelian scheme. -/
def ajR (ψ : Ab'' →+* L) (hψ : EssFT ψ) :
    Multiplicative (picDegZero (baseFibreπ c'' π ψ)) →*
      PtsAt (restrictGrpObj (Ab'') 𝒥) ψ :=
  (restrictPts 𝒥 ψ).symm.toMonoidHom.comp ((ajA h P s s' H3 H4 ψ hψ).comp
    (eqv c'' hι ψ).symm.toMonoidHom)

theorem ajR_injective [IsDomain (Ab'')] (ψ : Ab'' →+* L)
    (hψ : EssFT ψ) : Function.Injective (ajR h P s s' H3 H4 c'' hι ψ hψ) :=
  (restrictPts 𝒥 ψ).symm.injective.comp ((ajA_injective h P s s' H3 H4 ψ hψ).comp
    (eqv c'' hι ψ).symm.injective)

theorem ajR_surjective [IsDomain (Ab'')] (ψ : Ab'' →+* L)
    (hψ : EssFT ψ)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c'' π ψ, σ ≫ baseFibreπ c'' π ψ = 𝟙 _) :
    Function.Surjective (ajR h P s s' H3 H4 c'' hι ψ hψ) := by
  obtain ⟨σ, hσ⟩ := hpt
  have hpt' : ∃ σ' : Spec (CommRingCat.of L) ⟶ baseFibre c' π
      (ψ.comp (algebraMap (Ab') (Ab''))),
      σ' ≫ baseFibreπ c' π (ψ.comp (algebraMap (Ab') (Ab''))) =
        𝟙 _ :=
    ⟨σ ≫ (fibreIso π c' c'' _ hι ψ).hom, by
      rw [Category.assoc, fibreIso_hom_π]; exact hσ⟩
  exact (restrictPts 𝒥 ψ).symm.surjective.comp ((ajA_surjective h P s s' H3 H4 ψ hψ hpt').comp
    (eqv c'' hι ψ).symm.surjective)

theorem fibreIso_inv_cls (x : T.picardGroup) (ψ : Ab'' →+* L) :
    pullbackPicardHom (fibreIso π c' c'' _ hι ψ).inv
      (pullbackPicardHom (baseFibreι c'' π ψ) x) =
    pullbackPicardHom (baseFibreι c' π
      (ψ.comp (algebraMap (Ab') (Ab'')))) x := by
  rw [← pullbackPicardHom_comp_apply, ← fibreIso_hom_ι π c' c'' _ hι ψ, Iso.inv_hom_id_assoc]

include hι in
theorem hall_of (x : T.picardGroup) (ψ : Ab'' →+* L)
    (hx : pullbackPicardHom (baseFibreι c'' π ψ) x ∈ picDegZero (baseFibreπ c'' π ψ)) :
    pullbackPicardHom (baseFibreι c' π
      (ψ.comp (algebraMap (Ab') (Ab'')))) x ∈
      picDegZero (baseFibreπ c' π
        (ψ.comp (algebraMap (Ab') (Ab'')))) := by
  rw [← fibreIso_inv_cls c'' hι x ψ]
  have := (mem_picDegZero_pullback_iff (fibreIso π c' c'' _ hι ψ).inv
    (baseFibreπ c'' π ψ) (baseFibreπ c' π
      (ψ.comp (algebraMap (Ab') (Ab''))))
    (by rw [← fibreIso_hom_π π c' c'' _ hι ψ, Iso.inv_hom_id_assoc]) _).2 hx
  exact this

theorem eqv_symm_val {ψ : Ab'' →+* L}
    (z : picDegZero (baseFibreπ c'' π ψ)) :
    (Multiplicative.toAdd ((eqv c'' hι ψ).symm (Multiplicative.ofAdd z))).1 =
      pullbackPicardHom (fibreIso π c' c'' _ hι ψ).inv z.1 := rfl

theorem ajR_cancel (ψ : Ab'' →+* L) (hψ : EssFT ψ)
    (z : Multiplicative (picDegZero (baseFibreπ c'' π ψ))) :
    restrictPts 𝒥 ψ (ajR h P s s' H3 H4 c'' hι ψ hψ z) =
      ajA h P s s' H3 H4 ψ hψ ((eqv c'' hι ψ).symm z) := by
  unfold ajR
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply]

theorem restrictPts_ofSection (s0 : Sections (restrictGrpObj (Ab'') 𝒥))
    (ψ : Ab'' →+* L) :
    restrictPts 𝒥 ψ (PtsAt.ofSection _ ψ s0) =
      PtsAt.map 𝒥 ψ rfl (restrictPts' 𝒥 (RingHom.id _)
        (algebraMap (Ab') (Ab'')) (RingHom.id_comp _)
        (PtsAt.ofSection _ (RingHom.id _) s0)) := by
  have := KLOS.MordellWeil.Weak.Spreading.restrictPts'_map 𝒥 (ψ := RingHom.id (Ab''))
    (ψ₁ := algebraMap (Ab') (Ab'')) (RingHom.id_comp _)
    (ψ' := ψ) (ψ₁' := ψ.comp (algebraMap (Ab') (Ab''))) rfl
    ψ (RingHom.comp_id ψ) rfl (PtsAt.ofSection _ (RingHom.id _) s0)
  rw [PtsAt.map_ofSection] at this
  exact this

theorem ajR_spec [IsDomain (Ab'')] (ha : P.cov.a * s * s' ≠ 0)
    (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : Ab'' →+* L),
      pullbackPicardHom (baseFibreι c'' π ψ) x ∈ picDegZero (baseFibreπ c'' π ψ))
    (s0 : Sections (restrictGrpObj (Ab'') 𝒥))
    (hs0 : PtsAt.ofSection _ (algebraMap (Ab'') (FractionRing (Ab''))) s0 =
      ajR h P s s' H3 H4 c'' hι _ (essFT_algebraMap_fractionRing _)
        (Multiplicative.ofAdd ⟨_, hall (algebraMap (Ab'')
          (FractionRing (Ab'')))⟩))
    (ψ : Ab'' →+* L) (hψ : EssFT ψ) :
    PtsAt.ofSection _ ψ s0 = ajR h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd ⟨_, hall ψ⟩) := by
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = restrictPts' 𝒥 (RingHom.id _)
      (algebraMap (Ab') (Ab'')) (RingHom.id_comp _)
      (PtsAt.ofSection _ (RingHom.id (Ab'')) s0) := ⟨_, rfl⟩
  have key : ∀ {L' : Type u} [Field L'] (ψ' : Ab'' →+* L') (hψ' : EssFT ψ'),
      restrictPts 𝒥 ψ' (ajR h P s s' H3 H4 c'' hι ψ' hψ' (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c'' π ψ') x, hall ψ'⟩)) =
      ajA h P s s' H3 H4 ψ' hψ'
        (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c' π (ψ'.comp (algebraMap (Ab') (Ab'')))) x, hall_of c'' hι x ψ' (hall ψ')⟩) := by
    intro L' _ ψ' hψ'
    refine (ajR_cancel h P s s' H3 H4 c'' hι ψ' hψ' (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c'' π ψ') x, hall ψ'⟩)).trans ?_
    congr 1
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact fibreIso_inv_cls c'' hι x ψ'
  have e1 : ∀ {L' : Type u} [Field L'] (ψ' : Ab'' →+* L'),
      restrictPts 𝒥 ψ' (PtsAt.ofSection _ ψ' s0) = PtsAt.map 𝒥 ψ' rfl sg := by
    intro L' _ ψ'
    rw [hsg]
    exact restrictPts_ofSection s0 ψ'
  have hη : EssFT (algebraMap (Ab'') (FractionRing (Ab''))) :=
    essFT_algebraMap_fractionRing _
  have h1 : PtsAt.map 𝒥 (algebraMap (Ab'')
      (FractionRing (Ab''))) rfl sg =
      ajA h P s s' H3 H4 (algebraMap (Ab'')
        (FractionRing (Ab''))) hη
        (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c' π
          ((algebraMap (Ab'') (FractionRing (Ab''))).comp
            (algebraMap (Ab') (Ab'')))) x,
          hall_of c'' hι x _ (hall _)⟩) :=
    (e1 _).symm.trans ((congrArg (restrictPts 𝒥 _) hs0).trans (key _ hη))
  have h2 := ajA_spec h P s s' H3 H4 ha sg x (fun ψ' => hall_of c'' hι x ψ' (hall ψ')) h1 ψ hψ
  exact (restrictPts 𝒥 ψ).injective ((e1 ψ).trans (h2.trans (key ψ hψ).symm))

end Model

end KLOS.Neron.Spec.G.R2.L6

end
