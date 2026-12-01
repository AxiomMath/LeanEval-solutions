module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Spec
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJAway
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Abelian

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: restriction of the chart and of the abelian scheme to `D(a')`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

section Fibre

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)}
  {f' f'' : k[X]} (π : T ⟶ U) (c' : Chart p f') (c'' : Chart p f'')
  (g : Localization.Away f' →+* Localization.Away f'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom g) ≫ c'.ι)

/-- `T_ψ` for the restricted chart is `T_{ψ ∘ g}` for the original chart. -/
def fibreIso {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L) :
    baseFibre c'' π ψ ≅ baseFibre c' π (ψ.comp g) :=
  pullback.congrHom rfl (by
    rw [hι, ← Category.assoc, ← Spec.map_comp]; rfl)

theorem fibreIso_hom_π {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L) :
    (fibreIso π c' c'' g hι ψ).hom ≫ baseFibreπ c' π (ψ.comp g) = baseFibreπ c'' π ψ := by
  unfold fibreIso baseFibreπ
  erw [pullback.congrHom_hom]
  simp only [pullback.map, Category.comp_id]
  exact pullback.lift_snd _ _ _

theorem fibreIso_hom_ι {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L) :
    (fibreIso π c' c'' g hι ψ).hom ≫ baseFibreι c' π (ψ.comp g) = baseFibreι c'' π ψ := by
  unfold fibreIso baseFibreι
  erw [pullback.congrHom_hom]
  simp only [pullback.map, Category.comp_id]
  exact pullback.lift_fst _ _ _

end Fibre

section Model

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts restrictPts' specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  (h : KLOS.Neron.Setting k U T j π) {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)
  (s s' : Localization.Away f')
  (H3 : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
      β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) → GoodAt c' π 𝒥 P.PB β)
  (H4 : ∀ {L : Type u} [Field L] (β β' : P.cov.B →+* L) (ψ : Localization.Away f' →+* L)
      (hβ : β.comp (algebraMap (Localization.Away f') P.cov.B) = ψ)
      (hβ' : β'.comp (algebraMap (Localization.Away f') P.cov.B) = ψ),
      β (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      β' (algebraMap (Localization.Away f') P.cov.B s') ≠ 0 →
      ∀ b : PtsAt 𝒥 ψ, clsFor c' π 𝒥 P.PB β ψ hβ b = clsFor c' π 𝒥 P.PB β' ψ hβ' b)
  {f'' : k[X]} [Algebra (Localization.Away f') (Localization.Away f'')]
  [IsLocalization.Away (P.cov.a * s * s') (Localization.Away f'')]
  (c'' : Chart (j ≫ P1.toSpec k) f'')
  (hι : c''.ι = Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f')
    (Localization.Away f''))) ≫ c'.ι)
/-- Degree-zero classes of the restricted fibre, transported. -/
def eqv {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L) :=
  picDegZeroEquiv (fibreIso π c' c'' (algebraMap (Localization.Away f') (Localization.Away f''))
    hι ψ) (baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))))
    (baseFibreπ c'' π ψ) (fibreIso_hom_π π c' c'' _ hι ψ)

variable [CharZero k] {L : Type u} [Field L]

/-- The Abel–Jacobi map of the restricted abelian scheme. -/
def ajR (ψ : Localization.Away f'' →+* L) (hψ : EssFT ψ) :
    Multiplicative (picDegZero (baseFibreπ c'' π ψ)) →*
      PtsAt (restrictGrpObj (Localization.Away f'') 𝒥) ψ :=
  (restrictPts 𝒥 ψ).symm.toMonoidHom.comp ((ajA h P s s' H3 H4 ψ hψ).comp
    (eqv c'' hι ψ).symm.toMonoidHom)

theorem ajR_injective [IsDomain (Localization.Away f'')] (ψ : Localization.Away f'' →+* L)
    (hψ : EssFT ψ) : Function.Injective (ajR h P s s' H3 H4 c'' hι ψ hψ) :=
  (restrictPts 𝒥 ψ).symm.injective.comp ((ajA_injective h P s s' H3 H4 ψ hψ).comp
    (eqv c'' hι ψ).symm.injective)

theorem ajR_surjective [IsDomain (Localization.Away f'')] (ψ : Localization.Away f'' →+* L)
    (hψ : EssFT ψ)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c'' π ψ, σ ≫ baseFibreπ c'' π ψ = 𝟙 _) :
    Function.Surjective (ajR h P s s' H3 H4 c'' hι ψ hψ) := by
  obtain ⟨σ, hσ⟩ := hpt
  have hpt' : ∃ σ' : Spec (CommRingCat.of L) ⟶ baseFibre c' π
      (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))),
      σ' ≫ baseFibreπ c' π (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) =
        𝟙 _ :=
    ⟨σ ≫ (fibreIso π c' c'' _ hι ψ).hom, by
      rw [Category.assoc, fibreIso_hom_π]; exact hσ⟩
  exact (restrictPts 𝒥 ψ).symm.surjective.comp ((ajA_surjective h P s s' H3 H4 ψ hψ hpt').comp
    (eqv c'' hι ψ).symm.surjective)

theorem fibreIso_inv_cls (x : T.picardGroup) (ψ : Localization.Away f'' →+* L) :
    pullbackPicardHom (fibreIso π c' c'' _ hι ψ).inv
      (pullbackPicardHom (baseFibreι c'' π ψ) x) =
    pullbackPicardHom (baseFibreι c' π
      (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))) x := by
  rw [← pullbackPicardHom_comp_apply, ← fibreIso_hom_ι π c' c'' _ hι ψ, Iso.inv_hom_id_assoc]

include hι in
theorem hall_of (x : T.picardGroup) (ψ : Localization.Away f'' →+* L)
    (hx : pullbackPicardHom (baseFibreι c'' π ψ) x ∈ picDegZero (baseFibreπ c'' π ψ)) :
    pullbackPicardHom (baseFibreι c' π
      (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))) x ∈
      picDegZero (baseFibreπ c' π
        (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f'')))) := by
  rw [← fibreIso_inv_cls c'' hι x ψ]
  have := (mem_picDegZero_pullback_iff (fibreIso π c' c'' _ hι ψ).inv
    (baseFibreπ c'' π ψ) (baseFibreπ c' π
      (ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))))
    (by rw [← fibreIso_hom_π π c' c'' _ hι ψ, Iso.inv_hom_id_assoc]) _).2 hx
  exact this

theorem eqv_symm_val {ψ : Localization.Away f'' →+* L}
    (z : picDegZero (baseFibreπ c'' π ψ)) :
    (Multiplicative.toAdd ((eqv c'' hι ψ).symm (Multiplicative.ofAdd z))).1 =
      pullbackPicardHom (fibreIso π c' c'' _ hι ψ).inv z.1 := rfl

theorem ajR_cancel (ψ : Localization.Away f'' →+* L) (hψ : EssFT ψ)
    (z : Multiplicative (picDegZero (baseFibreπ c'' π ψ))) :
    restrictPts 𝒥 ψ (ajR h P s s' H3 H4 c'' hι ψ hψ z) =
      ajA h P s s' H3 H4 ψ hψ ((eqv c'' hι ψ).symm z) := by
  unfold ajR
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.apply_symm_apply]

theorem restrictPts_ofSection (s0 : Sections (restrictGrpObj (Localization.Away f'') 𝒥))
    (ψ : Localization.Away f'' →+* L) :
    restrictPts 𝒥 ψ (PtsAt.ofSection _ ψ s0) =
      PtsAt.map 𝒥 ψ rfl (restrictPts' 𝒥 (RingHom.id _)
        (algebraMap (Localization.Away f') (Localization.Away f'')) (RingHom.id_comp _)
        (PtsAt.ofSection _ (RingHom.id _) s0)) := by
  have := KLOS.MordellWeil.Weak.Spreading.restrictPts'_map 𝒥 (ψ := RingHom.id (Localization.Away f''))
    (ψ₁ := algebraMap (Localization.Away f') (Localization.Away f'')) (RingHom.id_comp _)
    (ψ' := ψ) (ψ₁' := ψ.comp (algebraMap (Localization.Away f') (Localization.Away f''))) rfl
    ψ (RingHom.comp_id ψ) rfl (PtsAt.ofSection _ (RingHom.id _) s0)
  rw [PtsAt.map_ofSection] at this
  exact this

theorem ajR_spec [IsDomain (Localization.Away f'')] (ha : P.cov.a * s * s' ≠ 0)
    (x : T.picardGroup)
    (hall : ∀ {L : Type u} [Field L] (ψ : Localization.Away f'' →+* L),
      pullbackPicardHom (baseFibreι c'' π ψ) x ∈ picDegZero (baseFibreπ c'' π ψ))
    (s0 : Sections (restrictGrpObj (Localization.Away f'') 𝒥))
    (hs0 : PtsAt.ofSection _ (algebraMap (Localization.Away f'') (FractionRing (Localization.Away f''))) s0 =
      ajR h P s s' H3 H4 c'' hι _ (essFT_algebraMap_fractionRing _)
        (Multiplicative.ofAdd ⟨_, hall (algebraMap (Localization.Away f'')
          (FractionRing (Localization.Away f'')))⟩))
    (ψ : Localization.Away f'' →+* L) (hψ : EssFT ψ) :
    PtsAt.ofSection _ ψ s0 = ajR h P s s' H3 H4 c'' hι ψ hψ (Multiplicative.ofAdd ⟨_, hall ψ⟩) := by
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = restrictPts' 𝒥 (RingHom.id _)
      (algebraMap (Localization.Away f') (Localization.Away f'')) (RingHom.id_comp _)
      (PtsAt.ofSection _ (RingHom.id (Localization.Away f'')) s0) := ⟨_, rfl⟩
  have key : ∀ {L' : Type u} [Field L'] (ψ' : Localization.Away f'' →+* L') (hψ' : EssFT ψ'),
      restrictPts 𝒥 ψ' (ajR h P s s' H3 H4 c'' hι ψ' hψ' (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c'' π ψ') x, hall ψ'⟩)) =
      ajA h P s s' H3 H4 ψ' hψ'
        (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c' π (ψ'.comp (algebraMap (Localization.Away f') (Localization.Away f'')))) x, hall_of c'' hι x ψ' (hall ψ')⟩) := by
    intro L' _ ψ' hψ'
    refine (ajR_cancel h P s s' H3 H4 c'' hι ψ' hψ' (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c'' π ψ') x, hall ψ'⟩)).trans ?_
    congr 1
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact fibreIso_inv_cls c'' hι x ψ'
  have e1 : ∀ {L' : Type u} [Field L'] (ψ' : Localization.Away f'' →+* L'),
      restrictPts 𝒥 ψ' (PtsAt.ofSection _ ψ' s0) = PtsAt.map 𝒥 ψ' rfl sg := by
    intro L' _ ψ'
    rw [hsg]
    exact restrictPts_ofSection s0 ψ'
  have hη : EssFT (algebraMap (Localization.Away f'') (FractionRing (Localization.Away f''))) :=
    essFT_algebraMap_fractionRing _
  have h1 : PtsAt.map 𝒥 (algebraMap (Localization.Away f'')
      (FractionRing (Localization.Away f''))) rfl sg =
      ajA h P s s' H3 H4 (algebraMap (Localization.Away f'')
        (FractionRing (Localization.Away f''))) hη
        (Multiplicative.ofAdd ⟨pullbackPicardHom (baseFibreι c' π
          ((algebraMap (Localization.Away f'') (FractionRing (Localization.Away f''))).comp
            (algebraMap (Localization.Away f') (Localization.Away f'')))) x,
          hall_of c'' hι x _ (hall _)⟩) :=
    (e1 _).symm.trans ((congrArg (restrictPts 𝒥 _) hs0).trans (key _ hη))
  have h2 := ajA_spec h P s s' H3 H4 ha sg x (fun ψ' => hall_of c'' hι x ψ' (hall ψ')) h1 ψ hψ
  exact (restrictPts 𝒥 ψ).injective ((e1 ψ).trans (h2.trans (key ψ hψ).symm))

end Model

end KLOS.Neron.Spec.R2.L6

end
