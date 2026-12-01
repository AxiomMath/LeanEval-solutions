module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs

set_option maxSynthPendingDepth 3

/-!
# Weil's theorem with field-point isomorphisms only for essentially finite type fields
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open CartesianMonoidalCategory

universe u

namespace KLOS.Neron.Spec

section Residue

/-- The residue field of a point of a scheme locally of finite type over a field `L` is essentially of
finite type over `L`. -/
theorem essFT_residueField {L : Type u} [Field L] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType s] (x : X) (ρ : L →+* X.residueField x)
    (hρ : Spec.map (CommRingCat.ofHom ρ) = X.fromSpecResidueField x ≫ s) : EssFT ρ := by
  have h1 : (s.residueFieldMap x).hom.EssFiniteType :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap s x)
  haveI := (s x).isPrime
  let iot : L →+* (Spec (CommRingCat.of L)).residueField (s x) :=
    ((Scheme.Spec.residueFieldIso (CommRingCat.of L) (s x)).inv.hom).comp
      (algebraMap L (s x).asIdeal.ResidueField)
  have hiot : (Spec (CommRingCat.of L)).fromSpecResidueField (s x) =
      Spec.map (CommRingCat.ofHom iot) := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp]
    rfl
  have hsurj : Function.Surjective iot := by
    have hinv : Function.Surjective
        (Scheme.Spec.residueFieldIso (CommRingCat.of L) (s x)).inv.hom :=
      (ConcreteCategory.bijective_of_isIso
        (Scheme.Spec.residueFieldIso (CommRingCat.of L) (s x)).inv).2
    have halg : Function.Surjective (algebraMap L (s x).asIdeal.ResidueField) := by
      intro y
      obtain ⟨c, hc⟩ := (Ideal.algEquivResidueFieldOfField (s x).asIdeal).surjective y
      exact ⟨c, by rw [← hc]; simpa using ((Ideal.algEquivResidueFieldOfField
        (s x).asIdeal).commutes c)⟩
    exact hinv.comp halg
  have hρ2 : Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom ((s.residueFieldMap x).hom.comp iot)) := by
    rw [hρ, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s x, hiot, ← Spec.map_comp]
    rfl
  have hρ3 : ρ = (s.residueFieldMap x).hom.comp iot := congrArg CommRingCat.Hom.hom (Spec.map_inj.1 hρ2)
  rw [hρ3]
  exact RingHom.EssFiniteType.comp (RingHom.FiniteType.essFiniteType (RingHom.FiniteType.of_surjective iot hsurj)) h1

end Residue


section Core

variable {K : Type u} [Field K]

/-- Generic point datum, with essentially-finite-type bookkeeping. -/
structure GenericDataE (J : Over (Spec (CommRingCat.of K))) [GrpObj J] where
  L0 : Type u
  [field : Field L0]
  φ0 : K →+* L0
  hφ0 : EssFT φ0
  ξ : PtsAt J φ0
  spread : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ → ∀ (x : PtsAt J φ),
    ∃ (M : Type u) (_ : Field M) (ρ : L →+* M) (ρ0 ρ0' : L0 →+* M)
      (h0 : ρ0.comp φ0 = ρ.comp φ) (h0' : ρ0'.comp φ0 = ρ.comp φ), EssFT (ρ.comp φ) ∧
      PtsAt.map J ρ rfl x * PtsAt.map J ρ0 h0 ξ = PtsAt.map J ρ0' h0' ξ

attribute [instance] GenericDataE.field

variable {J J' : Over (Spec (CommRingCat.of K))} [GrpObj J] [GrpObj J'] [IsCommMonObj J]
  [IsCommMonObj J'] [IsAbelianVariety K J] [IsAbelianVariety K J']

/-- **Algebraic core of Weil's theorem**, for natural isomorphisms on essentially finite type
fields only. -/
theorem exists_hom_of_genericE (D : GenericDataE J)
    (θ : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ → (PtsAt J φ ≃* PtsAt J' φ))
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L) (φ' : K →+* L')
      (h : ρ.comp φ = φ') (hφ : EssFT φ) (hφ' : EssFT φ') (w : PtsAt J φ),
      θ φ' hφ' (PtsAt.map J ρ h w) = PtsAt.map J' ρ h (θ φ hφ w))
    (Θ0 : J ⟶ J') (hΘ0 : D.ξ ≫ Θ0 = θ D.φ0 D.hφ0 D.ξ) :
    ∃ H : J ⟶ J', IsMonHom H ∧
      ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ) (x : PtsAt J φ), θ φ hφ x = x ≫ H := by
  let c0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ J' := η[J] ≫ Θ0
  let H : J ⟶ J' := Θ0 * (toUnit J ≫ c0)⁻¹
  have hH : ∀ {X : Over (Spec (CommRingCat.of K))} (z : X ⟶ J),
      z ≫ H = (z ≫ Θ0) * (toUnit X ≫ c0)⁻¹ := by
    intro X z
    simp only [H]
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc z (toUnit J), comp_toUnit]
  have hU : toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
  have h1 : η[J] ≫ H = η[J'] := by
    rw [hH, hU, Category.id_comp]
    show c0 * c0⁻¹ = η[J']
    rw [mul_inv_cancel]
    have hone : (toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) ≫ η[J'] : 𝟙_ _ ⟶ J') = 1 :=
      (CategoryTheory.Hom.one_def).symm
    rw [hU, Category.id_comp] at hone
    exact hone.symm
  haveI hHm : IsMonHom H := KLOS.AV.isMonHom_of_unit_comp H h1
  refine ⟨H, hHm, ?_⟩
  intro L _ φ hφ x
  obtain ⟨M, _, ρ, ρ0, ρ0', h0, h0', hM, hprod⟩ := D.spread φ hφ x
  apply ptsAt_map_injective ρ (rfl : ρ.comp φ = ρ.comp φ)
  rw [← hθ ρ φ _ rfl hφ hM x]
  have key : ∀ (ρ' : D.L0 →+* M) (h : ρ'.comp D.φ0 = ρ.comp φ),
      θ (ρ.comp φ) hM (PtsAt.map J ρ' h D.ξ) = PtsAt.map J ρ' h D.ξ ≫ Θ0 := by
    intro ρ' h
    rw [hθ ρ' D.φ0 (ρ.comp φ) h D.hφ0 hM, ← hΘ0]
    simp [PtsAt.map]
  have hK0 := key ρ0 h0
  have hK1 := key ρ0' h0'
  generalize PtsAt.map J ρ0 h0 D.ξ = ξM at hprod hK0
  generalize PtsAt.map J ρ0' h0' D.ξ = P at hprod hK1
  have hR : PtsAt.map J' ρ rfl (x ≫ H) = PtsAt.map J ρ rfl x ≫ H := by simp [PtsAt.map]
  rw [hR]
  generalize PtsAt.map J ρ rfl x = xM at hprod ⊢
  have e1 : θ (ρ.comp φ) hM xM * (ξM ≫ Θ0) = P ≫ Θ0 := by
    rw [← hK0, ← hK1, ← hprod, map_mul]
  have e2 : (P ≫ Θ0) * (toUnit _ ≫ c0)⁻¹ =
      (xM ≫ Θ0 * (toUnit _ ≫ c0)⁻¹) * (ξM ≫ Θ0 * (toUnit _ ≫ c0)⁻¹) := by
    have := comp_mul_of_isMonHom H xM ξM
    rw [hprod, hH, hH, hH] at this
    exact this
  rw [← e1] at e2
  have e3 : θ (ρ.comp φ) hM xM * (ξM ≫ Θ0) =
      ((xM ≫ Θ0) * (toUnit _ ≫ c0)⁻¹) * (ξM ≫ Θ0) := by
    refine mul_right_cancel (b := (toUnit _ ≫ c0)⁻¹) ?_
    rw [e2]
    exact (mul_assoc _ _ _).symm
  have e4 := mul_right_cancel e3
  rw [e4, hH]

end Core


section Spread

variable {K : Type u} [Field K] {J : Over (Spec (CommRingCat.of K))} [GrpObj J]
  {L : Type u} [Field L] (φ : K →+* L)

theorem exists_spreadE [IsAbelianVariety K J] (hφ : EssFT φ) (x : PtsAt J φ) :
    ∃ (M : Type u) (_ : Field M) (ρ : L →+* M) (ρ0 ρ0' : gptField J →+* M)
      (h0 : ρ0.comp (gptφ J) = ρ.comp φ) (h0' : ρ0'.comp (gptφ J) = ρ.comp φ),
      EssFT (ρ.comp φ) ∧
      PtsAt.map J ρ rfl x * PtsAt.map J ρ0 h0 (gptξ J) = PtsAt.map J ρ0' h0' (gptξ J) := by
  haveI hZ : IsIntegral (J ⊗ XL φ).left := by
    letI : Algebra K L := φ.toAlgebra
    exact (geometricallyIntegral_iff_isIntegral_pullback J.hom).1 inferInstance L
  haveI : Surjective (fst J (XL φ)).left := by
    have : Surjective (Spec.map (CommRingCat.ofHom φ)) :=
      ⟨fun y => ⟨(default : Spec (.of L)), Subsingleton.elim _ _⟩⟩
    show Surjective (pullback.fst J.hom (Spec.map (CommRingCat.ofHom φ)))
    infer_instance
  let Z := J ⊗ XL φ
  let ζ : Z.left := genericPoint Z.left
  let q : Z ⟶ J := translateL φ x ≫ fst J (XL φ)
  haveI : Surjective q.left := by
    show Surjective ((translateL φ x).left ≫ (fst J (XL φ)).left)
    infer_instance
  obtain ⟨ρ0c, hρ0c⟩ := exists_function_field_map (fst J (XL φ)).left
  obtain ⟨ρ0'c, hρ0'c⟩ := exists_function_field_map q.left
  let g : Spec (Z.left.residueField (genericPoint Z.left)) ⟶ Z.left :=
    Z.left.fromSpecResidueField (genericPoint Z.left)
  let ρ : L →+* (Z.left.residueField (genericPoint Z.left)) :=
    (Spec.preimage (g ≫ (snd J (XL φ)).left)).hom
  have hρ : Spec.map (CommRingCat.ofHom ρ) = g ≫ (snd J (XL φ)).left :=
    Spec.map_preimage (g ≫ (snd J (XL φ)).left)
  have hψ : Spec.map (CommRingCat.ofHom (ρ.comp φ)) = g ≫ Z.hom := by
    rw [show CommRingCat.ofHom (ρ.comp φ) = CommRingCat.ofHom φ ≫ CommRingCat.ofHom ρ from rfl,
      Spec.map_comp, hρ, Category.assoc]
    congr 1
    exact Over.w (snd J (XL φ))
  have h0 : ρ0c.hom.comp (gptφ J) = ρ.comp φ := by
    apply ringHom_eq_of_spec_eq
    rw [hψ, show CommRingCat.ofHom (ρ0c.hom.comp (gptφ J)) =
      CommRingCat.ofHom (gptφ J) ≫ ρ0c from rfl, Spec.map_comp, gpt_spec, ← Category.assoc,
      ← hρ0c, Category.assoc, Over.w (fst J (XL φ))]
  have h0' : ρ0'c.hom.comp (gptφ J) = ρ.comp φ := by
    apply ringHom_eq_of_spec_eq
    rw [hψ, show CommRingCat.ofHom (ρ0'c.hom.comp (gptφ J)) =
      CommRingCat.ofHom (gptφ J) ≫ ρ0'c from rfl, Spec.map_comp, gpt_spec, ← Category.assoc,
      ← hρ0'c, Category.assoc, Over.w q]
  have hρE : EssFT ρ := by
    haveI : LocallyOfFiniteType (snd J (XL φ)).left := by
      show LocallyOfFiniteType (pullback.snd J.hom (Spec.map (CommRingCat.ofHom φ)))
      infer_instance
    exact essFT_residueField (snd J (XL φ)).left (genericPoint Z.left) ρ hρ
  refine ⟨_, inferInstance, ρ, ρ0c.hom, ρ0'c.hom, h0, h0', essFT_comp φ ρ hφ hρE, ?_⟩
  let G : Over.mk (Spec.map (CommRingCat.ofHom (ρ.comp φ))) ⟶ Z := Over.homMk g (by
    simpa using hψ.symm)
  have hGf : G ≫ fst J (XL φ) = PtsAt.map J ρ0c.hom h0 (gptξ J) := by
    apply Over.OverMorphism.ext
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left, gptξ, G]
    exact hρ0c
  have hGq : G ≫ q = PtsAt.map J ρ0'c.hom h0' (gptξ J) := by
    apply Over.OverMorphism.ext
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left, gptξ, G]
    exact hρ0'c
  have hGs : G ≫ snd J (XL φ) = ptsHom ρ (rfl : ρ.comp φ = ρ.comp φ) := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, ptsHom, Over.homMk_left, G]
    exact hρ.symm
  have e : PtsAt.map J ρ rfl x = G ≫ snd J (XL φ) ≫ x := by
    rw [← Category.assoc, hGs]; rfl
  rw [e, ← hGf, ← hGq, ← MonObj.comp_mul]
  congr 1
  exact (translateL_fst φ x).symm

end Spread


section Final

variable {K : Type u} [Field K] (J J' : Over (Spec (CommRingCat.of K))) [GrpObj J] [GrpObj J']
  [IsAbelianVariety K J] [IsAbelianVariety K J']

theorem essFT_gptφ : EssFT (gptφ J) := by
  haveI : LocallyOfFiniteType J.hom := inferInstance
  exact essFT_residueField J.hom (genericPoint J.left) (gptφ J) (gpt_spec J)

/-- The canonical generic point datum, with essentially finite type bookkeeping. -/
def genericDataE : GenericDataE J where
  L0 := gptField J
  φ0 := gptφ J
  hφ0 := essFT_gptφ J
  ξ := gptξ J
  spread := fun φ hφ x => exists_spreadE φ hφ x

/-- **Weil's theorem** for natural isomorphisms defined on essentially finite type fields only. -/
theorem weil_iso_of_pts_ess
    (θ : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ → (PtsAt J φ ≃* PtsAt J' φ))
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L) (φ' : K →+* L')
      (h : ρ.comp φ = φ') (hφ : EssFT φ) (hφ' : EssFT φ') (w : PtsAt J φ),
      θ φ' hφ' (PtsAt.map J ρ h w) = PtsAt.map J' ρ h (θ φ hφ w)) :
    ∃ Θ : J ≅ J', IsMonHom Θ.hom ∧
      ∀ {L : Type u} [Field L] (φ : K →+* L) (hφ : EssFT φ) (w : PtsAt J φ),
        θ φ hφ w = w ≫ Θ.hom := by
  haveI : IsCommMonObj J := isCommMonObj_of_isProper_of_geometricallyIntegral J
  haveI : IsCommMonObj J' := isCommMonObj_of_isProper_of_geometricallyIntegral J'
  obtain ⟨Θ0, hΘ0⟩ := weil_extend_rational J J' (θ (gptφ J) (essFT_gptφ J) (gptξ J))
  obtain ⟨H, hH, hHθ⟩ := exists_hom_of_genericE (genericDataE J) θ hθ Θ0 hΘ0
  let θ' : ∀ {L : Type u} [Field L] (φ : K →+* L), EssFT φ → (PtsAt J' φ ≃* PtsAt J φ) :=
    fun φ hφ => (θ φ hφ).symm
  have hθ' : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L)
      (φ' : K →+* L') (h : ρ.comp φ = φ') (hφ : EssFT φ) (hφ' : EssFT φ') (w : PtsAt J' φ),
      θ' φ' hφ' (PtsAt.map J' ρ h w) = PtsAt.map J ρ h (θ' φ hφ w) := by
    intro L L' _ _ ρ φ φ' h hφ hφ' w
    apply (θ φ' hφ').injective
    simp only [θ', MulEquiv.apply_symm_apply]
    rw [hθ ρ φ φ' h hφ hφ', MulEquiv.apply_symm_apply]
  obtain ⟨Θ0', hΘ0'⟩ := weil_extend_rational J' J (θ' (gptφ J') (essFT_gptφ J') (gptξ J'))
  obtain ⟨H', hH', hHθ'⟩ := exists_hom_of_genericE (genericDataE J') θ' hθ' Θ0' hΘ0'
  have key : ∀ {X Y : Over (Spec (CommRingCat.of K))} [GrpObj X] [GrpObj Y]
      [IsAbelianVariety K X] [IsAbelianVariety K Y] (F G : X ⟶ Y)
      (h : gptξ X ≫ F = gptξ X ≫ G), F = G := by
    intro X Y _ _ _ _ F G h
    apply Over.OverMorphism.ext
    refine ext_of_isDominant_of_isSeparated Y.hom (by rw [Over.w, Over.w])
      (X.left.fromSpecResidueField (genericPoint X.left)) ?_
    have := congrArg Over.Hom.left h
    simpa [gptξ] using this
  have h1 : H ≫ H' = 𝟙 J := by
    apply key
    rw [← Category.assoc, ← hHθ (gptφ J) (essFT_gptφ J) (gptξ J),
      ← hHθ' (gptφ J) (essFT_gptφ J) _, Category.comp_id]
    exact (θ _ _).symm_apply_apply _
  have h2 : H' ≫ H = 𝟙 J' := by
    apply key
    rw [← Category.assoc, ← hHθ' (gptφ J') (essFT_gptφ J') (gptξ J'),
      ← hHθ (gptφ J') (essFT_gptφ J') _, Category.comp_id]
    exact (θ _ _).apply_symm_apply _
  exact ⟨⟨H, H', h1, h2⟩, hH, fun φ hφ w => hHθ φ hφ w⟩

end Final

end KLOS.Neron.Spec

end
