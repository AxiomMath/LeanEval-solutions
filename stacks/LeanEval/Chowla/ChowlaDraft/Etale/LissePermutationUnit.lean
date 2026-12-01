module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LissePermutationDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafStalkLinear
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.TorsorPermutationVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The adjunction unit of a connected finite étale cover is the lisse sheaf of the constants

For a connected finite étale cover `g : V ⟶ X` (both connected), the isomorphism
`ℱ_{ℤ/m[Y]} ≅ g_* ℱ_{ℤ/m}` of `nonempty_lisseEtaleSheaf_permModule_iso` (reproved here, keeping
track of the construction) identifies the adjunction unit `ℱ_{ℤ/m} → g_* g⁻¹ ℱ_{ℤ/m}` with the
lisse sheaf of the constants `permConst : ℤ/m → ℤ/m[Y]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.GroupCohomology

universe u

namespace Stacks.EtaleCohomology

/-- A natural family of bijections `Hom(Z, X) ≃ Hom(Z, Y)` is induced by an isomorphism `κ`. -/
theorem exists_iso_of_natural_equiv {C : Type*} [Category C] {X Y : C}
    (p : ∀ {Z : C}, (Z ⟶ X) → (Z ⟶ Y)) (q : ∀ {Z : C}, (Z ⟶ Y) → (Z ⟶ X))
    (h₁ : ∀ {Z : C} (f : Z ⟶ X), q (p f) = f) (h₂ : ∀ {Z : C} (f : Z ⟶ Y), p (q f) = f)
    (n : ∀ {Z Z' : C} (f : Z' ⟶ Z) (g : Z ⟶ X), p (f ≫ g) = f ≫ p g) :
    ∃ κ : X ≅ Y, ∀ {Z : C} (h : Z ⟶ X), h ≫ κ.hom = p h := by
  have hp : ∀ {Z : C} (h : Z ⟶ X), h ≫ p (𝟙 X) = p h := fun h => by
    rw [← n, Category.comp_id]
  have hq : ∀ {Z : C} (h : Z ⟶ Y), h ≫ q (𝟙 Y) = q h := fun h => by
    rw [← h₁ (h ≫ q (𝟙 Y)), n, h₂, Category.comp_id]
  refine ⟨⟨p (𝟙 X), q (𝟙 Y), ?_, ?_⟩, fun h => hp h⟩
  · rw [hq, h₁]
  · rw [hp, h₂]

section DirectImage

attribute [local instance] moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) {X V : B.Scheme} [ConnectedSpace X.1] [ConnectedSpace V.1]
  (g : V ⟶ X) [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
  (y : GeometricPoint V.1) (m : ℕ) [NeZero m] (hg : finiteEtale g.hom)
  [Fintype ((finiteEtaleFiberFunctor (y.map g.hom)).obj (finiteEtaleOverSource hg))]
  (hY : ∀ z : (finiteEtaleFiberFunctor (y.map g.hom)).obj (finiteEtaleOverSource hg),
    IsOpen (MulAction.stabilizer (EtaleFundamentalGroup X.1 (y.map g.hom)) z :
      Set (EtaleFundamentalGroup X.1 (y.map g.hom))))

/-- **The adjunction unit of a connected finite étale cover is `ℱ_{permConst}`.** -/
theorem exists_iso_unit_eq_lisseEtaleSheaf_permConst :
    ∃ e : (etaleModuleDirectImage.{u, 0} (ZMod m) g.hom).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod m) g.hom).obj
          ((lisseEtaleSheaf B X (y.map g.hom) (ZMod m)).obj (trivialContinuousModule m))) ≅
      (lisseEtaleSheaf B X (y.map g.hom) (ZMod m)).obj (permModule m PUnit.{u + 2} hY),
      (etaleModuleInverseImageAdj.{u, 0} (ZMod m) g.hom).unit.app
          ((lisseEtaleSheaf B X (y.map g.hom) (ZMod m)).obj (trivialContinuousModule m)) ≫
          e.hom =
        (lisseEtaleSheaf B X (y.map g.hom) (ZMod m)).map (permConst m hY) := by
  let Λ := ZMod m
  let EX := finiteTypeLocallyConstantModuleSheafEquivalence B X (y.map g.hom) Λ
  let EV := finiteTypeLocallyConstantModuleSheafEquivalence B V y Λ
  let Λt : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup V.1 y) :=
    trivialContinuousModule m
  let LV := (lisseSheaf B V y Λ).obj Λt
  have hLV : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ
      (SmallEtale.topology B V.1 V.2) LV := (EV.inverse.obj Λt).property
  let H := (B.smallPushforward g (ModuleCat.{u + 1} Λ)).obj LV
  have hH := isFiniteTypeLocallyConstant_smallPushforward_of_isFinite_of_etale B g Λ LV hLV
  obtain ⟨Q', ⟨ε⟩⟩ : ∃ Q' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ
      (EtaleFundamentalGroup X.1 (y.map g.hom)),
      Nonempty ((lisseEtaleSheaf B X (y.map g.hom) Λ).obj Q' ≅
        (etaleModuleDirectImage.{u, 0} Λ g.hom).obj ((lisseEtaleSheaf B V y Λ).obj Λt)) :=
    ⟨EX.functor.obj ⟨H, hH⟩,
      ⟨(SmallEtale.sheafEquiv B X.1 X.2 (ModuleCat.{u + 1} Λ)).functor.mapIso
        ((ObjectProperty.ι _).mapIso (EX.unitIso.app ⟨H, hH⟩).symm) ≪≫
      (SmallEtale.sheafEquivFunctorPushforwardBaseChangeIso B g (ModuleCat.{u + 1} Λ)).app LV⟩⟩
  obtain ⟨α⟩ := nonempty_lisseEtaleSheaf_comp_etaleModuleInverseImage_iso B g y Λ
  let FX := lisseEtaleSheafFullyFaithful B X (y.map g.hom) Λ
  let FV := lisseEtaleSheafFullyFaithful B V y Λ
  let adj := etaleModuleInverseImageAdj.{u, 0} Λ g.hom
  let φ := etaleFundamentalGroupMap g.hom y
  have hstab : φ.toMonoidHom.range = MulAction.stabilizer _ (finiteEtaleOverSourcePoint hg y) :=
    range_etaleFundamentalGroupMap_eq_stabilizer hg y
  have : ConnectedSpace (finiteEtaleOverSource hg).left := inferInstanceAs (ConnectedSpace V.1)
  have htrans : ∀ z, ∃ σ : EtaleFundamentalGroup X.1 (y.map g.hom),
      σ • finiteEtaleOverSourcePoint hg y = z :=
    exists_smul_eq_of_connectedSpace_left _ _
  let R := resTrivialHomEquiv m φ hY hstab htrans
  let Ψ : ∀ Z : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ
      (EtaleFundamentalGroup X.1 (y.map g.hom)),
      (Z ⟶ Q') ≃ ((finiteTypeContinuousModuleRes Λ φ).obj Z ⟶ Λt) := fun Z =>
    ((((FX.homEquiv).trans ((Iso.refl _).homCongr ε)).trans (adj.homEquiv _ _).symm).trans
      ((α.app Z).homCongr (Iso.refl _))).trans FV.homEquiv.symm
  have hΨ : ∀ {Z Z'} (f : Z' ⟶ Z) (h : Z ⟶ Q'),
      Ψ Z' (f ≫ h) = (finiteTypeContinuousModuleRes Λ φ).map f ≫ Ψ Z h := by
    intro Z Z' f h
    apply FV.map_injective
    simp only [Ψ, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
      Category.id_comp, Category.comp_id, Functor.FullyFaithful.homEquiv_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.map_comp,
      Functor.FullyFaithful.map_preimage]
    rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact (α.inv.naturality f).symm
  have hR : ∀ {Z Z' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ
      (EtaleFundamentalGroup X.1 (y.map g.hom))} (f : Z' ⟶ Z)
      (l : (finiteTypeContinuousModuleRes Λ φ).obj Z ⟶ Λt),
      R Z' ((finiteTypeContinuousModuleRes Λ φ).map f ≫ l) = f ≫ R Z l :=
    fun f l => resTrivialHomEquiv_naturality m φ hY hstab htrans f l
  -- the isomorphism `Q' ≅ ℤ/m[Y]`
  obtain ⟨κ, hκ⟩ := exists_iso_of_natural_equiv (X := Q') (Y := permModule m PUnit.{u + 2} hY)
    (fun {Z} h => R Z (Ψ Z h)) (fun {Z} Θ => (Ψ Z).symm ((R Z).symm Θ))
    (fun {Z} h => by simp only [Equiv.symm_apply_apply])
    (fun {Z} Θ => by simp only [Equiv.apply_symm_apply])
    (fun {Z Z'} f h => (congrArg (R Z') (hΨ f h)).trans (hR f (Ψ Z h)))
  -- `res (trivial) ≅ trivial`
  let ι : (finiteTypeContinuousModuleRes Λ φ).obj (trivialContinuousModule m) ≅ Λt :=
    finiteTypeContinuousModuleIsoOfLinearEquiv _ (LinearEquiv.refl _ _) fun σ v => rfl
  let T := (lisseEtaleSheaf B X (y.map g.hom) Λ).obj (trivialContinuousModule m)
  let β : (etaleModuleInverseImage.{u, 0} Λ g.hom).obj T ≅ (lisseEtaleSheaf B V y Λ).obj Λt :=
    α.app _ ≪≫ (lisseEtaleSheaf B V y Λ).mapIso ι
  refine ⟨(etaleModuleDirectImage.{u, 0} Λ g.hom).mapIso β ≪≫ ε.symm ≪≫
    (lisseEtaleSheaf B X (y.map g.hom) Λ).mapIso κ, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : trivialContinuousModule m ⟶ Q',
      (lisseEtaleSheaf B X (y.map g.hom) Λ).map w = adj.homEquiv _ _ β.hom ≫ ε.inv :=
    ⟨FX.preimage _, FX.map_preimage _⟩
  have hΨw : Ψ _ w = ι.hom := by
    apply FV.map_injective
    simp only [Ψ, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
      Category.id_comp, Category.comp_id, Functor.FullyFaithful.homEquiv_apply,
      Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage]
    rw [hw, Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply]
    simp [β]
  have key : adj.unit.app T ≫ ((etaleModuleDirectImage.{u, 0} Λ g.hom).mapIso β ≪≫ ε.symm ≪≫
      (lisseEtaleSheaf B X (y.map g.hom) Λ).mapIso κ).hom =
      (lisseEtaleSheaf B X (y.map g.hom) Λ).map (w ≫ κ.hom) := by
    rw [Functor.map_comp, hw]
    simp [Adjunction.homEquiv_unit]
  have hconst : R _ ι.hom = permConst m hY := by
    apply finiteTypeContinuousModule_hom_ext m
    intro p
    apply ULift.ext
    funext y' a
    rfl
  refine key.trans ?_
  rw [hκ, hΨw, hconst]

end DirectImage

end Stacks.EtaleCohomology
