module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.BaseU
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ProjectiveLineInfinity
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
public import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

set_option maxSynthPendingDepth 3

/-!
# `K(U)` is algebraically closed in `K(T)` for a family with integral geometric generic fibre
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt

variable {U : Scheme.{u}} [IsIntegral U]

/-- The morphism `Spec N ⟶ U` through the generic point attached to an extension `N` of `K(U)`. -/
def yN (N : Type u) [Field N] [Algebra U.functionField N] : Spec (.of N) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap U.functionField N)) ≫ U.fromSpecStalk (genericPoint U)

/-- The inclusion of a field into the function field of its spectrum. -/
def eps (N : Type u) [Field N] : N →+* (Spec (.of N)).functionField :=
  ((Spec (.of N)).germToFunctionField ⊤).hom.comp (Scheme.ΓSpecIso (.of N)).inv.hom

variable (N : Type u) [Field N] [Algebra U.functionField N]

theorem yN_closedPoint : yN (U := U) N (IsLocalRing.closedPoint (CommRingCat.of N) : Spec (CommRingCat.of N)) = genericPoint U := by
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap U.functionField N))
      (IsLocalRing.closedPoint (CommRingCat.of N) : Spec (CommRingCat.of N)) =
      IsLocalRing.closedPoint U.functionField := Spec_closedPoint
  show U.fromSpecStalk (genericPoint U) (Spec.map _ (IsLocalRing.closedPoint (CommRingCat.of N) : Spec (CommRingCat.of N))) = _
  rw [h1]
  exact Scheme.fromSpecStalk_closedPoint

instance isDominant_yN : IsDominant (yN (U := U) N) := by
  refine ⟨?_⟩
  have h : genericPoint U ∈ Set.range (yN (U := U) N) := ⟨(IsLocalRing.closedPoint (CommRingCat.of N) : Spec (CommRingCat.of N)), yN_closedPoint N⟩
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← (genericPoint_spec U).def]
  exact closure_mono (Set.singleton_subset_iff.mpr h)

theorem phi_yN :
    dominantFunctionFieldMap (yN (U := U) N) = (eps N).comp (algebraMap U.functionField N) := by
  ext f
  obtain ⟨V, hV, r, rfl⟩ := TopCat.Presheaf.germ_exist U.presheaf f
  set pt : Spec (CommRingCat.of N) := IsLocalRing.closedPoint (CommRingCat.of N) with hpt
  have hx : yN (U := U) N pt ∈ V := by rw [hpt, yN_closedPoint]; exact hV
  haveI : Nonempty V := ⟨⟨_, hV⟩⟩
  have hpre : yN (U := U) N ⁻¹ᵁ V = ⊤ := IsLocalRing.closed_point_mem_iff.mp hx
  haveI : Nonempty (yN (U := U) N ⁻¹ᵁ V) := ⟨⟨pt, hx⟩⟩
  have h1 := dominantFunctionFieldMap_germToFunctionField_of_mem (yN (U := U) N) pt V hx
    (yN (U := U) N ⁻¹ᵁ V) (show pt ∈ yN (U := U) N ⁻¹ᵁ V from hx) le_rfl r
  refine Eq.trans h1 ?_
  have e1 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
    (X := U) (CommRingCat.ofHom (algebraMap U.functionField N)) V hx
  have e2 := Scheme.germ_stalkClosedPointTo (yN (U := U) N) V hx
  have e3 := congrArg (fun φ => φ.hom r) e1
  have e4 := congrArg (fun φ => φ.hom r) e2
  have e5 : algebraMap U.functionField N ((U.presheaf.germ V (genericPoint U) hV).hom r) =
      (Functor.mapIso (Spec (CommRingCat.of N)).presheaf (eqToIso (hpre.symm)).op ≪≫
        Scheme.ΓSpecIso (CommRingCat.of N)).hom.hom ((yN (U := U) N).app V |>.hom r) :=
    e3.symm.trans e4
  rw [Scheme.Hom.appLE_eq_app]
  show _ = (eps N) (algebraMap U.functionField N ((U.presheaf.germ V (genericPoint U) hV).hom r))
  rw [e5]
  unfold eps
  simp only [RingHom.comp_apply, Iso.trans_hom, CommRingCat.hom_comp]
  rw [← ConcreteCategory.comp_apply (Scheme.ΓSpecIso (CommRingCat.of N)).hom,
    Iso.hom_inv_id, ConcreteCategory.id_apply]
  simp only [Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  erw [TopCat.Presheaf.germ_res_apply]

instance flat_yN : Flat (yN (U := U) N) := by
  haveI := flat_fromSpecStalk U (genericPoint U)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap U.functionField N))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  unfold yN
  infer_instance

/-- `Spec τ`. -/
abbrev specEnd (τ : N →+* N) : Spec (CommRingCat.of N) ⟶ Spec (CommRingCat.of N) :=
  Spec.map (CommRingCat.ofHom τ)

instance isDominant_specEnd (τ : N →+* N) : IsDominant (specEnd N τ) := by
  refine ⟨?_⟩
  have : Function.Surjective (specEnd N τ) := fun y =>
    ⟨y, (Subsingleton.elim (α := Spec (CommRingCat.of N)) _ _)⟩
  exact this.denseRange

theorem phi_specEnd_eps (τ : N →+* N) (n : N) :
    dominantFunctionFieldMap (specEnd N τ) (eps N n) = eps N (τ n) := by
  unfold eps
  simp only [RingHom.comp_apply]
  have h := dominantFunctionFieldMap_germToFunctionField_of_mem (specEnd N τ)
    (IsLocalRing.closedPoint (CommRingCat.of N) : Spec (CommRingCat.of N)) ⊤ trivial ⊤ trivial
    le_top ((Scheme.ΓSpecIso (.of N)).inv.hom n)
  rw [h]
  congr 1
  have h2 : (Spec.map (CommRingCat.ofHom τ)).appTop.hom ((Scheme.ΓSpecIso (.of N)).inv.hom n) =
      (Scheme.ΓSpecIso (.of N)).inv.hom (τ n) :=
    (congrArg (fun g => g.hom n) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom τ))).symm
  simp only [Scheme.Hom.appLE, Category.comp_id, CommRingCat.hom_comp, RingHom.comp_apply]
  exact h2

theorem specEnd_yN (σ : N ≃ₐ[U.functionField] N) :
    specEnd N (σ : N →+* N) ≫ yN (U := U) N = yN (U := U) N := by
  unfold yN specEnd
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact σ.commutes x

theorem specEnd_comp_symm (σ : N ≃ₐ[U.functionField] N) :
    specEnd N (σ : N →+* N) ≫ specEnd N (σ.symm : N →+* N) = 𝟙 _ := by
  unfold specEnd
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

section Fibre

variable {T : Scheme.{u}} [IsIntegral T] (π : T ⟶ U)

/-- The base change of `π` along `yN N`. -/
abbrev TN : Scheme.{u} := pullback π (yN (U := U) N)

/-- The first projection of `TN`. -/
abbrev cN : TN N π ⟶ T := pullback.fst π (yN (U := U) N)

/-- The second projection of `TN`. -/
abbrev sN : TN N π ⟶ Spec (.of N) := pullback.snd π (yN (U := U) N)

theorem isDominant_fst [IsIntegral (TN N π)] :
    IsDominant (cN N π) := by
  haveI : Flat (cN N π) := inferInstance
  refine ((tfae_isDominant_of_isIntegral (cN N π)).out 1 2).mpr ?_
  obtain ⟨z⟩ := (inferInstance : Nonempty (TN N π))
  have hgen := Flat.generalizingMap (cN N π)
  have hs : genericPoint T ⤳ cN N π z := (genericPoint_spec T).specializes trivial
  obtain ⟨x', -, hcx'⟩ := hgen hs
  have h1 : cN N π (genericPoint (TN N π)) ⤳ genericPoint T := by
    rw [← hcx']
    exact (((genericPoint_spec (TN N π)).specializes trivial :
      genericPoint (TN N π) ⤳ x').map (cN N π).continuous)
  exact (h1.antisymm ((genericPoint_spec T).specializes trivial)).eq

theorem isDominant_snd [IsIntegral (TN N π)] : IsDominant (sN N π) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (TN N π))
  refine ⟨?_⟩
  have : Function.Surjective (sN N π) := fun y =>
    ⟨z, (Subsingleton.elim (α := Spec (CommRingCat.of N)) _ _)⟩
  exact this.denseRange

section Fibre2

variable [IsIntegral (TN N π)] [IsDominant π]

/-- The embedding of `N` into the function field of the base change. -/
def lam : N →+* (TN N π).functionField :=
  haveI := isDominant_snd N π
  (dominantFunctionFieldMap (sN N π)).comp (eps N)

theorem comp_compat (f : U.functionField) :
    haveI := isDominant_fst N π
    dominantFunctionFieldMap (cN N π) (dominantFunctionFieldMap π f) =
      lam N π (algebraMap U.functionField N f) := by
  haveI := isDominant_fst N π
  haveI := isDominant_snd N π
  have h1 : dominantFunctionFieldMap (cN N π ≫ π) =
      (dominantFunctionFieldMap (cN N π)).comp (dominantFunctionFieldMap π) :=
    Stacks.Chow.dominantFunctionFieldMap_comp _ _
  have h2 : dominantFunctionFieldMap (sN N π ≫ yN (U := U) N) =
      (dominantFunctionFieldMap (sN N π)).comp (dominantFunctionFieldMap (yN (U := U) N)) :=
    Stacks.Chow.dominantFunctionFieldMap_comp _ _
  have h3 : dominantFunctionFieldMap (cN N π ≫ π) = dominantFunctionFieldMap (sN N π ≫ yN (U := U) N) :=
    Stacks.Chow.dominantFunctionFieldMap_congr _ _ pullback.condition
  have h4 := congrArg (fun g => g f) (h1.symm.trans (h3.trans h2))
  simp only [RingHom.comp_apply] at h4
  rw [h4, phi_yN]
  rfl

variable (σ : N ≃ₐ[U.functionField] N)

/-- The automorphism of the base change induced by `σ`. -/
def gσ : TN N π ⟶ TN N π :=
  pullback.lift (cN N π) (sN N π ≫ specEnd N (σ : N →+* N))
    (by rw [Category.assoc, specEnd_yN, pullback.condition])

@[simp] theorem gσ_fst : gσ N π σ ≫ cN N π = cN N π := pullback.lift_fst _ _ _

@[simp] theorem gσ_snd : gσ N π σ ≫ sN N π = sN N π ≫ specEnd N (σ : N →+* N) :=
  pullback.lift_snd _ _ _

instance isIso_gσ : IsIso (gσ N π σ) := by
  refine ⟨gσ N π σ.symm, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp
    · rw [Category.assoc, gσ_snd, ← Category.assoc, gσ_snd, Category.assoc, specEnd_comp_symm]
      simp
  · apply pullback.hom_ext
    · simp
    · rw [Category.assoc, gσ_snd, ← Category.assoc, gσ_snd, Category.assoc]
      have := specEnd_comp_symm N σ.symm
      rw [AlgEquiv.symm_symm] at this
      rw [this]
      simp

/-- The ring automorphism of the function field of the base change. -/
def gam : (TN N π).functionField →+* (TN N π).functionField :=
  dominantFunctionFieldMap (gσ N π σ)

theorem gam_cN (x : T.functionField) :
    haveI := isDominant_fst N π
    gam N π σ (dominantFunctionFieldMap (cN N π) x) = dominantFunctionFieldMap (cN N π) x := by
  haveI := isDominant_fst N π
  have h1 : dominantFunctionFieldMap (gσ N π σ ≫ cN N π) =
      (dominantFunctionFieldMap (gσ N π σ)).comp (dominantFunctionFieldMap (cN N π)) :=
    Stacks.Chow.dominantFunctionFieldMap_comp _ _
  have h2 : dominantFunctionFieldMap (gσ N π σ ≫ cN N π) = dominantFunctionFieldMap (cN N π) :=
    Stacks.Chow.dominantFunctionFieldMap_congr _ _ (gσ_fst N π σ)
  have := congrArg (fun g => g x) (h1.symm.trans h2)
  simp only [RingHom.comp_apply] at this
  exact this

theorem gam_lam (n : N) : gam N π σ (lam N π n) = lam N π (σ n) := by
  haveI := isDominant_snd N π
  have h1 : dominantFunctionFieldMap (gσ N π σ ≫ sN N π) =
      (dominantFunctionFieldMap (gσ N π σ)).comp (dominantFunctionFieldMap (sN N π)) :=
    Stacks.Chow.dominantFunctionFieldMap_comp _ _
  have h2 : dominantFunctionFieldMap (gσ N π σ ≫ sN N π) =
      dominantFunctionFieldMap (sN N π ≫ specEnd N (σ : N →+* N)) :=
    Stacks.Chow.dominantFunctionFieldMap_congr _ _ (gσ_snd N π σ)
  have h3 : dominantFunctionFieldMap (sN N π ≫ specEnd N (σ : N →+* N)) =
      (dominantFunctionFieldMap (sN N π)).comp (dominantFunctionFieldMap (specEnd N (σ : N →+* N))) :=
    Stacks.Chow.dominantFunctionFieldMap_comp _ _
  have h4 := congrArg (fun g => g (eps N n)) (h1.symm.trans (h2.trans h3))
  simp only [RingHom.comp_apply] at h4
  show gam N π σ (dominantFunctionFieldMap (sN N π) (eps N n)) = dominantFunctionFieldMap (sN N π) (eps N (σ n))
  exact h4.trans (congrArg (dominantFunctionFieldMap (sN N π)) (phi_specEnd_eps N (σ : N →+* N) n))

end Fibre2

end Fibre

section Main

variable {T : Scheme.{u}} [IsIntegral T] (π : T ⟶ U) [IsDominant π] [CharZero U.functionField]

/-- If all the base changes of `π` along `Spec N ⟶ U` (through the generic point) are integral,
then `K(U)` is algebraically closed in `K(T)`. -/
theorem mem_range_of_integral_fibres
    (hint : ∀ (N : Type u) [Field N] [Algebra U.functionField N], IsIntegral (TN N π)) :
    letI := (dominantFunctionFieldMap π).toAlgebra
    ∀ a : T.functionField, IsAlgebraic U.functionField a →
      a ∈ Set.range (algebraMap U.functionField T.functionField) := by
  intro a ha
  letI : Algebra U.functionField T.functionField := (dominantFunctionFieldMap π).toAlgebra
  set m := minpoly U.functionField a with hm
  have hirr : Irreducible m := minpoly.irreducible ha.isIntegral
  have hsep : m.Separable := hirr.separable
  let N := m.SplittingField
  haveI : IsGalois U.functionField N := IsGalois.of_separable_splitting_field hsep
  haveI := hint N
  haveI := isDominant_fst N π
  haveI := isDominant_snd N π
  let φc := dominantFunctionFieldMap (cN N π)
  have hφc : Function.Injective φc := (dominantFunctionFieldMap (cN N π)).injective
  -- `a' = φc a` is a root of `m` in the function field of the fibre
  have hroot : ((m.map (algebraMap U.functionField N)).map (lam N π)).IsRoot (φc a) := by
    have h0 : Polynomial.aeval a m = 0 := minpoly.aeval _ _
    have h1 := congrArg φc h0
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have hcomp : (lam N π).comp (algebraMap U.functionField N) =
        φc.comp (dominantFunctionFieldMap π) := by
      ext f
      exact (comp_compat N π f).symm
    rw [hcomp]
    exact h1
  have hm0 : m.map (algebraMap U.functionField N) ≠ 0 :=
    Polynomial.map_ne_zero hirr.ne_zero
  obtain ⟨r, hr⟩ := (Polynomial.SplittingField.splits m).mem_range_of_isRoot hm0 hroot
  have hfix : ∀ σ : N ≃ₐ[U.functionField] N, σ r = r := by
    intro σ
    apply (lam N π).injective
    calc lam N π (σ r) = gam N π σ (lam N π r) := (gam_lam N π σ r).symm
      _ = gam N π σ (φc a) := by rw [hr]
      _ = φc a := gam_cN N π σ a
      _ = lam N π r := hr.symm
  have hmem : r ∈ (⊥ : IntermediateField U.functionField N) :=
    (IsGalois.mem_bot_iff_fixed r).mpr hfix
  obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨f, hφc ?_⟩
  calc φc (algebraMap U.functionField T.functionField f)
      = lam N π (algebraMap U.functionField N f) := comp_compat N π f
    _ = lam N π r := by rw [hf]
    _ = φc a := hr

end Main

end KLOS.Descent.Lnt

end
