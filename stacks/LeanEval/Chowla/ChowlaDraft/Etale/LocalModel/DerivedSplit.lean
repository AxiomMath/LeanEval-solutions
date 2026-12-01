module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.DerivedPlusAdjunctionEquivalence

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Transporting a splitting `K ≅ N[-1] ⊕ N[-2]` along an equivalence of abelian categories

An equivalence `G : A ⥤ B` of abelian categories induces a fully faithful, additive, shift-commuting
functor `D⁺(A) ⥤ D⁺(B)` carrying `N[0]` to `(G N)[0]`; hence `K ≅ N[-1] ⊞ N[-2]` as soon as
`G K ≅ (G N)[-1] ⊞ (G N)[-2]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace ChowlaDraft

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- An exact functor carries an object placed in degree zero of `D⁺` to its image placed in
degree zero. -/
noncomputable def mapDerivedCategoryPlusSingleObjIso (L : A ⥤ B)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (N : A) :
    L.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj N) ≅
      (DerivedCategory.Plus.singleFunctor B 0).obj (L.obj N) :=
  DerivedCategory.Plus.ι.preimageIso ((L.mapDerivedCategorySingleFunctor 0).app N)

/-- **Transport of a splitting along an equivalence of abelian categories.** -/
theorem nonempty_iso_biprod_shift_of_equivalence (G : A ⥤ B) [G.IsEquivalence] [G.Additive]
    (N : A) (P : B) (eP : G.obj N ≅ P) (K : DerivedCategory.Plus A)
    (h : Nonempty (G.mapDerivedCategoryPlus.obj K ≅
      ((DerivedCategory.Plus.singleFunctor B 0).obj P)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor B 0).obj P)⟦(-2 : ℤ)⟧)) :
    Nonempty (K ≅ ((DerivedCategory.Plus.singleFunctor A 0).obj N)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor A 0).obj N)⟦(-2 : ℤ)⟧) := by
  obtain ⟨e⟩ := h
  haveI : G.asEquivalence.functor.Additive := ‹G.Additive›
  haveI : G.asEquivalence.inverse.Additive := Equivalence.inverse_additive G.asEquivalence
  let Φ := G.mapDerivedCategoryPlus
  have hΦ : Φ.FullyFaithful :=
    (Stacks.CategoryHomology.mapDerivedCategoryPlusEquivalence G.asEquivalence).fullyFaithfulFunctor
  haveI : Φ.Additive := inferInstance
  haveI : Φ.Full := hΦ.full
  haveI : Φ.Faithful := hΦ.faithful
  haveI : PreservesFiniteBiproducts Φ := Functor.preservesFiniteBiproductsOfAdditive Φ
  haveI : PreservesBinaryBiproducts Φ := preservesBinaryBiproducts_of_preservesBiproducts Φ
  have s0 : Φ.obj ((DerivedCategory.Plus.singleFunctor A 0).obj N) ≅
      (DerivedCategory.Plus.singleFunctor B 0).obj P :=
    mapDerivedCategoryPlusSingleObjIso G N ≪≫
      (DerivedCategory.Plus.singleFunctor B 0).mapIso eP
  have sh : ∀ n : ℤ, Φ.obj (((DerivedCategory.Plus.singleFunctor A 0).obj N)⟦n⟧) ≅
      ((DerivedCategory.Plus.singleFunctor B 0).obj P)⟦n⟧ := fun n =>
    (Φ.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso s0
  have e2 : Φ.obj (((DerivedCategory.Plus.singleFunctor A 0).obj N)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor A 0).obj N)⟦(-2 : ℤ)⟧) ≅
      ((DerivedCategory.Plus.singleFunctor B 0).obj P)⟦(-1 : ℤ)⟧ ⊞
        ((DerivedCategory.Plus.singleFunctor B 0).obj P)⟦(-2 : ℤ)⟧ :=
    Φ.mapBiprod _ _ ≪≫ biprod.mapIso (sh _) (sh _)
  exact ⟨hΦ.preimageIso (e ≪≫ e2.symm)⟩

section FieldSplit

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞]

/-- A projective object `V` with an iso `V ≅ Hⁿ(C)` is the homology of a map from `V[-n]`
inducing an isomorphism on `Hⁿ`. -/
lemma exists_hom_single_isIso_homologyMap (C : CochainComplex 𝒞 ℤ) (V : 𝒞) [Projective V]
    (n : ℤ) (g : V ⟶ C.homology n) [IsIso g] :
    ∃ φ : (CochainComplex.singleFunctor 𝒞 n).obj V ⟶ C, IsIso (HomologicalComplex.homologyMap φ n) := by
  let g' : V ⟶ C.cycles n := Projective.factorThru g (C.homologyπ n)
  have hg' : g' ≫ C.homologyπ n = g := Projective.factorThru_comp g (C.homologyπ n)
  refine ⟨HomologicalComplex.mkHomFromSingle (g' ≫ C.iCycles n) (fun i _ => by simp), ?_⟩
  set φ := HomologicalComplex.mkHomFromSingle (c := ComplexShape.up ℤ) (K := C) (g' ≫ C.iCycles n)
    (fun i _ => by simp)
  have key : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n V).inv ≫
      HomologicalComplex.homologyMap φ n = g := by
    have hc : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n V).inv ≫
        HomologicalComplex.cyclesMap φ n = g' := by
      rw [← cancel_mono (C.iCycles n)]
      simp [φ, HomologicalComplex.mkHomFromSingle_f]
    rw [← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
      HomologicalComplex.homologyπ_naturality, ← Category.assoc, hc, hg']
  have : IsIso ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n V).inv ≫
      HomologicalComplex.homologyMap φ n) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (HomologicalComplex.singleObjHomologySelfIso
    (ComplexShape.up ℤ) n V).inv _

variable [HasDerivedCategory 𝒞]

/-- In `D⁺`, an iso `V ≅ Hⁿ(M)` from a projective `V` is realised by a map `V[0][-n] ⟶ M`
inducing an isomorphism on `Hⁿ`. -/
lemma exists_hom_shift_single_isIso (M : DerivedCategory.Plus 𝒞) (V : 𝒞) [Projective V] (n : ℤ)
    (e : V ≅ (DerivedCategory.Plus.homologyFunctor 𝒞 n).obj M) :
    ∃ f : ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-n⟧ ⟶ M,
      IsIso ((DerivedCategory.Plus.homologyFunctor 𝒞 n).map f) := by
  let C := DerivedCategory.Q.objPreimage (DerivedCategory.Plus.ι.obj M)
  let eQ : DerivedCategory.Q.obj C ≅ DerivedCategory.Plus.ι.obj M :=
    DerivedCategory.Q.objObjPreimageIso _
  let gI : V ≅ C.homology n :=
    e ≪≫ (DerivedCategory.homologyFunctor 𝒞 n).mapIso eQ.symm ≪≫
      (DerivedCategory.homologyFunctorFactors 𝒞 n).app C
  let g : V ⟶ C.homology n := gI.hom
  haveI : IsIso g := inferInstanceAs (IsIso gI.hom)
  obtain ⟨φ, hφ⟩ := exists_hom_single_isIso_homologyMap C V n g
  let iso1 : DerivedCategory.Plus.ι.obj (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-n⟧) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor 𝒞 n).obj V) :=
    (DerivedCategory.Plus.ι.commShiftIso (-n)).app _ ≪≫
      (shiftFunctor _ (-n)).mapIso
        ((DerivedCategory.Plus.singleFunctorιIso 𝒞 0).app V) ≪≫
      ((DerivedCategory.singleFunctors 𝒞).shiftIso (-n) n 0 (by omega)).app V ≪≫
      ((SingleFunctors.evaluation _ _ n).mapIso (DerivedCategory.singleFunctorsPostcompQIso 𝒞)).app V
  let f : ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-n⟧ ⟶ M :=
    DerivedCategory.Plus.ι.preimage (iso1.hom ≫ DerivedCategory.Q.map φ ≫ eQ.hom)
  refine ⟨f, ?_⟩
  have h1 : IsIso ((DerivedCategory.homologyFunctor 𝒞 n).map (DerivedCategory.Q.map φ)) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors 𝒞 n) φ).2 hφ
  change IsIso ((DerivedCategory.homologyFunctor 𝒞 n).map (DerivedCategory.Plus.ι.map f))
  rw [Functor.map_preimage]
  simp only [Functor.map_comp]
  infer_instance

/-- If `a : X ⟶ W` is an isomorphism and `Y` is a zero object, then `biprod.desc a b : X ⊞ Y ⟶ W` is an isomorphism. -/
lemma isIso_biprod_desc_of_isIso_left {X Y W : 𝒞} (a : X ⟶ W) (b : Y ⟶ W) [IsIso a]
    (hY : IsZero Y) : IsIso (biprod.desc a b) := by
  haveI : IsIso (biprod.inl : X ⟶ X ⊞ Y) := (Biprod.isIso_inl_iff_isZero X Y).2 hY
  have h : (biprod.inl : X ⟶ X ⊞ Y) ≫ biprod.desc a b = a := biprod.inl_desc a b
  have h' : biprod.desc a b = inv (biprod.inl : X ⟶ X ⊞ Y) ≫ a := by
    rw [IsIso.eq_inv_comp]; exact h
  rw [h']
  infer_instance

/-- A single object shifted to degree `m` has zero homology away from `m`. -/
lemma isZero_homology_shift_single (V : 𝒞) (m n : ℤ) (hn : n ≠ m) :
    IsZero ((DerivedCategory.Plus.homologyFunctor 𝒞 n).obj
      (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-m⟧)) := by
  haveI : (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-m⟧).IsGE m := by
    rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
    haveI : ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V).IsGE 0 := inferInstance
    haveI : (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)).IsGE 0 :=
      inferInstance
    haveI : ((DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V))⟦-m⟧).IsGE m :=
      DerivedCategory.TStructure.t.isGE_shift _ 0 (-m) m (by omega)
    haveI : DerivedCategory.TStructure.t.IsGE
        ((DerivedCategory.Plus.ι ⋙ shiftFunctor (DerivedCategory 𝒞) (-m)).obj
          ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)) m := by assumption
    exact DerivedCategory.TStructure.t.isGE_of_iso
      ((DerivedCategory.Plus.ι.commShiftIso (-m)).app _).symm m
  haveI : (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦-m⟧).IsLE m := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
    haveI : (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)).IsLE 0 :=
      inferInstance
    haveI : ((DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V))⟦-m⟧).IsLE m :=
      DerivedCategory.TStructure.t.isLE_shift _ 0 (-m) m (by omega)
    haveI : DerivedCategory.TStructure.t.IsLE
        ((DerivedCategory.Plus.ι ⋙ shiftFunctor (DerivedCategory 𝒞) (-m)).obj
          ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)) m := by assumption
    exact DerivedCategory.TStructure.t.isLE_of_iso
      ((DerivedCategory.Plus.ι.commShiftIso (-m)).app _).symm m
  rcases lt_or_gt_of_ne hn with h | h
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ m n h
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ m n h

/-- **Splitting in `D⁺` with a projective generator**: if `V` is projective and `M ∈ D⁺(𝒞)` has
`H¹ ≅ H² ≅ V` and all other cohomology zero, then `M ≅ V[-1] ⊞ V[-2]`. -/
theorem nonempty_iso_biprod_shift_of_homology (V : 𝒞) [Projective V]
    (M : DerivedCategory.Plus 𝒞)
    (h : ∀ i : ℤ, (i = 1 ∨ i = 2 →
      Nonempty ((DerivedCategory.Plus.homologyFunctor 𝒞 i).obj M ≅ V)) ∧
      (i ≠ 1 → i ≠ 2 → IsZero ((DerivedCategory.Plus.homologyFunctor 𝒞 i).obj M))) :
    Nonempty (M ≅ ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦(-1 : ℤ)⟧ ⊞
      ((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦(-2 : ℤ)⟧) := by
  obtain ⟨e1⟩ := (h 1).1 (Or.inl rfl)
  obtain ⟨e2⟩ := (h 2).1 (Or.inr rfl)
  obtain ⟨f1, hf1⟩ := exists_hom_shift_single_isIso M V 1 e1.symm
  obtain ⟨f2, hf2⟩ := exists_hom_shift_single_isIso M V 2 e2.symm
  let F := biprod.desc f1 f2
  haveI : IsIso F := by
    rw [DerivedCategory.Plus.isIso_iff]
    intro n
    let H := DerivedCategory.Plus.homologyFunctor 𝒞 n
    haveI : H.Additive := inferInstance
    haveI : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
    haveI : PreservesBinaryBiproducts H := preservesBinaryBiproducts_of_preservesBiproducts H
    have hF : H.map F = (H.mapBiprod _ _).hom ≫ biprod.desc (H.map f1) (H.map f2) :=
      (biprod.mapBiprod_hom_desc H _ _ f1 f2).symm
    rw [hF]
    by_cases n1 : n = 1
    · subst n1
      haveI : IsIso (H.map f1) := hf1
      haveI := isIso_biprod_desc_of_isIso_left (H.map f1) (H.map f2)
        (isZero_homology_shift_single V 2 1 (by omega))
      infer_instance
    by_cases n2 : n = 2
    · subst n2
      haveI : IsIso (H.map f2) := hf2
      have : IsIso (biprod.desc (H.map f1) (H.map f2)) := by
        have hb : biprod.desc (H.map f1) (H.map f2) =
            (biprod.braiding _ _).hom ≫ biprod.desc (H.map f2) (H.map f1) := by
          ext <;> simp
        rw [hb]
        haveI := isIso_biprod_desc_of_isIso_left (H.map f2) (H.map f1)
          (isZero_homology_shift_single V 1 2 (by omega))
        infer_instance
      infer_instance
    · have z := ((h n).2 n1 n2)
      haveI : IsIso (biprod.desc (H.map f1) (H.map f2)) :=
        IsZero.isIso (by
          have z2 := isZero_homology_shift_single V 2 n n2
          haveI := (Biprod.isIso_inl_iff_isZero (H.obj (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦(-1 : ℤ)⟧))
            (H.obj (((DerivedCategory.Plus.singleFunctor 𝒞 0).obj V)⟦(-2 : ℤ)⟧))).2 z2
          exact IsZero.of_iso (isZero_homology_shift_single V 1 n n1)
            (asIso (biprod.inl : _ ⟶ _ ⊞ _)).symm) z _
      infer_instance
  exact ⟨(asIso F).symm⟩

end FieldSplit

end ChowlaDraft
