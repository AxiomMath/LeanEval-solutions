module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KillSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# Finiteness of a kernel and finiteness of its rational points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L] [IsAlgClosed L] {A J : Ob L} [GrpObj A] [GrpObj J]

theorem finite_preimage_of_isFinite {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g] (y : Y) :
    (g ⁻¹' {y}).Finite :=
  g.finite_preimage_singleton y

/-- If `ker τ` is finite, there are finitely many rational points `x` with `x ≫ τ = 1`. -/
theorem finite_points_of_isFinite_kerHom (τ : A ⟶ J)
    (h : IsFinite (KLOS.Descent.kerHom τ)) : {x : 𝟙_ (Ob L) ⟶ A | x ≫ τ = 1}.Finite := by
  have h' : IsFinite (pullback.snd τ.left η[J].left) := by
    rw [← kerHom_eq_snd]; exact h
  have hfin : (Set.univ : Set (KLOS.Descent.kerScheme τ)).Finite := by
    have := finite_preimage_of_isFinite (pullback.snd τ.left η[J].left) (IsLocalRing.closedPoint L)
    have e : (pullback.snd τ.left η[J].left) ⁻¹' {IsLocalRing.closedPoint L} = Set.univ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact @Subsingleton.elim (Spec (.of L)) inferInstance _ _
    rw [← e]
    exact this
  let Φ : {x : 𝟙_ (Ob L) ⟶ A // x ≫ τ = 1} → KLOS.Descent.kerScheme τ := fun x =>
    (pullback.lift x.1.left (𝟙 _) (by
      have := congrArg Over.Hom.left x.2
      rw [Over.comp_left] at this
      refine this.trans ?_
      rw [CategoryTheory.Hom.one_def, Over.comp_left,
        show toUnit (𝟙_ (Ob L)) = 𝟙 _ from toUnit_unique _ _]
      simp)) (IsLocalRing.closedPoint L)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    apply Subtype.ext
    apply ratPt_injective A
    have h1 : ∀ z : {x : 𝟙_ (Ob L) ⟶ A // x ≫ τ = 1},
        pullback.fst τ.left η[J].left (Φ z) = ratPt A z.1 := fun z => by
      simp only [Φ, ratPt]
      exact congrArg (fun m : (𝟙_ (Ob L)).left ⟶ A.left => m (IsLocalRing.closedPoint L))
        (pullback.lift_fst _ _ _)
    rw [← h1 x, ← h1 y, hxy]
  have hU : Finite (Set.univ : Set (KLOS.Descent.kerScheme τ)) := hfin.to_subtype
  have hK : Finite (KLOS.Descent.kerScheme τ) := Finite.of_equiv _ (Equiv.Set.univ _)
  have hS : Finite {x : 𝟙_ (Ob L) ⟶ A // x ≫ τ = 1} := Finite.of_injective Φ hinj
  exact Set.finite_coe_iff.1 hS

/-- Conversely, if the kernel of `τ : C ⟶ J` has only finitely many rational points, with `C`
proper and `J` separated, then `ker τ` is finite over `L`. -/
theorem isFinite_kerHom_of_finite_points {C : Ob L} [GrpObj C] [IsProper C.hom]
    [LocallyOfFiniteType C.hom] [IsSeparated J.hom] (τ : C ⟶ J)
    (h : {x : 𝟙_ (Ob L) ⟶ C | x ≫ τ = 1}.Finite) : IsFinite (KLOS.Descent.kerHom τ) := by
  haveI : IsClosedImmersion η[J].left := inferInstance
  haveI : IsClosedImmersion (pullback.fst τ.left η[J].left) := inferInstance
  haveI : IsProper (KLOS.Descent.kerHom τ) := by
    unfold KLOS.Descent.kerHom; infer_instance
  haveI : LocallyOfFiniteType (KLOS.Descent.kerHom τ) := by
    unfold KLOS.Descent.kerHom; infer_instance
  have hS : {y : KLOS.Descent.kerScheme τ | IsClosed ({y} : Set _)}.Finite := by
    let t : ∀ y : {y : KLOS.Descent.kerScheme τ // IsClosed ({y} : Set _)},
        Spec (.of L) ⟶ KLOS.Descent.kerScheme τ := fun y =>
      pointOfClosedPoint (KLOS.Descent.kerHom τ) y.1 y.2
    have ht1 : ∀ y, t y ≫ KLOS.Descent.kerHom τ = 𝟙 _ := fun y =>
      pointOfClosedPoint_comp (KLOS.Descent.kerHom τ) y.1 y.2
    have ht2 : ∀ y, t y (IsLocalRing.closedPoint L) = y.1 := fun y =>
      pointOfClosedPoint_apply (KLOS.Descent.kerHom τ) y.1 y.2 _
    let x : ∀ y : {y : KLOS.Descent.kerScheme τ // IsClosed ({y} : Set _)}, 𝟙_ (Ob L) ⟶ C :=
      fun y => ofSection C (t y ≫ pullback.fst τ.left η[J].left) (by
        have := ht1 y
        simpa [KLOS.Descent.kerHom, Category.assoc] using this)
    have hx : ∀ y, x y ≫ τ = 1 := fun y => by
      refine comp_eq_one_of_range_subset (x y) ?_
      rintro _ ⟨a, rfl⟩
      refine ⟨(t y ≫ pullback.snd τ.left η[J].left) a, ?_⟩
      have := congrArg (fun m : _ ⟶ J.left => m ((t y) a)) (pullback.condition (f := τ.left)
        (g := η[J].left))
      exact this.symm
    have hinj : Function.Injective (fun y => (⟨x y, hx y⟩ :
        {x : 𝟙_ (Ob L) ⟶ C // x ≫ τ = 1})) := by
      intro y y' hyy
      apply Subtype.ext
      have h1 : x y = x y' := congrArg Subtype.val hyy
      have h2 : ratPt C (x y) = ratPt C (x y') := by rw [h1]
      have h3 : ∀ z, ratPt C (x z) = pullback.fst τ.left η[J].left z.1 := fun z => by
        exact congrArg (pullback.fst τ.left η[J].left) (ht2 z)
      rw [h3, h3] at h2
      exact (pullback.fst τ.left η[J].left).isClosedEmbedding.injective h2
    haveI : Finite {x : 𝟙_ (Ob L) ⟶ C // x ≫ τ = 1} := h.to_subtype
    haveI : Finite {y : KLOS.Descent.kerScheme τ // IsClosed ({y} : Set _)} :=
      Finite.of_injective _ hinj
    exact Set.finite_coe_iff.1 this
  have hJ : JacobsonSpace (KLOS.Descent.kerScheme τ) :=
    LocallyOfFiniteType.jacobsonSpace (KLOS.Descent.kerHom τ)
  have hall : (Set.univ : Set (KLOS.Descent.kerScheme τ)).Finite := by
    have hcl : IsClosed {y : KLOS.Descent.kerScheme τ | IsClosed ({y} : Set _)} := by
      have := hS.isClosed_biUnion (fun y (hy : y ∈ {y : KLOS.Descent.kerScheme τ |
        IsClosed ({y} : Set _)}) => hy)
      rwa [Set.biUnion_of_singleton] at this
    have huniv : {y : KLOS.Descent.kerScheme τ | IsClosed ({y} : Set _)} = Set.univ := by
      by_contra hne
      obtain ⟨y, hy⟩ : ∃ y, y ∉ {y : KLOS.Descent.kerScheme τ | IsClosed ({y} : Set _)} := by
        by_contra hc
        exact hne (Set.eq_univ_of_forall fun y => by_contra fun hy => hc ⟨y, hy⟩)
      obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (X := KLOS.Descent.kerScheme τ)
        (Z := {y : KLOS.Descent.kerScheme τ | IsClosed ({y} : Set _)}ᶜ) ⟨y, hy⟩
        hcl.isOpen_compl.isLocallyClosed
      exact hz hzc
    rw [← huniv]
    exact hS
  haveI : LocallyQuasiFinite (KLOS.Descent.kerHom τ) :=
    LocallyQuasiFinite.of_finite_preimage_singleton _ fun b => hall.subset (Set.subset_univ _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

/-- A nontrivial abelian variety over an algebraically closed field has infinitely many
rational points. -/
theorem infinite_ratPts_of_nontrivial (Y : Ob L) [GrpObj Y] [IsAbelianVariety L Y]
    (hY : Nontrivial Y.left) : (Set.univ : Set (𝟙_ (Ob L) ⟶ Y)).Infinite := by
  intro hfin
  haveI : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  have hJ : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  have hS : {y : Y.left | IsClosed ({y} : Set _)}.Finite := by
    refine (hfin.image (ratPt Y)).subset fun y hy => ?_
    obtain ⟨g, hg⟩ := exists_rat_of_closedPoint Y y hy
    exact ⟨g, trivial, hg⟩
  have hcl : IsClosed {y : Y.left | IsClosed ({y} : Set _)} := by
    have := hS.isClosed_biUnion (fun y (hy : y ∈ {y : Y.left | IsClosed ({y} : Set _)}) => hy)
    rwa [Set.biUnion_of_singleton] at this
  have huniv : {y : Y.left | IsClosed ({y} : Set _)} = Set.univ := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ {y : Y.left | IsClosed ({y} : Set _)} := by
      by_contra hc
      exact hne (Set.eq_univ_of_forall fun y => by_contra fun hy => hc ⟨y, hy⟩)
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (X := Y.left)
      (Z := {y : Y.left | IsClosed ({y} : Set _)}ᶜ) ⟨y, hy⟩ hcl.isOpen_compl.isLocallyClosed
    exact hz hzc
  have hall : ∀ y : Y.left, IsClosed ({y} : Set Y.left) := fun y => by
    have : y ∈ {y : Y.left | IsClosed ({y} : Set _)} := by rw [huniv]; trivial
    exact this
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y.left
  have hgen : closure ({genericPoint Y.left} : Set Y.left) = Set.univ := by
    exact genericPoint_spec Y.left
  rw [(hall _).closure_eq] at hgen
  exact hab (by
    have ha : a ∈ ({genericPoint Y.left} : Set Y.left) := by rw [hgen]; trivial
    have hb : b ∈ ({genericPoint Y.left} : Set Y.left) := by rw [hgen]; trivial
    exact (ha.trans hb.symm))

end KLOS.AV.Poincare

end
