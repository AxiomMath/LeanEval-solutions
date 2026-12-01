module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.Countability.FibreIsomorphismClasses
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReductionSubgroupGlue

set_option maxSynthPendingDepth 3

/-!
# Closed subsets of schemes of finite type over an algebraically closed field are detected by
rational points

If `S` is locally of finite type over an algebraically closed field `K`, a closed subset
containing the image of every `K`-point is everything (`S` is Jacobson); consequently a morphism
`f : S ⟶ S'` of such schemes maps a closed `T ⊆ S` into a closed `T' ⊆ S'` as soon as it does so
on `K`-points lying in `T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV.Poincare

theorem residue_hom_ext {K : Type u} [Field K] {X : Scheme.{u}} (q : X ⟶ Spec (.of K)) (p : X)
    (φ φ' : X.residueField p ⟶ .of K)
    (hφ : Spec.map φ ≫ X.fromSpecResidueField p ≫ q = 𝟙 _)
    (hφ' : Spec.map φ' ≫ X.fromSpecResidueField p ≫ q = 𝟙 _) : φ = φ' := by
  set θ := Spec.preimage (X.fromSpecResidueField p ≫ q) with hθ
  have hθ' : Spec.map θ = X.fromSpecResidueField p ≫ q := by simp [hθ]
  have e1 : θ ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hθ']; simpa using hφ
  have e1' : θ ≫ φ' = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hθ']; simpa using hφ'
  have inj' : Function.Injective φ'.hom := (φ'.hom).injective
  ext c
  have a1 : θ.hom (φ'.hom c) = c := by
    apply inj'
    have := congrArg (fun f => f.hom (φ'.hom c)) e1'
    simpa using this
  have := congrArg (fun f => f.hom (φ'.hom c)) e1
  simp at this
  rw [← a1]
  simpa [a1] using this

theorem section_ext {K : Type u} [Field K] {X : Scheme.{u}} (q : X ⟶ Spec (.of K))
    (x y : Spec (.of K) ⟶ X) (hx : x ≫ q = 𝟙 _) (hy : y ≫ q = 𝟙 _)
    (h : x (IsLocalRing.closedPoint K) = y (IsLocalRing.closedPoint K)) : x = y := by
  have key : ∀ z : Spec (.of K) ⟶ X, ∃ (p : X) (φ : X.residueField p ⟶ .of K),
      p = z (IsLocalRing.closedPoint K) ∧ z = Spec.map φ ≫ X.fromSpecResidueField p := by
    intro z
    have h1 := (Scheme.SpecToEquivOfField K X).symm_apply_apply z
    rw [Scheme.SpecToEquivOfField_symm_apply] at h1
    refine ⟨_, _, ?_, h1.symm⟩
    have h2 : z (IsLocalRing.closedPoint K) = (X.fromSpecResidueField
        ((Scheme.SpecToEquivOfField K X) z).fst) ((Spec.map ((Scheme.SpecToEquivOfField K X) z).snd)
          (IsLocalRing.closedPoint K)) := by
      conv_lhs => rw [← h1]
      rfl
    rw [h2]
    exact (Scheme.fromSpecResidueField_apply _ _).symm
  obtain ⟨p, φ, hp, rfl⟩ := key x
  obtain ⟨p', φ', hp', rfl⟩ := key y
  have : p = p' := by rw [hp, hp', h]
  subst this
  rw [residue_hom_ext q p φ φ' (by simpa [Category.assoc] using hx) (by simpa [Category.assoc] using hy)]
variable {K : Type u} [Field K] [IsAlgClosed K]

theorem eq_univ_of_forall_rationalPoint {S : Scheme.{u}} (q : S ⟶ Spec (.of K))
    [LocallyOfFiniteType q] (W : Set S) (hW : IsClosed W)
    (h : ∀ t : Spec (.of K) ⟶ S, t ≫ q = 𝟙 _ → Set.range t ⊆ W) : W = Set.univ := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace q
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra hc
    exact hne (Set.eq_univ_of_forall fun x => by_contra fun hx => hc ⟨x, hx⟩)
  have hne' := nonempty_inter_closedPoints (X := S) (Z := Wᶜ) ⟨x, hx⟩
    hW.isOpen_compl.isLocallyClosed
  obtain ⟨y, hyW, hy⟩ := hne'
  have := h _ (pointOfClosedPoint_comp q y hy)
    ⟨IsLocalRing.closedPoint K, pointOfClosedPoint_apply q y hy _⟩
  exact hyW this

theorem image_subset_of_forall_rationalPoint {S S' : Scheme.{u}} (q : S ⟶ Spec (.of K))
    (q' : S' ⟶ Spec (.of K)) [LocallyOfFiniteType q] (f : S ⟶ S') (hf : f ≫ q' = q)
    (T : Set S) (hT : IsClosed T) (T' : Set S') (hT' : IsClosed T')
    (h : ∀ t : Spec (.of K) ⟶ S, t ≫ q = 𝟙 _ → Set.range t ⊆ T → Set.range (t ≫ f) ⊆ T') :
    ∀ s ∈ T, f s ∈ T' := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨T, hT⟩ : TopologicalSpace.Closeds S)
  have hrange : Set.range I.subschemeι = T := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨T, hT⟩
  have : LocallyOfFiniteType (I.subschemeι ≫ q) := inferInstance
  have hW := eq_univ_of_forall_rationalPoint (I.subschemeι ≫ q)
    ((I.subschemeι ≫ f) ⁻¹' T') (hT'.preimage (I.subschemeι ≫ f).continuous) (by
      intro t ht a ⟨b, hb⟩
      have h1 : (t ≫ I.subschemeι) ≫ q = 𝟙 _ := by rw [Category.assoc]; exact ht
      have h2 : Set.range (t ≫ I.subschemeι) ⊆ T := by
        rw [← hrange]
        rintro _ ⟨c, rfl⟩
        exact ⟨t c, rfl⟩
      have h3 := h _ h1 h2 ⟨b, rfl⟩
      subst hb
      simpa using h3)
  intro s hs
  rw [← hrange] at hs
  obtain ⟨z, rfl⟩ := hs
  have : z ∈ ((I.subschemeι ≫ f) ⁻¹' T') := by rw [hW]; trivial
  simpa using this

end KLOS.AV.Poincare

end
