module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SumHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KillSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2Support
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product

set_option maxSynthPendingDepth 3

/-!
# C1, step 4: a maximal irreducible `C ⊆ T` through `0` with `B + C = A`

`Cov i Y` : every rational point of `A` is `b + y` with `b ∈ B(L)` and `y` a rational point of `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Complement

open CartesianMonoidalCategory

variable {L : Type u} [Field L] [IsAlgClosed L] {A B : Ob L} [GrpObj A] [IsCommMonObj A]
  [IsAbelianVariety L A] [GrpObj B] [IsAbelianVariety L B]

/-- `A(L) = B(L) + Y(L)`. -/
def Cov (i : B ⟶ A) (Y : Set A.left) : Prop :=
  ∀ x : 𝟙_ (Ob L) ⟶ A, ∃ (b : 𝟙_ (Ob L) ⟶ B) (y : 𝟙_ (Ob L) ⟶ A),
    Set.range y.left ⊆ Y ∧ x = b ≫ i * y

theorem Cov.mono {i : B ⟶ A} {Y Y' : Set A.left} (h : Cov i Y) (hs : Y ⊆ Y') : Cov i Y' :=
  fun x => by
    obtain ⟨b, y, hy, hx⟩ := h x
    exact ⟨b, y, hy.trans hs, hx⟩

/-- A rational point of `A` inside the image of a closed immersion lifts. -/
theorem exists_lift_of_range {B' : Ob L} (j : B' ⟶ A) [IsClosedImmersion j.left]
    (y : 𝟙_ (Ob L) ⟶ A) (hy : Set.range y.left ⊆ Set.range j.left) :
    ∃ y' : 𝟙_ (Ob L) ⟶ B', y' ≫ j = y := by
  haveI : IsReduced (𝟙_ (Ob L)).left := inferInstanceAs (IsReduced (Spec (.of L)))
  obtain ⟨g, hg⟩ := exists_lift_of_isClosedImmersion j.left y.left hy
  refine ⟨Over.homMk g ?_, Over.OverMorphism.ext hg⟩
  have h1 := Over.w j
  have h2 := Poincare.rat_left_comp_hom A y
  rw [← hg, Category.assoc] at h2
  simpa using h2

/-- A rational point of `A` inside a closed `Y` lifts to the reduced subscheme `Y`. -/
theorem exists_lift_redSub (Y : Set A.left) (hY : IsClosed Y) (y : 𝟙_ (Ob L) ⟶ A)
    (hy : Set.range y.left ⊆ Y) :
    ∃ y' : 𝟙_ (Ob L) ⟶ Poincare.redSub Y hY, y' ≫ Poincare.redSubι Y hY = y :=
  exists_lift_of_range (Poincare.redSubι Y hY) y (by rw [Poincare.range_redSubι]; exact hy)

/-- `B + Y` is closed, with the expected rational points. -/
theorem exists_isClosed_sum (i : B ⟶ A) [IsMonHom i] (Y : Set A.left) (hY : IsClosed Y) :
    ∃ W : Set A.left, IsClosed W ∧ ∀ x : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ W ↔
      ∃ (b : 𝟙_ (Ob L) ⟶ B) (y : 𝟙_ (Ob L) ⟶ A), Set.range y.left ⊆ Y ∧ x = b ≫ i * y := by
  set Yo := Poincare.redSub Y hY with hYo
  set ιY := Poincare.redSubι Y hY with hι
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : IsProper A.hom := (inferInstance : IsAbelianVariety L A).toIsProperVariety.toIsProper
  haveI : IsProper Yo.hom := by
    show IsProper ((Poincare.redIdeal A Y hY).subschemeι ≫ A.hom); infer_instance
  haveI : LocallyOfFiniteType Yo.hom := by
    show LocallyOfFiniteType ((Poincare.redIdeal A Y hY).subschemeι ≫ A.hom); infer_instance
  haveI : IsProper (B ⊗ Yo).hom := inferInstance
  haveI : LocallyOfFiniteType (B ⊗ Yo).hom := inferInstance
  let σ : B ⊗ Yo ⟶ A := (fst B Yo ≫ i) * (snd B Yo ≫ ιY)
  haveI : IsProper (σ.left ≫ A.hom) := by rw [Over.w σ]; infer_instance
  haveI : IsProper σ.left := IsProper.of_comp σ.left A.hom
  refine ⟨Set.range σ.left, σ.left.isClosedMap.isClosed_range, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨p₀⟩ : Nonempty (Spec (.of L)) := inferInstance
    obtain ⟨q, hq⟩ := hx ⟨p₀, rfl⟩
    haveI : JacobsonSpace (B ⊗ Yo).left := LocallyOfFiniteType.jacobsonSpace (B ⊗ Yo).hom
    have hcl : IsClosed (σ.left ⁻¹' Set.range x.left) :=
      (isClosed_range_rationalPoint x).preimage σ.left.continuous
    obtain ⟨q', hq'F, hq'⟩ := nonempty_inter_closedPoints (X := (B ⊗ Yo).left)
      (Z := σ.left ⁻¹' Set.range x.left) ⟨q, ⟨p₀, hq.symm⟩⟩ hcl.isLocallyClosed
    let t := pointOfClosedPoint (B ⊗ Yo).hom q' hq'
    have ht : t ≫ (B ⊗ Yo).hom = 𝟙 _ := pointOfClosedPoint_comp (B ⊗ Yo).hom q' hq'
    let p : 𝟙_ (Ob L) ⟶ B ⊗ Yo := Poincare.ofSection (B ⊗ Yo) t ht
    have hpx : p ≫ σ = x := by
      apply Poincare.ratPt_injective A
      obtain ⟨s, hs⟩ := hq'F
      have h1 : Poincare.ratPt A (p ≫ σ) = σ.left q' := by
        show (t ≫ σ.left) (IsLocalRing.closedPoint L) = _
        exact congrArg σ.left (pointOfClosedPoint_apply (B ⊗ Yo).hom q' hq' _)
      rw [h1, ← hs]
      show _ = Poincare.ratPt A x
      rw [Poincare.ratPt]
      congr 1
      exact (@Subsingleton.elim (Spec (.of L)) inferInstance _ _)
    refine ⟨p ≫ fst B Yo, p ≫ snd B Yo ≫ ιY, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rw [← Poincare.range_redSubι Y hY]
      exact ⟨(p ≫ snd B Yo).left a, rfl⟩
    · rw [← hpx]
      simp only [σ, MonObj.comp_mul, Category.assoc]
  · rintro ⟨b, y, hy, rfl⟩
    obtain ⟨y', rfl⟩ := exists_lift_redSub Y hY y hy
    rintro _ ⟨a, rfl⟩
    refine ⟨(lift b y').left a, ?_⟩
    have : lift b y' ≫ σ = b ≫ i * y' ≫ ιY := by
      simp only [σ, MonObj.comp_mul, ← Category.assoc, lift_snd]
      rw [show lift b y' ≫ fst B Yo = b from lift_fst b y']
    exact congrArg (fun m : 𝟙_ (Ob L) ⟶ A => m.left a) this

/-- Translation by `z` is a bijection of `A.left` with inverse translation by `z⁻¹`. -/
theorem translation_left_leftInverse (z : 𝟙_ (Ob L) ⟶ A) :
    Function.LeftInverse (translation A z⁻¹).left (translation A z).left := fun a => by
  have h := Poincare.translation_comp_translation A z z⁻¹
  rw [mul_inv_cancel, translation_one] at h
  exact congrArg (fun f : A ⟶ A => f.left a) h

/-- A minimal closed `Y ⊆ T` with `Cov` is irreducible, and translating, we get a maximal
irreducible subset through `0`. -/
theorem exists_maxIrr_cov (i : B ⟶ A) [IsMonHom i] {T : Set A.left}
    (hT : Poincare.IsRatSubgroup A T) (hcov : Cov i T) :
    ∃ C : Set A.left, Poincare.MaxIrr A T C ∧ Cov i C := by
  haveI : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  haveI : LocallyOfFiniteType A.hom := inferInstance
  -- a minimal closed subset with `Cov`
  let F : Set (TopologicalSpace.Closeds A.left) :=
    {Y | (Y : Set A.left) ⊆ T ∧ Cov i (Y : Set A.left)}
  have hFne : F.Nonempty := ⟨⟨T, hT.isClosed⟩, subset_rfl, hcov⟩
  obtain ⟨Y, hYF, hYmin⟩ := wellFounded_lt.has_min F hFne
  have hYT := hYF.1
  have hYcov := hYF.2
  have hYcl : IsClosed (Y : Set A.left) := Y.isClosed
  have hmin : ∀ Y' : Set A.left, IsClosed Y' → Y' ⊆ (Y : Set A.left) → Cov i Y' →
      (Y : Set A.left) ⊆ Y' := by
    intro Y' hY' hs hc
    by_contra hn
    exact hYmin ⟨Y', hY'⟩ ⟨hs.trans hYT, hc⟩ (lt_of_le_of_ne hs (fun h => hn (h ▸ subset_rfl)))
  -- nonempty
  have hYne : (Y : Set A.left).Nonempty := by
    obtain ⟨b, y, hy, -⟩ := hYcov 1
    obtain ⟨p₀⟩ : Nonempty (Spec (.of L)) := inferInstance
    exact ⟨_, hy ⟨p₀, rfl⟩⟩
  -- irreducible
  have hYirr : IsIrreducible (Y : Set A.left) := by
    refine ⟨hYne, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro z₁ z₂ hz₁ hz₂ hsub
    by_contra hcon
    push Not at hcon
    obtain ⟨hn1, hn2⟩ := hcon
    obtain ⟨W₁, hW₁, hW₁x⟩ := exists_isClosed_sum i ((Y : Set A.left) ∩ z₁) (hYcl.inter hz₁)
    obtain ⟨W₂, hW₂, hW₂x⟩ := exists_isClosed_sum i ((Y : Set A.left) ∩ z₂) (hYcl.inter hz₂)
    have hU : W₁ ∪ W₂ = Set.univ := by
      refine Poincare.eq_univ_of_forall_rationalPoint A.hom (W₁ ∪ W₂) (hW₁.union hW₂) ?_
      intro t ht
      obtain ⟨b, y, hy, hx⟩ := hYcov (Poincare.ofSection A t ht)
      obtain ⟨p₀⟩ : Nonempty (Spec (.of L)) := inferInstance
      have hyY : y.left p₀ ∈ (Y : Set A.left) := hy ⟨p₀, rfl⟩
      have hr : Set.range y.left = {y.left p₀} := by
        ext a; constructor
        · rintro ⟨c, rfl⟩; exact congrArg y.left (Subsingleton.elim _ _)
        · rintro rfl; exact ⟨p₀, rfl⟩
      rcases hsub hyY with h1 | h2
      · have : Set.range (Poincare.ofSection A t ht).left ⊆ W₁ := (hW₁x _).2 ⟨b, y, by
          rw [hr]; exact Set.singleton_subset_iff.2 ⟨hyY, h1⟩, hx⟩
        exact this.trans Set.subset_union_left
      · have : Set.range (Poincare.ofSection A t ht).left ⊆ W₂ := (hW₂x _).2 ⟨b, y, by
          rw [hr]; exact Set.singleton_subset_iff.2 ⟨hyY, h2⟩, hx⟩
        exact this.trans Set.subset_union_right
    have hirr : IsPreirreducible (Set.univ : Set A.left) := PreirreducibleSpace.isPreirreducible_univ
    rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
    rcases hirr W₁ W₂ hW₁ hW₂ hU.ge with h | h
    · refine hn1 ?_
      have := hmin _ (hYcl.inter hz₁) Set.inter_subset_left (by
        intro x
        exact (by
          obtain ⟨b, y, hy, hx⟩ := (hW₁x x).1 (by rw [Set.eq_univ_of_univ_subset h]; exact Set.subset_univ _)
          exact ⟨b, y, hy, hx⟩))
      exact fun a ha => (this ha).2
    · refine hn2 ?_
      have := hmin _ (hYcl.inter hz₂) Set.inter_subset_left (by
        intro x
        exact (by
          obtain ⟨b, y, hy, hx⟩ := (hW₂x x).1 (by rw [Set.eq_univ_of_univ_subset h]; exact Set.subset_univ _)
          exact ⟨b, y, hy, hx⟩))
      exact fun a ha => (this ha).2
  -- a rational point of `Y`
  obtain ⟨q, hqY, hq⟩ := Poincare.exists_closedPoint_mem A hYcl hYne
  obtain ⟨z, hz⟩ := Poincare.exists_rat_of_closedPoint A q hq
  have hzY : Set.range z.left ⊆ (Y : Set A.left) := by
    rw [Poincare.range_rat_left, hz]; simpa using hqY
  have hzT : Set.range z.left ⊆ T := hzY.trans hYT
  have hzinv := hT.inv z hzT
  have hLI := translation_left_leftInverse (A := A) z
  have hLI' : Function.LeftInverse (translation A z).left (translation A z⁻¹).left := by
    simpa only [inv_inv] using translation_left_leftInverse (A := A) z⁻¹
  set Y' : Set A.left := (translation A z).left ⁻¹' (Y : Set A.left) with hY'
  have hY'img : Y' = (translation A z⁻¹).left '' (Y : Set A.left) := by
    ext a; constructor
    · intro ha; exact ⟨_, ha, hLI a⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hY', Set.mem_preimage, hLI' y]; exact hy
  have hY'cl : IsClosed Y' := hYcl.preimage (translation A z).left.continuous
  have hY'irr : IsIrreducible Y' := by
    rw [hY'img]
    exact hYirr.image _ (translation A z⁻¹).left.continuous.continuousOn
  have hY'T : Y' ⊆ T := by
    intro a ha
    have := Poincare.translation_mapsTo A T hT.isClosed hT.mul z⁻¹ hzinv _ (hYT ha)
    rwa [hLI a] at this
  have hY'0 : Poincare.ratPt A 1 ∈ Y' := by
    rw [hY', Set.mem_preimage, Poincare.translation_left_ratPt, one_mul, hz]
    exact hqY
  have hY'cov : Cov i Y' := by
    intro x
    obtain ⟨b, y, hy, hx⟩ := hYcov (x * z)
    refine ⟨b, y * z⁻¹, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rw [hY', Set.mem_preimage]
      have : (y * z⁻¹) ≫ translation A z = y := by
        rw [Poincare.comp_translation]; simp
      have h3 : (translation A z).left ((y * z⁻¹).left a) = y.left a := by
        have h2 : ((y * z⁻¹) ≫ translation A z).left a = y.left a := by rw [this]
        exact h2
      rw [h3]
      exact hy ⟨a, rfl⟩
    · rw [← mul_assoc, ← hx]; simp
  obtain ⟨C, hCcl, hCirr, hY'C, hCT, hCmax⟩ :=
    hT.exists_maximal_irreducible hY'irr hY'T
  exact ⟨C, ⟨hCcl, hCirr, hY'C hY'0, hCT, hCmax⟩, hY'cov.mono hY'C⟩

end KLOS.AV.Complement

end
