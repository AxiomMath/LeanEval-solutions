module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ExtensionByZeroEqPushforward

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Geometry for the Künneth step on `V = D(x₁⋯x_n) ⊂ 𝔸^{n+1}`

`α : 𝔸^{n+1} ≅ 𝔸¹ ×_K 𝔸^n` (last coordinate / first `n` coordinates) and
`β : V ≅ (𝔸¹ ×_K 𝔸^n) ×_{𝔸^n} W'` with `W' = {x₁⋯x_n ≠ 0} ⊂ 𝔸^n`, compatible with the
open immersions.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.Purity

namespace ChowlaDraft

section KunnethGeometry

variable (K : Type u) [Field K] (n : ℕ)

/-- `𝔸¹ ×_K 𝔸^n`. -/
noncomputable abbrev kunnethProd : Scheme.{u} :=
  pullback (affineLine K ↘ Spec (.of K)) (𝔸(ULift.{u} (Fin n); Spec (.of K)) ↘ Spec (.of K))

/-- first projection `𝔸¹ ×_K 𝔸^n ⟶ 𝔸¹` -/
noncomputable abbrev kfst : kunnethProd K n ⟶ affineLine K := pullback.fst _ _

/-- second projection `𝔸¹ ×_K 𝔸^n ⟶ 𝔸^n` -/
noncomputable abbrev ksnd : kunnethProd K n ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
  pullback.snd _ _

/-- The first `n` coordinates, `𝔸^{n+1} ⟶ 𝔸^n`. -/
noncomputable def initProj : 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) ⟶
    𝔸(ULift.{u} (Fin n); Spec (.of K)) :=
  AffineSpace.reindex (n := ULift.{u} (Fin (n + 1))) (m := ULift.{u} (Fin n))
    (fun j => ULift.up j.down.castSucc) (Spec (.of K))

/-- `𝔸^{n+1} ⟶ 𝔸¹ ×_K 𝔸^n`. -/
noncomputable def kunnethHom : 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) ⟶ kunnethProd K n :=
  pullback.lift (coordMap K (n + 1) (Fin.last n)) (initProj K n) (by
    rw [initProj, AffineSpace.reindex_over]
    simp [coordMap])

@[reassoc (attr := simp)]
theorem kunnethHom_fst :
    kunnethHom K n ≫ kfst K n = coordMap K (n + 1) (Fin.last n) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem kunnethHom_snd : kunnethHom K n ≫ ksnd K n = initProj K n :=
  pullback.lift_snd _ _ _

/-- The inverse of `kunnethHom`. -/
noncomputable def kunnethInv : kunnethProd K n ⟶ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) :=
  AffineSpace.homOfVector (kfst K n ≫ affineLine K ↘ Spec (.of K))
    (fun i => Fin.lastCases (motive := fun _ => Γ(kunnethProd K n, ⊤))
      ((kfst K n).appTop (coordinate K))
      (fun j => (ksnd K n).appTop
        (AffineSpace.coord (Spec (.of K)) (ULift.up j))) i.down)

theorem kunnethInv_appTop_coord_last :
    (kunnethInv K n).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up (Fin.last n))) =
      (kfst K n).appTop (coordinate K) := by
  simp [kunnethInv]

theorem kunnethInv_appTop_coord_castSucc (j : Fin n) :
    (kunnethInv K n).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up j.castSucc)) =
      (ksnd K n).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up j)) := by
  simp [kunnethInv]

theorem kunnethInv_over : kunnethInv K n ≫ 𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K)) ↘ Spec (.of K) =
    kfst K n ≫ affineLine K ↘ Spec (.of K) := by
  simp [kunnethInv]

theorem coordMap_over' (k : ℕ) (i : Fin k) :
    coordMap K k i ≫ affineLine K ↘ Spec (.of K) = 𝔸(ULift.{u} (Fin k); Spec (.of K)) ↘ Spec (.of K) :=
  AffineSpace.homOfVector_over _ _

theorem coordMap_appTop_coord_zero (k : ℕ) (i : Fin k) :
    (coordMap K k i).appTop (AffineSpace.coord (Spec (.of K)) (ULift.up (0 : Fin 1))) =
      AffineSpace.coord (Spec (.of K)) (ULift.up i) :=
  coordMap_appTop_coordinate K k i

theorem kunnethHom_kunnethInv : kunnethHom K n ≫ kunnethInv K n = 𝟙 _ := by
  · refine AffineSpace.hom_ext ?_ fun i => ?_
    · rw [Category.assoc, kunnethInv_over, kunnethHom_fst_assoc, coordMap_over']
      simp
    · obtain ⟨i⟩ := i
      induction i using Fin.lastCases with
      | last =>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kunnethInv_appTop_coord_last,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, kunnethHom_fst]
        rw [coordMap_appTop_coordinate]
        simp
      | cast j =>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, kunnethInv_appTop_coord_castSucc,
          ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, kunnethHom_snd]
        simp [initProj]
theorem kunnethInv_kunnethHom : kunnethInv K n ≫ kunnethHom K n = 𝟙 _ := by
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp, kunnethHom_fst]
      refine AffineSpace.hom_ext ?_ fun i => ?_
      · rw [Category.assoc, coordMap_over', kunnethInv_over]
      · obtain ⟨i⟩ := i
        have : i = 0 := Subsingleton.elim _ _
        subst this
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, coordMap_appTop_coord_zero]
        exact kunnethInv_appTop_coord_last K n
    · rw [Category.assoc, Category.id_comp, kunnethHom_snd]
      refine AffineSpace.hom_ext ?_ fun i => ?_
      · rw [Category.assoc, initProj, AffineSpace.reindex_over, kunnethInv_over]
        exact pullback.condition
      · obtain ⟨i⟩ := i
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        simp only [initProj, AffineSpace.reindex_appTop_coord]
        exact kunnethInv_appTop_coord_castSucc K n i

/-- The Künneth morphism `kunnethHom K n : 𝔸ⁿ⁺¹ ⟶ 𝔸¹ ×_K 𝔸ⁿ` (last coordinate, initial
coordinates) is an isomorphism, with inverse `kunnethInv`. -/
instance isIso_kunnethHom : IsIso (kunnethHom K n) :=
  ⟨kunnethInv K n, kunnethHom_kunnethInv K n, kunnethInv_kunnethHom K n⟩

theorem initCoords_eq_image : initCoords.{u} n =
    Finset.univ.image (fun j : Fin n => (ULift.up j.castSucc : ULift.{u} (Fin (n + 1)))) := by
  ext ⟨x⟩
  simp only [initCoords, Finset.mem_erase, ne_eq, ULift.up.injEq, Finset.mem_univ, and_true,
    Finset.mem_image]
  constructor
  · intro h
    exact ⟨x.castPred h, by simp⟩
  · rintro ⟨j, -, rfl⟩
    exact Fin.castSucc_ne_last j

/-- `W' = {x₁⋯x_n ≠ 0} ⊂ 𝔸^n`. -/
noncomputable abbrev kunnethW : (𝔸(ULift.{u} (Fin n); Spec (.of K))).Opens :=
  prodMap K n ⁻¹ᵁ punctured K

theorem kunnethInv_preimage_initOpen :
    kunnethInv K n ⁻¹ᵁ initOpen K n = ksnd K n ⁻¹ᵁ kunnethW K n := by
  change kunnethInv K n ⁻¹ᵁ (𝔸(ULift.{u} (Fin (n + 1)); Spec (.of K))).basicOpen _ =
    ksnd K n ⁻¹ᵁ (prodMap K n ⁻¹ᵁ (affineLine K).basicOpen (coordinate K))
  rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top,
    Scheme.preimage_basicOpen_top]
  congr 1
  rw [prodMap_appTop_coordinate, prodCoord, map_prod, map_prod, initCoords_eq_image,
    Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective _ (ULift.up.inj h))]
  exact Finset.prod_congr rfl fun j _ => kunnethInv_appTop_coord_castSucc K n j

theorem range_initOpen_kunneth :
    Set.range ((initOpen K n).ι ≫ kunnethHom K n).base =
      Set.range (pullback.fst (ksnd K n) (kunnethW K n).ι).base := by
  rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
  have hx : ∀ x, (kunnethInv K n).base x ∈ initOpen K n ↔ ksnd K n x ∈ kunnethW K n := fun x => by
    have := congrArg (fun U : (kunnethProd K n).Opens => x ∈ U) (kunnethInv_preimage_initOpen K n)
    exact Iff.of_eq this
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine (hx _).1 ?_
    have h : (kunnethInv K n).base ((kunnethHom K n).base ((initOpen K n).ι.base v)) =
        (initOpen K n).ι.base v := by
      rw [← Scheme.Hom.comp_apply, kunnethHom_kunnethInv]; rfl
    show (kunnethInv K n).base ((kunnethHom K n).base ((initOpen K n).ι.base v)) ∈ _
    rw [h]; exact v.2
  · intro hxW
    refine ⟨⟨(kunnethInv K n).base x, (hx x).2 hxW⟩, ?_⟩
    change (kunnethHom K n).base ((kunnethInv K n).base x) = x
    rw [← Scheme.Hom.comp_apply, kunnethInv_kunnethHom]; rfl

/-- `V = D(x₁⋯x_n) ≅ (𝔸¹ ×_K 𝔸^n) ×_{𝔸^n} W'`. -/
noncomputable def kunnethV : (initOpen K n).toScheme ≅ pullback (ksnd K n) (kunnethW K n).ι :=
  IsOpenImmersion.isoOfRangeEq _ _ (range_initOpen_kunneth K n)

@[reassoc (attr := simp)]
theorem kunnethV_hom_fst :
    (kunnethV K n).hom ≫ pullback.fst _ _ = (initOpen K n).ι ≫ kunnethHom K n :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end KunnethGeometry

end ChowlaDraft
