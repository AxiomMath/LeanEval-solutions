module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Tensor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AbelianSubvariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.InverseIsogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KillSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelL

set_option maxSynthPendingDepth 3

/-!
# A Poincaré factor of an abelian variety for a homomorphism to a group scheme

Let `k` be algebraically closed of characteristic `0`, `B` an abelian variety, `J` a separated
group scheme locally of finite type over `k`, and `f : B ⟶ J` a homomorphism.  Then there is an
abelian subvariety `i : C ↪ B` with a homomorphism `p : B ⟶ C` such that `p ≫ i ≫ f = f ^ d`
for some `d > 0` and `ker (i ≫ f)` is finite.  (`J` need not be commutative: `f ^ d` is the
`d`-th power in the group `Hom(B, J)` of morphisms, and equals `[d] ≫ f`.)

Proof: let `K0 ↪ B` be an abelian subvariety killed by `f` of maximal dimension (`= (ker f)⁰_red`);
`C` a Poincaré complement of `K0`; `K0 × C → B` is an isogeny; invert it up to `[d]`, and let `p`
be the `C`-component of the inverse.  `p ≫ i ≫ f = f ^ d` is checked after precomposing with the
(surjective) isogeny, using that `J` is separated and `B` reduced.  Finiteness of `ker (i ≫ f)`:
otherwise `ker (i ≫ f)` contains an abelian subvariety `Y' ⊆ C`, killed by `f`, and
`K0 + Y'` is an abelian subvariety killed by `f` of dimension `> dim K0`.

## Sorried inputs
* `exists_maxKilled` (easy-medium: nonempty by the trivial subvariety, bounded by `dim B`).
* `finite_ker_of_complement` (hard-medium: dimension count with `exists_image` (AV-B B1)).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj
open CartesianMonoidalCategory

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- There is an abelian subvariety `K0 ↪ B` killed by `f` whose underlying set is maximal among
irreducible subsets of `f⁻¹(e)` (`K0 = (ker f)⁰_red`). -/
theorem exists_maxKilled [IsAlgClosed k] [CharZero k] (B : Ob k) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety k B] {J : Ob k} [GrpObj J] [IsSeparated J.hom] (f : B ⟶ J) [IsMonHom f] :
    ∃ (K0 : Ob k) (_ : GrpObj K0) (_ : IsCommMonObj K0) (_ : IsAbelianVariety k K0)
      (j : K0 ⟶ B) (_ : IsMonHom j), IsClosedImmersion j.left ∧ j ≫ f = 1 ∧
      ∀ D : Set B.left, IsIrreducible D → D ⊆ Poincare.kerSet f → Set.range j.left ⊆ D →
        D ⊆ Set.range j.left := by
  have hT := Poincare.isRatSubgroup_kerSet (f := f)
  have h0 : IsIrreducible ({Poincare.ratPt B 1} : Set B.left) := isIrreducible_singleton
  have h0T : ({Poincare.ratPt B 1} : Set B.left) ⊆ Poincare.kerSet f := by
    rw [← Poincare.range_rat_left]; exact hT.one
  obtain ⟨C, hCcl, hCirr, hDC, hCT, hCmax⟩ := hT.exists_maximal_irreducible h0 h0T
  have hC : Poincare.MaxIrr B (Poincare.kerSet f) C :=
    ⟨hCcl, hCirr, hDC rfl, hCT, hCmax⟩
  obtain ⟨Y, _, _, hY, j, _, hj, hrange⟩ := Poincare.exists_abelianSubvariety_range_eq hT hC
  haveI : IsIntegral Y.left := GeometricallyIntegral.isIntegral_of_subsingleton Y.hom
  refine ⟨Y, inferInstance, inferInstance, hY, j, inferInstance, hj, ?_, ?_⟩
  · exact Poincare.comp_eq_one_of_range_subset_of_isReduced j (by rw [hrange]; exact hCT)
  · intro D hD hDT hjD
    rw [hrange] at hjD ⊢
    exact hCmax D hD hDT hjD

/-- If `K0 ↪ B` is a killed abelian subvariety, maximal as in `exists_maxKilled`, and `C ↪ B` is an
abelian subvariety with `K0 × C → B` an isogeny, then `ker (C ↪ B → J)` is finite. -/
theorem finite_ker_of_complement [IsAlgClosed k] [CharZero k] (B : Ob k) [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety k B] {J : Ob k} [GrpObj J] [IsSeparated J.hom]
    [LocallyOfFiniteType J.hom] (f : B ⟶ J) [IsMonHom f]
    (K0 : Ob k) [GrpObj K0] [IsCommMonObj K0] [IsAbelianVariety k K0] (j : K0 ⟶ B) [IsMonHom j]
    (hj : IsClosedImmersion j.left) (hjf : j ≫ f = 1)
    (hmax : ∀ D : Set B.left, IsIrreducible D → D ⊆ Poincare.kerSet f →
      Set.range j.left ⊆ D → D ⊆ Set.range j.left)
    (C : Ob k) [GrpObj C] [IsCommMonObj C] [IsAbelianVariety k C] (i : C ⟶ B) [IsMonHom i]
    (hi : IsClosedImmersion i.left) [IsIsogeny (sumHom_poincare j i)] :
    IsFinite (KLOS.Descent.kerHom (i ≫ f)) := by
  haveI : IsProper C.hom := (inferInstance : IsAbelianVariety k C).toIsProperVariety.toIsProper
  haveI : LocallyOfFiniteType C.hom := inferInstance
  by_contra hnf
  have hinf : {x : 𝟙_ (Ob k) ⟶ C | x ≫ i ≫ f = 1}.Infinite := fun hfin =>
    hnf (Poincare.isFinite_kerHom_of_finite_points (i ≫ f) hfin)
  have hT := Poincare.isRatSubgroup_kerSet (f := i ≫ f)
  obtain ⟨Y', _, _, hY', j', hj'mon, hj'ci, hnt, hrange⟩ :=
    exists_abelianSubvariety_of_isClosed C (Poincare.kerSet (i ≫ f)) hT.isClosed hT.one hT.mul
      hT.inv (Set.Infinite.mono (fun x hx =>
        Poincare.range_subset_kerSet_of_comp_eq_one x hx) hinf)
  haveI : IsIntegral Y'.left := GeometricallyIntegral.isIntegral_of_subsingleton Y'.hom
  have hj'f : j' ≫ i ≫ f = 1 :=
    Poincare.comp_eq_one_of_range_subset_of_isReduced (f := i ≫ f) j' hrange
  haveI : IsAbelianVariety k (K0 ⊗ Y') := inferInstance
  haveI : IsIntegral (K0 ⊗ Y').left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (K0 ⊗ Y').hom
  obtain ⟨g, hg⟩ : ∃ g, g = sumHom_poincare j (j' ≫ i) := ⟨_, rfl⟩
  have hgf : g ≫ f = 1 := by
    rw [hg, sumHom_poincare, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hjf, hj'f,
      MonObj.comp_one, MonObj.comp_one, _root_.mul_one]
  have hDirr : IsIrreducible (Set.range g.left) := by
    have := (IrreducibleSpace.isIrreducible_univ (K0 ⊗ Y').left).image g.left
      g.left.continuous.continuousOn
    rwa [Set.image_univ] at this
  have e1 : lift (𝟙 K0) (toUnit K0 ≫ η[Y']) ≫ g = j := by
    simp only [hg, sumHom_poincare, MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc,
      Category.id_comp, IsMonHom.one_hom_assoc, IsMonHom.one_hom]
    rw [← CategoryTheory.Hom.one_def, _root_.mul_one]
  have e2 : lift (toUnit Y' ≫ η[K0]) (𝟙 Y') ≫ g = j' ≫ i := by
    simp only [hg, sumHom_poincare, MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc,
      Category.id_comp, IsMonHom.one_hom_assoc, IsMonHom.one_hom]
    rw [← CategoryTheory.Hom.one_def, _root_.one_mul]
  have hjD : Set.range j.left ⊆ Set.range g.left := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(lift (𝟙 K0) (toUnit K0 ≫ η[Y'])).left x, by
      have := congrArg (fun m : K0 ⟶ B => m.left x) e1
      exact this⟩
  have hD := hmax _ hDirr (Poincare.range_subset_kerSet_of_comp_eq_one g hgf) hjD
  have hsub : Set.range (j' ≫ i).left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    apply hD
    exact ⟨(lift (toUnit Y' ≫ η[K0]) (𝟙 Y')).left x, by
      have := congrArg (fun m : Y' ⟶ B => m.left x) e2
      exact this⟩
  haveI : IsReduced (𝟙_ (Ob k)).left := inferInstanceAs (IsReduced (Spec (.of k)))
  have hex : ∀ y : 𝟙_ (Ob k) ⟶ Y', ∃ a : 𝟙_ (Ob k) ⟶ K0, a ≫ j = y ≫ j' ≫ i := fun y => by
    obtain ⟨a', ha'⟩ := exists_lift_of_isClosedImmersion j.left (y ≫ j' ≫ i).left (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hsub ⟨y.left x, rfl⟩
      exact ⟨z, hz.trans rfl⟩)
    refine ⟨Over.homMk a' ?_, Over.OverMorphism.ext ha'⟩
    have h1 : (y ≫ j' ≫ i).left ≫ B.hom = 𝟙 _ := Over.w _
    rw [← ha', Category.assoc, Over.w j] at h1
    exact h1
  choose a ha using hex
  let Θ : (𝟙_ (Ob k) ⟶ Y') → (𝟙_ (Ob k) ⟶ K0 ⊗ C) := fun y => lift (a y) ((y ≫ j')⁻¹)
  have hΘ : ∀ y, Θ y ≫ sumHom_poincare j i = 1 := fun y => by
    simp only [Θ, sumHom_poincare, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, ha]
    rw [GrpObj.inv_comp, Category.assoc, mul_inv_cancel]
  have hmono : Mono j' := by
    haveI : Mono j'.left := inferInstance
    exact Over.mono_of_mono_left j'
  have hinj : Function.Injective Θ := fun y y' h => by
    have h1 := congrArg (fun m => m ≫ snd K0 C) h
    simp only [Θ, lift_snd] at h1
    exact (cancel_mono j').1 (inv_injective h1)
  have hPinf := Poincare.infinite_ratPts_of_nontrivial Y' hnt
  haveI : Infinite (𝟙_ (Ob k) ⟶ Y') := Set.infinite_univ_iff.1 hPinf
  exact (Set.infinite_of_injective_forall_mem hinj hΘ)
    (Poincare.finite_points_of_isFinite_kerHom (sumHom_poincare j i) IsIsogeny.finite_ker)

/-- **Poincaré factor.**  See the module docstring. -/
theorem exists_poincare_factor_comm [IsAlgClosed k] [CharZero k] (B : Ob k) [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety k B] {J : Ob k} [GrpObj J] [IsSeparated J.hom]
    [LocallyOfFiniteType J.hom] (f : B ⟶ J) [IsMonHom f] :
    ∃ (C : Ob k) (_ : GrpObj C) (_ : IsAbelianVariety k C) (i : C ⟶ B) (p : B ⟶ C),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ IsMonHom p ∧
      ∃ d : ℕ, 0 < d ∧ p ≫ i ≫ f = f ^ d ∧ IsFinite (KLOS.Descent.kerHom (i ≫ f)) := by
  obtain ⟨K0, _, _, _, j, _, hj, hjf, hmax⟩ := exists_maxKilled B f
  obtain ⟨C, _, hCav, i, _, hi, hiso⟩ := exists_complement B K0 j hj
  haveI : IsProper C.hom := hCav.toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral C.hom := hCav.toGeometricallyIntegral
  haveI : IsCommMonObj C := isCommMonObj_of_isProper_of_geometricallyIntegral C
  haveI : IsAbelianVariety k (K0 ⊗ C) := inferInstance
  haveI : IsCommMonObj (K0 ⊗ C) := inferInstance
  obtain ⟨d, hd, ψ, hψ, hψφ⟩ := exists_inverse_isogeny (sumHom_poincare j i)
  refine ⟨C, inferInstance, hCav, i, ψ ≫ snd K0 C, inferInstance, hi, inferInstance, d,
    Nat.pos_of_ne_zero hd, ?_, finite_ker_of_complement B f K0 j hj hjf hmax C i hi⟩
  -- check after precomposing with the surjective isogeny `φ = sumHom_poincare j i`
  set φ := sumHom_poincare j i with hφ
  have hφf : φ ≫ f = snd K0 C ≫ i ≫ f := by
    rw [hφ, sumHom_poincare, MonObj.mul_comp, Category.assoc, hjf, comp_one, _root_.one_mul, Category.assoc]
  have h1 : φ ≫ ψ ≫ snd K0 C = snd K0 C ≫ mulN C d := by
    rw [← Category.assoc, hψφ, mulN, mulN, GrpObj.zpow_comp, GrpObj.comp_zpow, Category.comp_id,
      Category.id_comp]
  have h2 : φ ≫ (ψ ≫ snd K0 C) ≫ i ≫ f = φ ≫ f ^ d := by
    rw [← Category.assoc, h1, Category.assoc, mulN, GrpObj.zpow_comp, Category.id_comp,
      MonObj.comp_pow, hφf, ← zpow_natCast, GrpObj.comp_zpow]
  haveI : IsReduced B.left := inferInstance
  haveI : IsDominant φ.left := ⟨(IsIsogeny.surjective (φ := φ)).denseRange⟩
  refine Over.OverMorphism.ext ?_
  exact ext_of_isDominant_of_isSeparated J.hom (by rw [Over.w, Over.w]) φ.left
    (by simpa using congrArg Over.Hom.left h2)

end KLOS.AV

end
