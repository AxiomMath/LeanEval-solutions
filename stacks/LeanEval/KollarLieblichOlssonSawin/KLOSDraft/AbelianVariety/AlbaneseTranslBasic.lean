module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseTranslChart

set_option maxSynthPendingDepth 3

/-!
# Basic properties of the translation set-up: properness, integrality
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousIdeal

universe u

namespace KLOS.AV.Transl

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [Field K] (m : ℕ)

theorem algebraMap_G0_bijective : Function.Bijective (algebraMap K (G K m 0)) :=
  ⟨fun r s hrs => MvPolynomial.C_injective (Fin (m + 1)) K (congrArg Subtype.val hrs), by
    intro p
    have hp0 : p.val.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous (σ := Fin (m + 1))).2 p.property
    exact ⟨p.val.coeff 0,
      Subtype.ext ((MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p.val)).mp hp0).symm⟩⟩

instance : IsIso (Spec.map (CommRingCat.ofHom (algebraMap K (G K m 0)))) := by
  have : IsIso (CommRingCat.ofHom (algebraMap K (G K m 0))) :=
    (RingEquiv.ofBijective _ (algebraMap_G0_bijective K m)).toCommRingCatIso.isIso_hom
  infer_instance

instance : Algebra.FiniteType (G K m 0) (P K m) := by
  have : IsScalarTower K (G K m 0) (P K m) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := G K m 0) (A := P K m) fun _ => rfl
  exact Algebra.FiniteType.of_restrictScalars_finiteType K (G K m 0) (P K m)

instance : IsProper (hX K m) := by
  unfold hX
  infer_instance

instance : IsIntegral (X0 K m) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K m

instance : IsDomain (B K m) :=
  (MvPolynomial.algebraTensorAlgEquiv K (S K m) (σ := Fin (m + 1))).toMulEquiv.isDomain

/-- `Proj` of a graded domain whose irrelevant ideal is nonzero is integral. -/
theorem isIntegral_proj_of_isDomain {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] [IsDomain A]
    (hne : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥) : IsIntegral (AlgebraicGeometry.Proj 𝒜) := by
  let p : ProjectiveSpectrum 𝒜 := ⟨⊥, by simpa using (inferInstance : (⊥ : Ideal A).IsPrime), hne⟩
  have hp : closure ({p} : Set (ProjectiveSpectrum 𝒜)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (ProjectiveSpectrum.le_iff_mem_closure 𝒜 p x).mp
      (show p.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  have : IrreducibleSpace (AlgebraicGeometry.Proj 𝒜) :=
    (irreducibleSpace_def _).mpr (by
      show IsIrreducible (Set.univ : Set (ProjectiveSpectrum 𝒜))
      rw [← hp]
      exact isIrreducible_singleton.closure)
  have hstalk (x : AlgebraicGeometry.Proj 𝒜) :
      _root_.IsReduced ((AlgebraicGeometry.Proj 𝒜).presheaf.stalk x) := by
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    have : IsDomain (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal) :=
      Function.Injective.isDomain
        (algebraMap (HomogeneousLocalization.AtPrime 𝒜 x.asHomogeneousIdeal.toIdeal)
          (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
        (HomogeneousLocalization.val_injective _)
    exact isReduced_of_injective (Proj.stalkIso' 𝒜 x) (Proj.stalkIso' 𝒜 x).injective
  have : IsReduced (AlgebraicGeometry.Proj 𝒜) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance : IsIntegral (P0 K m) := by
  refine isIntegral_proj_of_isDomain (Gr K m) fun h => ?_
  have hmem : x0' K m ∈ (HomogeneousIdeal.irrelevant (Gr K m)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (x0'_mem K m)
  have h1 : x0' K m ∈ (⊥ : HomogeneousIdeal (Gr K m)).toIdeal := h hmem
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h1
  have h0 := h1
  have := congrArg (ev0 K m) h0
  simp [x0', x0] at this

instance : IsSeparated (hY K m) := by unfold hY; infer_instance

instance : LocallyOfFiniteType (hY K m) := by
  unfold hY
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance : LocallyOfFiniteType (hX K m) := by unfold hX; infer_instance

end KLOS.AV.Transl

end
