module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictBase
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.PicardQuotient

set_option maxSynthPendingDepth 3

/-!
# `Pic U` is torsion if the complement of `U ⊆ ℙᵐ` contains a hypersurface

`ℙᵐ` analogue of `StacksDraft/AlgebraicGeometry/ProjectiveLine/PicardQuotient.lean` and
`KLOS.Neron.isOfFinAddOrder_picardGroup_of_openImmersion`: if `U ⊆ D₊(f)` for a homogeneous `f` of
positive degree `d`, then `d • Pic U = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k

/-- The local rings of `ℙᵐ_k` are unique factorization domains. -/
theorem Pn.ufdStalk (x : Pn k m) : UniqueFactorizationMonoid ((Pn k m).presheaf.stalk x) :=
  have := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k m x
  IsRegularLocalRing.uniqueFactorizationMonoid _

variable (f : MvPolynomial (Fin (m + 1)) k)

/-- Every invertible module on `X = ℙᵐ_k ∖ V₊(f)` is the restriction of a twist `𝒪(e)`. -/
theorem exists_iso_pullback_twistingSheaf
    (L : (Proj.basicOpen 𝒜 f).toScheme.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible
      (Proj.basicOpen 𝒜 f).toScheme.presheaf
      (Proj.basicOpen 𝒜 f).toScheme.ringCatIsSheaf L) :
    ∃ e : ℤ, Nonempty (L ≅ (Scheme.Modules.pullback (Proj.basicOpen 𝒜 f).ι).obj
      (twistingSheaf 𝒜 e)) := by
  have : IsLocallyNoetherian (Pn k m) := Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  have : AlgebraicGeometry.SheafOfModules.IsInvertible
      (Proj.basicOpen 𝒜 f).toScheme.sheaf.obj
      (Proj.basicOpen 𝒜 f).toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨iso⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      (Proj.basicOpen 𝒜 f) L fun x _ => Pn.ufdStalk x
  obtain ⟨e, ⟨e'⟩⟩ := Stacks.PicardUFD.exists_iso_twistingSheaf_general k m L' hL'
  exact ⟨e, ⟨iso ≪≫ (Scheme.Modules.pullback _).mapIso e'⟩⟩

/-- The class in `Pic(ℙᵐ_k ∖ V₊(f))` of the twist `𝒪(e)`. -/
def complementTwistClass (e : ℤ) : (Proj.basicOpen 𝒜 f).toScheme.picardGroup :=
  Stacks.SheafOfModules.pullbackPicardClass (Proj.basicOpen 𝒜 f).ι
    (twistingSheaf 𝒜 e) (Stacks.PicardUFD.isInvertible_twistingSheaf k m e)

/-- **The map `ℤ → Pic(ℙᵐ_k ∖ V₊(f))` is surjective.** -/
theorem surjective_complementTwistClass : Function.Surjective (complementTwistClass f) := by
  intro c
  obtain ⟨L, hL, hLc⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    (Proj.basicOpen 𝒜 f).toScheme.presheaf
    (Proj.basicOpen 𝒜 f).toScheme.ringCatIsSheaf c
  obtain ⟨e, ⟨iso⟩⟩ := exists_iso_pullback_twistingSheaf f L hL
  refine ⟨e, ?_⟩
  rw [← hLc]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨iso.symm⟩

/-- **The map `ℤ → Pic(ℙᵐ_k ∖ V₊(f))` is additive.** -/
theorem complementTwistClass_add (e e' : ℤ) :
    complementTwistClass f (e + e') = complementTwistClass f e + complementTwistClass f e' := by
  have hm := Stacks.PicardUFD.isInvertible_twistingSheaf k m e
  have hm' := Stacks.PicardUFD.isInvertible_twistingSheaf k m e'
  have htens := Stacks.SheafOfModules.isInvertible_schemeTensor
    (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 e)
    (twistingSheaf 𝒜 e') hm hm'
  have h1 : complementTwistClass f e + complementTwistClass f e' =
      Stacks.SheafOfModules.pullbackPicardClass (Proj.basicOpen 𝒜 f).ι
        (Stacks.SheafOfModules.schemeTensor (AlgebraicGeometry.Proj 𝒜)
          (twistingSheaf 𝒜 e) (twistingSheaf 𝒜 e')) htens :=
    (Stacks.SheafOfModules.pullbackPicardClass_tensorSheaf _ _ _ hm hm' htens).symm
  rw [h1]
  exact Stacks.SheafOfModules.pullbackPicardClass_congr _ _ _ _ htens
    (Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso 𝒜
      (Stacks.PicardUFD.degreeOneCover k m) e e').symm

/-- **The homomorphism `ℤ → Pic(ℙᵐ_k ∖ V₊(f))`**, `e ↦ 𝒪(e)|_X`. -/
def complementTwistHom : ℤ →+ (Proj.basicOpen 𝒜 f).toScheme.picardGroup :=
  AddMonoidHom.mk' (complementTwistClass f) (complementTwistClass_add f)

/-- **The twist `𝒪(nd)` becomes trivial on `X = ℙᵐ_k ∖ V₊(f)`** when `f` is homogeneous of
degree `d`. -/
theorem complementTwistClass_mul_degree {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℤ) :
    complementTwistClass f (n * d) = 0 :=
  (Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _ _).mpr
    ⟨((Scheme.Modules.restrictFunctorIsoPullback
        (Proj.basicOpen 𝒜 f).ι).app (twistingSheaf 𝒜 (n * d))).symm ≪≫
      Stacks.AlgebraicGeometry.ProjInvertibleLocus.restrictIsoUnitOfOverIsoUnit _ _
        (Stacks.AlgebraicGeometry.ProjTrivialization.twistingSheafOverBasicOpenIsoUnit
          𝒜 hf n)⟩

/-- **`Pic(X)` is killed by `d = deg f`.** -/
theorem nsmul_degree_eq_zero {d : ℕ} (hf : f ∈ 𝒜 d)
    (c : (Proj.basicOpen 𝒜 f).toScheme.picardGroup) : d • c = 0 := by
  obtain ⟨e, rfl⟩ := surjective_complementTwistClass f c
  have h2 : d • complementTwistClass f e = complementTwistClass f (e * d) := by
    show d • complementTwistHom f e = complementTwistHom f (e * d)
    rw [← map_nsmul]
    congr 1
    ring
  rw [h2, complementTwistClass_mul_degree f hf e]


/-- Restriction `Pic(ℙᵐ_k) ⟶ Pic(V)` to an open subscheme is surjective ([Stacks, Tag 0BD9]). -/
theorem surjective_pullbackPicardHom_ι_Pn (V : (Pn k m).Opens) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom V.ι) := by
  haveI : IsLocallyNoetherian (Pn k m) := Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  intro y
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    V.toScheme.presheaf V.toScheme.ringCatIsSheaf y
  have : AlgebraicGeometry.SheafOfModules.IsInvertible V.toScheme.sheaf.obj
      V.toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨e⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      V L fun x _ => Pn.ufdStalk x
  have hL'' : Stacks.SheafOfModules.IsInvertible (Pn k m).presheaf (Pn k m).ringCatIsSheaf L' :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL'
  refine ⟨(Pn k m).picardClass L' hL'', ?_⟩
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass V.ι L' hL'').trans
    ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e.symm⟩)

/-- **`Pic U` is torsion** for an open subscheme `U ⊆ D₊(f) ⊆ ℙᵐ_k`, `f` homogeneous of positive
degree: this holds as soon as the complement of `U` contains a hypersurface. -/
theorem isOfFinAddOrder_picardGroup_of_subset_basicOpen {U : Scheme.{u}} (j : U ⟶ Pn k m)
    [IsOpenImmersion j] {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d)
    (hsub : Set.range j.base ⊆ (Proj.basicOpen 𝒜 f : Set (Pn k m)))
    (x : U.picardGroup) : IsOfFinAddOrder x := by
  set D := Proj.basicOpen 𝒜 f with hD
  let V : (Pn k m).Opens := j.opensRange
  let e : U ≅ V.toScheme := j.isoOpensRange
  have he : e.hom ≫ V.ι = j := j.isoOpensRange_hom_ι
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_ι_Pn V
    (Stacks.SheafOfModules.pullbackPicardHom e.inv x)
  have hx : x = Stacks.SheafOfModules.pullbackPicardHom j w := by
    rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hw,
      ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
      Stacks.SheafOfModules.pullbackPicardHom_id]
    rfl
  have hrange : Set.range j.base ⊆ Set.range D.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hsub
  let j' : U ⟶ D.toScheme := IsOpenImmersion.lift D.ι j hrange
  have hj' : j' ≫ D.ι = j := IsOpenImmersion.lift_fac D.ι j hrange
  have hdz : d • Stacks.SheafOfModules.pullbackPicardHom D.ι w = 0 :=
    nsmul_degree_eq_zero f hf _
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨d, hd, ?_⟩
  rw [hx, ← hj', Stacks.SheafOfModules.pullbackPicardHom_comp_apply, ← map_nsmul, hdz, map_zero]

end KLOS.Ji

end
