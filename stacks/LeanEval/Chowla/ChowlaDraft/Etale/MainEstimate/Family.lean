module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Base
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Generic
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d2: the family `X = ℙ^t_S`, `f' : X ⟶ S`, `K`, `Z`, `ι` (node N1-data)

With `g = ∏_{α ∈ αs} (T - α)` and `C = Pencil.standardPencilCompactification k f g t`
(`ℙ^t` over `pencilBase k = 𝔸²_{c₁,c₂}`), we set
* `X := C.Xbar ×_{𝔸²} S` (pullback along `S ⟶ 𝔸¹ ⟶ 𝔸²`, `c ↦ (1, c)`), `f' := snd`, proper by base change;
* `K₀ := j_! L` on `C.Xbar` (`L` the quadratic Kummer sheaf of the pencil norm, NOT `cover_* Λ = Λ ⊕ L`,
  whose cohomology has the extra summand `H_c(U, Λ)`) and `K := fst⁻¹ K₀`;
* `Z := X ×_S Spec k` the special fibre (a copy of `ℙ^t_k`), `ι := fst`;
* `B` a big étale site containing `X` and `S`.

The `SpecializationSetup` is obtained from the d1 lemmas of `Base.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- `g = ∏_{α ∈ αs} (T - α)`, the squarefree polynomial with root multiset `αs`. -/
noncomputable def gOf (αs : Multiset k) : Polynomial k :=
  (αs.map fun α => Polynomial.X - Polynomial.C α).prod

variable (αs : Multiset k) (f : Polynomial k) (t : ℕ)

/-- The standard compactification `ℙ^t_{𝔸²}` of the pencil attached to `(f, g, t)`. -/
noncomputable abbrev pencilC : Pencil.PencilCompactification k f (gOf k αs) t :=
  Pencil.standardPencilCompactification k f (gOf k αs) t

/-- **d2.** The total space `X = ℙ^t_S`, the pullback of the compactification along
`S ⟶ 𝔸¹ ⟶ 𝔸²`, `c ↦ (1, c)`. -/
noncomputable abbrev famX : Scheme.{u} :=
  pullback (pencilC k αs f t).π (baseToPencilBase k)

/-- The structure map `f' : X ⟶ S`. -/
noncomputable abbrev famF : famX k αs f t ⟶ baseS k := pullback.snd _ _

/-- `f'` is proper (base change of the proper `ℙ^t_{𝔸²} ⟶ 𝔸²`). -/
instance : IsProper (famF k αs f t) := inferInstance

/-- The special fibre `Z = X ×_S Spec k`. -/
noncomputable abbrev famZ : Scheme.{u} := pullback (famF k αs f t) (specialPoint k)

/-- The inclusion `ι : Z ⟶ X` of the special fibre. -/
noncomputable abbrev famι : famZ k αs f t ⟶ famX k αs f t := pullback.fst _ _

variable (ℓ : ℕ)

/-- The quadratic Kummer sheaf `L = coker (Λ ⟶ cover_* Λ)` of the pencil on the affine part `𝒰`,
as a complex concentrated in degree `0`. (For `ℓ` odd, `cover_* Λ ≅ Λ ⊕ L`, so local acyclicity of
`j_!(cover_* Λ)` (`Pencil.pencil_isUniversallyLocallyAcyclicRelative`) passes to the summand `j_! L`.) -/
noncomputable abbrev famL : smallEtaleDerivedCategory (Pencil.pencilAffine k f (gOf k αs) t) :=
  (DerivedCategory.singleFunctor _ 0).obj
    ((etaleModuleForgetAb (ZMod ℓ) (Pencil.pencilAffine k f (gOf k αs) t)).obj
      (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ (algebraMap (Pencil.FibreRing k t)
        (Pencil.AffineRing k f (gOf k αs) t) (Pencil.pencilNorm k f (gOf k αs) t))))

/-- `K₀ = j_! L` on `ℙ^t_{𝔸²}`. -/
noncomputable def famK₀ : smallEtaleDerivedCategory (pencilC k αs f t).Xbar :=
  (Pencil.derivedExtensionByZeroAb (pencilC k αs f t).j).obj (famL k αs f t ℓ)

/-- **d2.** The complex `K` on `X`: the pullback of `K₀` along `X ⟶ ℙ^t_{𝔸²}`. -/
noncomputable def famK : smallEtaleDerivedCategory (famX k αs f t) :=
  (smallEtaleDerivedPullbackAb (pullback.fst (pencilC k αs f t).π (baseToPencilBase k))).obj
    (famK₀ k αs f t ℓ)

/-- The complex `famK` of the family is concentrated in degrees `≥ 0`. -/
theorem famK_isGE [Fact ℓ.Prime] : (famK k αs f t ℓ).IsGE 0 :=
  Pencil.isGE_mapDerivedCategory_obj _ _ 0
    (Pencil.isGE_mapDerivedCategory_obj _ _ 0 inferInstance)

/-- `K` is killed by `ℓ` (`L` is a sheaf of `ℤ/ℓ`-modules; `ℓ • 𝟙 = 0` is preserved by the additive
functors `j_!` and pullback; compare `Kummer.HmilAb_torsion`). -/
theorem famK_killed : (ℓ : ℤ) • 𝟙 (famK k αs f t ℓ) = 0 := by
  have h1 : (ℓ : ℤ) • 𝟙 (famL k αs f t ℓ) = 0 := by
    have h0 : ℓ • 𝟙 ((etaleModuleForgetAb (ZMod ℓ) (Pencil.pencilAffine k f (gOf k αs) t)).obj
        (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ (algebraMap (Pencil.FibreRing k t)
          (Pencil.AffineRing k f (gOf k αs) t) (Pencil.pencilNorm k f (gOf k αs) t)))) = 0 :=
      nsmul_id_forgetZMod_eq_zero ℓ _ _
    have := congrArg (DerivedCategory.singleFunctor _ 0).map h0
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero] at this
    simpa using this
  have h2 := congrArg (Pencil.derivedExtensionByZeroAb (pencilC k αs f t).j).map h1
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zero] at h2
  have h3 := congrArg (smallEtaleDerivedPullbackAb
    (pullback.fst (pencilC k αs f t).π (baseToPencilBase k))).map h2
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_zero] at h3
  exact h3

/-- A big étale site containing `X` and `S`. -/
noncomputable def famSite : BigEtaleSite.{u} :=
  haveI := small_pair.{u} (famX k αs f t) (baseS k)
  BigEtaleSite.ofSet {famX k αs f t, baseS k}

/-- The site `famSite` contains the total space `famX`. -/
theorem famSite_containsX : (famSite k αs f t).Contains (famX k αs f t) :=
  BigEtaleSite.contains_ofSet _ (by simp)

/-- The site `famSite` contains the base `baseS`. -/
theorem famSite_containsS : (famSite k αs f t).Contains (baseS k) :=
  BigEtaleSite.contains_ofSet _ (by simp)

/-- The `SpecializationSetup` of the family: the `trait`, `generic`, `special` fields come from the d1
lemmas of `Base.lean`; the special fibre `Z` is the pullback by construction. -/
theorem famSetup : VanishingCycles.SpecializationSetup (famF k αs f t) (baseη k) (famι k αs f t) where
  trait := exists_trait k
  generic := ⟨(genericGeometricPoint k).residueField, inferInstance, inferInstance, ⟨Iso.refl _⟩,
    baseη_isGenericPoint k⟩
  special := ⟨k, inferInstance, specialPoint k, isClosedImmersion_specialPoint k, Iso.refl _, by simp⟩

end PencilData
end LocalModel
end ChowlaDraft
