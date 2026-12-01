module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationCoefficientBasePointIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRestrictionIsogeny

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `ℱ_ρ` at two base points is isogenous to `ℱ_{ρ ∘ φ_t}` (rational coefficients)

The plain (no extra coefficient ring) version of
`Stacks.EtaleCohomology.exists_basePoint_representationSheafCommutantCoefficientSheaf_isogeny`,
proved like `exists_inverseImage_representationSheaf_isogeny` with
`representationLAdicSheafBasePointIso` in place of the inverse-image iso.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (B : BigEtaleSite.{u}) (X : B.Scheme) [ConnectedSpace X.1] {x x' : GeometricPoint X.1}
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.1] (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x')

/-- **`ℱ_ρ` at `x̄` is isogenous to `ℱ_{ρ ∘ φ_t}` at `x̄'`** (change of geometric base point along
an
isomorphism `t` of fibre functors). -/
public theorem exists_basePoint_representationSheaf_isogeny {r : ℕ}
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ) :
    ∃ (φ : LAdicSheaf.representationSheaf B X x ρ hρ ⟶
        LAdicSheaf.representationSheaf B X x'
          (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
          (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous))
      (ψ : LAdicSheaf.representationSheaf B X x'
          (ρ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom)
          (hρ.comp (etaleFundamentalGroupBasePointHom t).continuous) ⟶
        LAdicSheaf.representationSheaf B X x ρ hρ)
      (N : ℕ), φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _ := by
  have := compactSpace_etaleFundamentalGroup X.1 x
  have := compactSpace_etaleFundamentalGroup X.1 x'
  set φ₀ := (etaleFundamentalGroupBasePointHom t).toMonoidHom
  have hφ₀ : Continuous φ₀ := (etaleFundamentalGroupBasePointHom t).continuous
  set ρ' := ρ.comp φ₀
  have hρ' : Continuous ρ' := hρ.comp hφ₀
  let I := representationLAdicSheafBasePointIso B X t (continuous_integralModel ρ hρ)
  set P := (exists_conj_integral ρ hρ).choose
  set Q := (exists_conj_integral ρ' hρ').choose
  obtain ⟨φ, ψ, N, h₁, h₂⟩ := exists_representationLAdicSheaf_isogeny_of_conj B X x'
    (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x')
    (τ₁ := (integralModel ρ hρ).comp φ₀) ((continuous_integralModel ρ hρ).comp hφ₀)
    (continuous_integralModel ρ' hρ') (P⁻¹ * Q)
    (fun g => by
      have key : Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))
          (integralModel ρ' hρ' g) = (P⁻¹ * Q)⁻¹ *
            Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := ℓ))
              (integralModel ρ hρ (φ₀ g)) * (P⁻¹ * Q) := by
        rw [map_integralModel, map_integralModel]
        change Q⁻¹ * ρ (φ₀ g) * Q = (P⁻¹ * Q)⁻¹ * (P⁻¹ * ρ (φ₀ g) * P) * (P⁻¹ * Q)
        group
      have h := congrArg Units.val key
      rw [Units.val_mul, Units.val_mul] at h
      exact h)
  exact ⟨I.hom ≫ φ, ψ ≫ I.inv, N, isogeny_iso_comp I φ ψ _ h₁ h₂⟩

end Stacks.EtaleCohomology

namespace Stacks.EtaleCohomology

variable {ℓ : ℕ} [Fact ℓ.Prime] (B : BigEtaleSite.{u})

variable [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]

/-- Two `ℓ`-adic sheaves are *isogenous* if there are morphisms both ways whose composites are
`ℓ ^ N`. -/
def LAdicSheaf.Isogenous {X : B.Scheme} [IsNoetherian X.1] (F G : LAdicSheaf.{u, u + 1} B X ℓ) :
    Prop :=
  ∃ (φ : F ⟶ G) (ψ : G ⟶ F) (N : ℕ), φ ≫ ψ = (ℓ ^ N) • 𝟙 _ ∧ ψ ≫ φ = (ℓ ^ N) • 𝟙 _

variable {B} {X : B.Scheme} [IsNoetherian X.1]

theorem LAdicSheaf.Isogenous.trans {F G H : LAdicSheaf.{u, u + 1} B X ℓ}
    (h₁ : LAdicSheaf.Isogenous (ℓ := ℓ) B F G) (h₂ : LAdicSheaf.Isogenous B G H) :
    LAdicSheaf.Isogenous (ℓ := ℓ) B F H := by
  obtain ⟨φ₁, ψ₁, N₁, a₁, b₁⟩ := h₁
  obtain ⟨φ₂, ψ₂, N₂, a₂, b₂⟩ := h₂
  refine ⟨φ₁ ≫ φ₂, ψ₂ ≫ ψ₁, N₁ + N₂, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc φ₂, a₂, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, a₁, smul_smul, ← pow_add, add_comm]
  · rw [Category.assoc, ← Category.assoc ψ₁, b₁, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, b₂, smul_smul, ← pow_add]

theorem LAdicSheaf.Isogenous.symm {F G : LAdicSheaf.{u, u + 1} B X ℓ}
    (h : LAdicSheaf.Isogenous (ℓ := ℓ) B F G) : LAdicSheaf.Isogenous B G F := by
  obtain ⟨φ, ψ, N, a, b⟩ := h
  exact ⟨ψ, φ, N, b, a⟩

/-- Inverse image preserves isogeny. -/
theorem LAdicSheaf.Isogenous.inverseImage {Y : B.Scheme} [IsNoetherian Y.1] (f : Y ⟶ X)
    {F G : LAdicSheaf.{u, u + 1} B X ℓ} (h : LAdicSheaf.Isogenous (ℓ := ℓ) B F G) :
    LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage (ℓ := ℓ) f F)
      (LAdicSheaf.inverseImage (ℓ := ℓ) f G) := by
  obtain ⟨φ, ψ, N, a, b⟩ := h
  refine ⟨LAdicSheaf.inverseImageMap f φ, LAdicSheaf.inverseImageMap f ψ, N, ?_, ?_⟩
  · change (LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map φ ≫
      (LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map ψ = _
    rw [← Functor.map_comp, a, Functor.map_nsmul]
    exact congrArg _ ((LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map_id F)
  · change (LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map ψ ≫
      (LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map φ = _
    rw [← Functor.map_comp, b, Functor.map_nsmul]
    exact congrArg _ ((LAdicSheaf.inverseImageFunctor (ℓ := ℓ) f).map_id G)

section Chain

variable {X₀ Z Y : B.Scheme} [ConnectedSpace X₀.1] [ConnectedSpace Z.1] [ConnectedSpace Y.1]
  [IsNoetherian X₀.1] [IsNoetherian Z.1] [IsNoetherian Y.1]

/-- **Restriction of `ℱ_τ` along `Y ⟶ Z ⟶ X₀`, at an arbitrary base point `v` of `Y`.**  The sheaf
`ι⁻¹ f⁻¹ ℱ_τ` is isogenous to `ℱ_ρ` for a continuous `ρ : π₁(Y, v) → GL_r(ℚ_ℓ)` which takes values
in
the image of `τ` (a change of base point, then restriction twice). -/
theorem exists_inverseImage_inverseImage_representationSheaf_isogeny_basePoint {r : ℕ}
    (f : Z ⟶ X₀) (ι : Y ⟶ Z) (x₀ : GeometricPoint X₀.1) (v : GeometricPoint Y.1)
    (τ : EtaleFundamentalGroup X₀.1 x₀ →* GL (Fin r) ℚ_[ℓ]) (hτ : Continuous τ) :
    ∃ (ρ : EtaleFundamentalGroup Y.1 v →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
      (t : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor ((v.map ι.hom).map f.hom)),
      (∀ g, ρ g = τ (etaleFundamentalGroupBasePointHom t
        (etaleFundamentalGroupMap f.hom (v.map ι.hom) (etaleFundamentalGroupMap ι.hom v g)))) ∧
      LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage (ℓ := ℓ) ι
        (LAdicSheaf.inverseImage (ℓ := ℓ) f
          (LAdicSheaf.representationSheaf B X₀ x₀ τ hτ)))
        (LAdicSheaf.representationSheaf B Y v ρ hρ) := by
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace X₀.1 x₀
    ((v.map ι.hom).map f.hom)
  have hτ₀c : Continuous (τ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom) :=
    hτ.comp (etaleFundamentalGroupBasePointHom t).continuous
  have hτ₁c : Continuous ((τ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom).comp
      (etaleFundamentalGroupMap f.hom (v.map ι.hom)).toMonoidHom) :=
    hτ₀c.comp (etaleFundamentalGroupMap f.hom (v.map ι.hom)).continuous
  refine ⟨((τ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom).comp
      (etaleFundamentalGroupMap f.hom (v.map ι.hom)).toMonoidHom).comp
      (etaleFundamentalGroupMap ι.hom v).toMonoidHom,
    hτ₁c.comp (etaleFundamentalGroupMap ι.hom v).continuous, t, fun g => rfl, ?_⟩
  have s0 : LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.representationSheaf B X₀ x₀ τ hτ)
      (LAdicSheaf.representationSheaf B X₀ ((v.map ι.hom).map f.hom)
        (τ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom) hτ₀c) :=
    exists_basePoint_representationSheaf_isogeny B X₀ t τ hτ
  have s1 : LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage (ℓ := ℓ) f
      (LAdicSheaf.representationSheaf B X₀ ((v.map ι.hom).map f.hom)
        (τ.comp (etaleFundamentalGroupBasePointHom t).toMonoidHom) hτ₀c))
      (LAdicSheaf.representationSheaf B Z (v.map ι.hom) _ hτ₁c) :=
    exists_inverseImage_representationSheaf_isogeny (ℓ := ℓ) B f (v.map ι.hom) _ hτ₀c
  have s2 : LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage (ℓ := ℓ) ι
      (LAdicSheaf.representationSheaf B Z (v.map ι.hom) _ hτ₁c))
      (LAdicSheaf.representationSheaf B Y v _ _) :=
    exists_inverseImage_representationSheaf_isogeny (ℓ := ℓ) B ι v _ hτ₁c
  exact (((s0.inverseImage f).inverseImage ι).trans (s1.inverseImage ι)).trans s2

/-- **Restriction of `ℱ_τ` along `Y ⟶ Z ⟶ X₀`, at an arbitrary base point `v` of `Y`.**  The sheaf
`ι⁻¹ f⁻¹ ℱ_τ` is isogenous to `ℱ_ρ` for a continuous `ρ : π₁(Y, v) → GL_r(ℚ_ℓ)` which takes values
in
the image of `τ` (a change of base point, then restriction twice). -/
theorem exists_inverseImage_inverseImage_representationSheaf_isogeny {r : ℕ}
    (f : Z ⟶ X₀) (ι : Y ⟶ Z) (x₀ : GeometricPoint X₀.1) (v : GeometricPoint Y.1)
    (τ : EtaleFundamentalGroup X₀.1 x₀ →* GL (Fin r) ℚ_[ℓ]) (hτ : Continuous τ) :
    ∃ (ρ : EtaleFundamentalGroup Y.1 v →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ),
      (∀ g, ∃ h, ρ g = τ h) ∧
      LAdicSheaf.Isogenous (ℓ := ℓ) B (LAdicSheaf.inverseImage (ℓ := ℓ) ι
        (LAdicSheaf.inverseImage (ℓ := ℓ) f
          (LAdicSheaf.representationSheaf B X₀ x₀ τ hτ)))
        (LAdicSheaf.representationSheaf B Y v ρ hρ) := by
  obtain ⟨ρ, hρ, t, h1, h2⟩ :=
    exists_inverseImage_inverseImage_representationSheaf_isogeny_basePoint (ℓ := ℓ) (B := B) f ι x₀
        v τ hτ
  exact ⟨ρ, hρ, fun g => ⟨_, h1 g⟩, h2⟩

end Chain

end Stacks.EtaleCohomology
