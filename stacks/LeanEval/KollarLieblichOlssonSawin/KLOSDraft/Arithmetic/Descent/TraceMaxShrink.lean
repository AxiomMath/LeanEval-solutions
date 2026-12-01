module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrinkAAGeo

set_option maxSynthPendingDepth 3

/-!
# `exists_chow_trace'`: the maximal Chow trace after shrinking the base

Plan (see `blueprint/B-AV-chowtrace.md`): for `f ≠ 0` let `m_f` be a maximal constant pair over
`U_f` (`exists_chow_trace`) and `d(f)` its dimension; `d` is uniformly bounded; choose `f₀` with
`d(f₀)` maximal.  For `g ∈ A_{f₀}` a pair over `(A_{f₀})_g ≅ A_{f₀ g''}` factors through the
restriction of `m_{f₀}` because `res m_{f₀} ⪯ m_{f₀ g''}` and the dimensions agree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

section Basic

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem isDomain_away [IsDomain R] {g : R} (hg : g ≠ 0) : IsDomain (Localization.Away g) :=
  IsLocalization.isDomain_localization (M := Submonoid.powers g)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

theorem injective_algebraMap_away [IsDomain R] {g : R} (hg : g ≠ 0) :
    Function.Injective (algebraMap R (Localization.Away g)) :=
  IsLocalization.injective (Localization.Away g) (powers_le_nonZeroDivisors_of_noZeroDivisors hg)

instance isIntegral_overMk_specStruct [IsDomain R] :
    IsIntegral (Over.mk (specStruct k R)).left :=
  inferInstanceAs (IsIntegral (Spec (CommRingCat.of R)))

instance locallyOfFiniteType_overMk_specStruct [Algebra.FiniteType k R] :
    LocallyOfFiniteType (Over.mk (specStruct k R)).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.mpr ‹_›)

/-- The restriction `𝒥|_{U_g}` of an abelian scheme to a basic open is an abelian scheme. -/
theorem isAbelianScheme_Jloc [IsDomain R] (g : R) (J : Over (Spec (CommRingCat.of R))) [GrpObj J]
    [IsCommMonObj J] [IsAbelianScheme J] : IsAbelianScheme (Jloc g J) :=
  isAbelianScheme_pullback (locMap g) J

/-- `Jloc g J` is literally the base change along `R → R_g`. -/
def locBaseData (g : R) (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    BaseData (IsScalarTower.toAlgHom k R (Localization.Away g)) J (Jloc g J) :=
  ⟨Iso.refl _, (inferInstance : IsMonHom (𝟙 (Jloc g J)))⟩

end Basic

section AwayAway

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]

/-- Iterated localisation: a basic open of `U_g` is a basic open of `U`, compatibly with `𝒥`.
For `g ≠ 0` in `R` and `0 ≠ g' ∈ R_g` there are `g'' ∈ R` and a `k`-algebra isomorphism
`ε : R_{g g''} ≃ (R_g)_{g'}` compatible with the maps from `R`, with the induced identifications of
the restrictions of `𝒥` (both directions) and `ρ₁₃ : R_g → R_{g g''}`, compatible with `R`,
`Jloc (g g'') J ≅ ρ₁₃^* Jloc g J`. -/
theorem away_away (g : R) (hg : g ≠ 0) (g' : Localization.Away g) (hg' : g' ≠ 0)
    (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    ∃ (g'' : R) (hg'' : g'' ≠ 0) (ε : Localization.Away (g * g'') ≃ₐ[k] Localization.Away g')
      (ρ₁₃ : Localization.Away g →ₐ[k] Localization.Away (g * g''))
      (D₃₂ : BaseData ε.toAlgHom (Jloc (g * g'') J) (Jloc g' (Jloc g J)))
      (D₁₃ : BaseData ρ₁₃ (Jloc g J) (Jloc (g * g'') J)),
      ε.toAlgHom.comp ρ₁₃ = IsScalarTower.toAlgHom k (Localization.Away g) (Localization.Away g') ∧
      (locBaseData (k := k) g' (Jloc g J)).proj = D₃₂.proj ≫ D₁₃.proj := by
  obtain ⟨r, hr, ε, ρ, hε, hρ, hcomp⟩ := away_away_ring (k := k) g g' hg'
  have hε' : ∀ x : R, ε (algebraMap R _ x) =
      algebraMap (Localization.Away g) (Localization.Away g') (algebraMap R _ x) := fun x =>
    (hε x).trans (IsScalarTower.algebraMap_apply R (Localization.Away g) (Localization.Away g') x)
  refine ⟨r, hr, ε, ρ, baseData32 g g' (g * r) ε hε' J, baseData13 g (g * r) ρ hρ J, hcomp, ?_⟩
  rw [baseData32_proj, baseData13_proj, BaseData.proj]
  simp only [locBaseData, Iso.refl_hom, Over.id_left, Category.id_comp]
  exact (lift32_lift13 g g' (g * r) ε ρ hε' hρ hcomp J).symm

end AwayAway

section Bound

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]

/-- `locMap f` sends the generic point to the generic point. -/
theorem locMap_genericPoint (f : R) (hf : f ≠ 0) [IsDomain (Localization.Away f)] :
    (locMap f) (genericPoint (Spec (CommRingCat.of (Localization.Away f)))) =
      genericPoint (Spec (CommRingCat.of R)) := by
  have h1 := (genericPoint_spec (Spec (CommRingCat.of (Localization.Away f)))).image
    (locMap f).continuous
  have hd : IsDominant (locMap f) := isDominant_loc f hf
  have h2 : closure ((locMap f) '' Set.univ) = Set.univ := by
    rw [Set.image_univ]; exact hd.denseRange.closure_eq
  rw [h2] at h1
  exact h1.eq (genericPoint_spec _)

section FibreDim

variable {S T : Scheme.{u}} (g : T ⟶ S) (J : Over S) [GrpObj J] [IsAbelianScheme J]

/-- The dimension of the fibre of a base change at `y` is the dimension of the fibre at `g y`. -/
theorem dim_fibre_pullback (y : T) :
    Stacks.Groupoids.abelianVarietyDimension
        ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J)) =
      Stacks.Groupoids.abelianVarietyDimension
        ((Over.pullback (S.fromSpecResidueField (g y))).obj J) := by
  obtain ⟨e⟩ := fibre_pullback_iso g J y
  letI i1 := pullbackGrp g J
  letI i2 := pullbackGrp (T.fromSpecResidueField y) ((Over.pullback g).obj J)
  letI i3 := pullbackGrp (S.fromSpecResidueField (g y)) J
  letI i4 := pullbackGrp (Spec.map (g.residueFieldMap y)) ((Over.pullback (S.fromSpecResidueField (g y))).obj J)
  letI : Algebra (S.residueField (g y)) (T.residueField y) :=
    (g.residueFieldMap y).hom.toAlgebra
  haveI h1 : IsAbelianVariety (S.residueField (g y))
      ((Over.pullback (S.fromSpecResidueField (g y))).obj J) :=
    IsAbelianScheme.fibre_isAbelianVariety (G := J) (g y)
  refine (@dim_of_iso _ _ _ _ i2 i4 e).trans ?_
  have h := KLOS.AV.abelianVarietyDimension_pullback (k := S.residueField (g y)) (K := T.residueField y)
    ((Over.pullback (S.fromSpecResidueField (g y))).obj J)
  have hs : Spec.map (CommRingCat.ofHom (algebraMap (S.residueField (g y)) (T.residueField y))) =
      Spec.map (g.residueFieldMap y) := rfl
  rw [hs] at h
  exact h

end FibreDim

theorem dim_genFib_loc (f : R) (hf : f ≠ 0) (J : Over (Spec (CommRingCat.of R))) [GrpObj J]
    [IsCommMonObj J] [IsAbelianScheme J] :
    haveI : IsDomain (Localization.Away f) := isDomain_away hf
    haveI : IsIntegral (Over.mk (specStruct k (Localization.Away f))).left := inferInstance
    haveI : IsIntegral (Over.mk (specStruct k R)).left := inferInstance
    letI := Jloc.grp f J
    Stacks.Groupoids.abelianVarietyDimension
        (genFib (Over.mk (specStruct k (Localization.Away f))) (Jloc f J)) =
      Stacks.Groupoids.abelianVarietyDimension (genFib (Over.mk (specStruct k R)) J) := by
  haveI : IsDomain (Localization.Away f) := isDomain_away hf
  have h := dim_fibre_pullback (locMap f) J
    (genericPoint (Spec (CommRingCat.of (Localization.Away f))))
  have hy := locMap_genericPoint f hf
  rw [hy] at h
  exact h

/-- **Uniform dimension bound** for constant pairs over all basic opens: the dimension of the
abelian variety `B` of a constant pair over `U_f` is at most the dimension of the generic fibre of
`𝒥` (generic fibres of `Jloc f J` and `J` agree: `abelianVarietyDimension_pullback`). -/
theorem dim_bound_uniform [IsAlgClosed k] [CharZero k] (J : Over (Spec (CommRingCat.of R)))
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    ∃ N : ℕ, ∀ (f : R) (_ : f ≠ 0), letI := Jloc.grp f J;
      ∀ (p : CPair (Over.mk (specStruct k (Localization.Away f))) (Jloc f J)),
      Stacks.Groupoids.abelianVarietyDimension p.B ≤ N := by
  haveI : IsIntegral (Over.mk (specStruct k R)).left := inferInstance
  refine ⟨Stacks.Groupoids.abelianVarietyDimension
    (genFib (Over.mk (specStruct k R)) J), fun f hf p => ?_⟩
  letI := Jloc.grp f J
  haveI : IsDomain (Localization.Away f) := isDomain_away hf
  haveI : IsIntegral (Over.mk (specStruct k (Localization.Away f))).left := inferInstance
  haveI : IsAbelianScheme (Jloc f J) := isAbelianScheme_Jloc f J
  exact (exists_dim_bound (U := Over.mk (specStruct k (Localization.Away f))) (Jloc f J)
    p.B p.τ p.isConst).trans (dim_genFib_loc f hf J).le

end Bound

end KLOS.Descent

end
