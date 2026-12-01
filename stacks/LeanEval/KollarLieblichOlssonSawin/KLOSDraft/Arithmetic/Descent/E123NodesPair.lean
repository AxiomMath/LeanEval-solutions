module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesPairKer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123PairFG
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrict

set_option maxSynthPendingDepth 3

/-!
# `lang_neron_model_pair_finker`: Lang–Néron for the generic fibre, finite-kernel form (sorried)

**Import cycle warning.**  The route below needs `lang_neron_hfg_curve` (`LangNeronCurve.lean`),
which imports `GlueAbstract → TraceBridge → Nodes → Neron.Main → MordellWeil.Main →
MordellWeil.Nodes → E123MW → E123Main → E123Nodes → E123NodesAux`.  So this file cannot import it
until that cycle is broken (e.g. `TraceBridge` should not import `Descent.Nodes`, or the pair
statement is proved in a file downstream and fed in as a hypothesis/`Nonempty`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

section Gen

variable {Fb K' R : Type u} [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
  [Algebra Fb K'] [IsScalarTower Fb R K']

/-- `gresτ` of a homomorphism is a homomorphism (restated with the `baseChangeFun` instances). -/
theorem gresτ_isMonHom' {B : Over (Spec (CommRingCat.of Fb))} [GrpObj B]
    {J₁ : Over (Spec (CommRingCat.of R))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of K'))} [GrpObj J₂]
    (e : J₂ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)
    [IsMonHom e.hom] (τ₀ : (baseChangeFun Fb R).obj B ⟶ J₁) [IsMonHom τ₀]
    (τ : (baseChangeFun Fb K').obj B ⟶ J₂)
    (hτ : τ = gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R)
      (specStruct Fb K') (specK_comp Fb K' R) e τ₀) : IsMonHom τ := by
  subst hτ
  open scoped CategoryTheory.Obj in
  haveI : IsMonHom (show (Over.pullback (specStruct Fb R)).obj B ⟶ J₁ from τ₀) := ‹_›
  open scoped CategoryTheory.Obj in
  haveI : IsMonHom e.hom := ‹_›
  open scoped CategoryTheory.Obj in
  exact gresτ_isMonHom _ _ _ _ e τ₀

end Gen

/-- **Lang–Néron for the generic fibre of an abelian scheme over a smooth curve, finite-kernel
form.**  Same as `lang_neron_model_pair` with "`trF τ` injective" replaced by "`ker trF τ`
finite".  Route:
1. `exists_chow_trace'` gives `f₀ ≠ 0` and a maximal pair `(B₀, τ₀)` over `Abar_{f₀}` (smooth domain,
   `KrullDimLE 1`, fraction field `K'`).
2. `lang_neron_hfg_curve` over `Abar_{f₀}`: `J(Abar_{f₀}) = τ₀B₀(Fb)·⟨G⟩`.
3. `fg_quotient_gresτ`: sections ↔ `K'`-points, so `J_{K'}(K')/trF τ` is finitely generated.
4. `finite_ker_gresτ`: `FiniteGenericKernel τ₀` ⟹ `ker (trF τ)` finite. -/
theorem lang_neron_model_pair_finker (Fb K' : Type u) [Field Fb] [Field K'] [CharZero Fb]
    [IsAlgClosed Fb] [Algebra Fb K'] (Abar : Type u) [CommRing Abar] [IsDomain Abar]
    [Algebra Fb Abar] [Algebra.Smooth Fb Abar] [Algebra Abar K'] [IsScalarTower Fb Abar K']
    [IsFractionRing Abar K'] [Ring.KrullDimLE 1 Abar]
    (J : Over (Spec (CommRingCat.of Abar))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] :
    ∃ (B : Over (Spec (CommRingCat.of Fb))) (_ : GrpObj B) (_ : IsCommMonObj B)
      (_ : IsAbelianVariety Fb B)
      (τ : (baseChangeFun Fb K').obj B ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J)
      (_ : IsMonHom τ),
      Finite (trF τ).ker ∧ AddGroup.FG (Pts _ K' ⧸ (trF τ).range) := by
  classical
  obtain ⟨f₀, hf₀, B, gB, τ₀, hτ⟩ := exists_chow_trace' (k := Fb) J
  have hS1 : Submonoid.powers f₀ ≤ nonZeroDivisors Abar :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf₀
  have hsK : IsUnit (algebraMap Abar K' f₀) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective Abar K')).2 hf₀)
  haveI : IsDomain (Localization.Away f₀) := IsLocalization.isDomain_localization hS1
  letI : Algebra (Localization.Away f₀) K' := (IsLocalization.Away.lift f₀ hsK).toAlgebra
  haveI : IsScalarTower Abar (Localization.Away f₀) K' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  haveI : IsScalarTower Fb (Localization.Away f₀) K' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply Fb Abar K',
      IsScalarTower.algebraMap_apply Abar (Localization.Away f₀) K',
      ← IsScalarTower.algebraMap_apply Fb Abar (Localization.Away f₀)]
  haveI : IsFractionRing (Localization.Away f₀) K' :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers f₀) _ _ hS1
  haveI : Algebra.Etale Abar (Localization.Away f₀) := Algebra.Etale.of_isLocalizationAway f₀
  haveI : Algebra.Smooth Fb (Localization.Away f₀) :=
    Algebra.Smooth.comp Fb Abar (Localization.Away f₀)
  haveI : Ring.KrullDimLE 1 (Localization.Away f₀) := krullDimLE_one_away f₀
  letI := Jloc.grp f₀ J
  haveI : IsCommMonObj (Jloc f₀ J) := Functor.isCommMonObj_obj (F := Over.pullback (locMap f₀)) (M := J)
  haveI := isAbelianScheme_Jloc f₀ J
  haveI : AlgebraicGeometry.IsAbelianVariety Fb B := hτ.isConstantPair.abelianVariety
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  haveI : IsMonHom τ₀ := hτ.isConstantPair.isMonHom
  obtain ⟨G, hG⟩ := lang_neron_hfg_curve (k := Fb) (A := Localization.Away f₀) (Jloc f₀ J) B τ₀ hτ
  have hfs : Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) K')) ≫ locMap f₀ =
      Spec.map (CommRingCat.ofHom (algebraMap Abar K')) := by
    unfold locMap
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [IsScalarTower.algebraMap_apply Abar (Localization.Away f₀) K']
  let e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) K')))).obj
        (Jloc f₀ J) :=
    (natIsoGen (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f₀) K')))
      (locMap f₀) _ hfs).app J
  haveI : IsMonHom e.hom := by
    open scoped CategoryTheory.Obj in
    exact natIsoGen_isMonHom _ _ _ hfs J
  haveI : IsCommMonObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap Abar K')))).obj J) :=
    inferInstance
  have hmon := gresτ_isMonHom' e τ₀ _ (rfl : _ = gresτ _ _ _ (specK_comp Fb K' (Localization.Away f₀)) e τ₀)
  exact ⟨B, gB, inferInstance, inferInstance,
    gresτ _ _ _ (specK_comp Fb K' (Localization.Away f₀)) e τ₀, hmon,
    finite_ker_gresτ e τ₀ _ rfl hτ.isConstantPair.finiteGenericKernel,
    fg_quotient_gresτ e τ₀ ⟨G, hG⟩ _ rfl⟩

end KLOS.Descent.E123

end
