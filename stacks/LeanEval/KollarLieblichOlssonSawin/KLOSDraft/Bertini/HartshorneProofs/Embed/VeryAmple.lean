module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.ChartImmersionFinish.Consequences

set_option maxSynthPendingDepth 3

/-!
# A power of an ample sheaf on a proper `K`-scheme is very ample (closed immersion form)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.AmpleProjectiveImmersion
  CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Hartshorne.Embed

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- **Some power of an ample invertible sheaf on a proper `K`-scheme is `𝒪(1)` pulled back along a
closed immersion into `ℙⁿ_K`, over `K`** (Stacks 01VS, 01W6). -/
theorem exists_closedImmersion_projectiveSpace_pow {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] {L : Y.Modules} [IsInvertibleModule Y L]
    (hL : Scheme.Modules.IsAmple Y L) :
    ∃ (e : ℕ) (n : ℕ) (i : Y ⟶ projectiveSpaceOver n (Spec (.of K))),
      1 ≤ e ∧ IsClosedImmersion i ∧
      i ≫ pullback.fst (terminal.from (Spec (.of K)))
        (terminal.from (projectiveSpaceAtUniverse.{u} n)) = g ∧
      Nonempty (tensorPowModule Y L (e : ℤ) ≅
        (Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n (Spec (.of K)))) := by
  have hLs : Stacks.Ample.IsAmple Y L :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple Y L).mp hL
  obtain ⟨N, n, i, hN, himm, hover, ⟨ψ⟩⟩ :=
    Stacks.ChartImmersionFinish.exists_immersion_projectiveSpaceOver_single_of_isAmple g L hLs
  have : IsProper (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) :=
    isProper_projectiveSpaceOver n _
  have hover' : i ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)) = g := hover
  have : UniversallyClosed (i ≫ (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K))) := by
    rw [hover']; infer_instance
  have : UniversallyClosed i :=
    UniversallyClosed.of_comp_of_isSeparated i (projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K))
  have : IsClosedImmersion i :=
    IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range
  refine ⟨N.toNat, n, i, by omega, inferInstance, hover, ⟨?_⟩⟩
  have hN' : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
  rw [hN']
  exact ψ

end Monoidal

end KLOS.Bertini.Hartshorne.Embed

end
