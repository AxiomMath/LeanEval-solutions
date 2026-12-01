module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationFlatModelLevelZero
public import StacksFrontier.NumberTheory.Drinfeld.LFunctionVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Level reduction for the rational vanishing of `H^i_c(X_k̄, 𝓕_ρ)`

For the lisse `ℓ`-adic sheaf `𝓕_ρ = LAdicSheaf.representationSheaf` of a continuous
`ρ : π₁(X, x) → GL_r(ℚ_ℓ)`, the levels are flat, so vanishing of `H^i_c(X_k̄, -)` on the bottom
level
(the lisse sheaf of `(ℤ/ℓ)^r`, with `π₁` acting through the integral model of `ρ` modulo `ℓ`)
gives vanishing on all levels (`LAdicSheaf.isZero_compactSupportSheafCohomology_padicTower`),
hence rational vanishing.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
    CategoryTheory.LAdicTower Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale
  Stacks.ConstantSheaf Stacks.GroupCohomology

namespace DirichletWeylBound.CharSum.PV

/-- **Level reduction.**  `H^i_c(X_k̄, 𝓕_ρ) ⊗ ℚ_ℓ = 0` as soon as `H^i_c(X_k̄, -)` vanishes on the
bottom level of `𝓕_ρ`, i.e. on the lisse sheaf of `(ℤ/ℓ)^r` (restricted to `ℤ_ℓ`-modules). -/
theorem subsingleton_rationalGeometricCompactlySupportedCohomology_of_levelZero
    (B : BigEtaleSite.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    (X : B.Scheme) [IsNoetherian X.1] [ConnectedSpace X.1]
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f))
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ)
    (h0 : CategoryTheory.Limits.IsZero ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      ((etaleModuleRestrictScalars (PadicInt.toZModPow (0 + 1)) X.1).obj
        ((lisseEtaleSheaf B X x (ZMod (ℓ ^ (0 + 1)))).obj
          (levelModule.{1, 1} (integralModel ρ hρ) (continuous_integralModel ρ hρ) (0 + 1)))))) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) i) := by
  letI F := LAdicSheaf.representationSheaf B X x ρ hρ
  have hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n) := fun n =>
    powExact_etaleLevel_representationLAdicSheaf B X x _ _ n
  let e0 : towerObj (LAdicSheaf.padicTower B X ℓ F) 0 ≅
      (etaleModuleRestrictScalars (PadicInt.toZModPow (0 + 1)) X.1).obj
        ((lisseEtaleSheaf B X x (ZMod (ℓ ^ (0 + 1)))).obj
          (levelModule.{1, 1} (integralModel ρ hρ) (continuous_integralModel ρ hρ) (0 + 1))) :=
    (((sheafEquivRestrictScalarsIso B X.1 X.property (PadicInt.toZModPow (0 + 1))).app
      (F.level 0)).symm :
      towerObj (LAdicSheaf.padicTower B X ℓ F) 0 ≅
        (etaleModuleRestrictScalars (PadicInt.toZModPow (0 + 1)) X.1).obj
          (LAdicSheaf.etaleLevel B X ℓ F 0)) ≪≫
    (etaleModuleRestrictScalars (PadicInt.toZModPow (0 + 1)) X.1).mapIso
      ((SmallEtale.sheafEquiv B X.1 X.property
          (ModuleCat.{1} (ZMod (ℓ ^ (0 + 1))))).functor.mapIso
        (eqToIso (lisseSheaf_obj_levelModule B X x _ _ (0 + 1)).symm))
  have h0' : IsZero ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      (towerObj (LAdicSheaf.padicTower B X ℓ F) 0)) :=
    h0.of_iso ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).mapIso e0)
  refine Stacks.Drinfeld.subsingleton_rationalGeometricCompactlySupportedCohomology_of_pow_smul
    B X ℓ f j kbar F i 0 fun n y => ?_
  have hz : IsZero ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      (towerObj (LAdicSheaf.padicTower B X ℓ F) n)) :=
    by
      apply LAdicSheaf.isZero_compactSupportSheafCohomology_padicTower B X ℓ
      · exact hF
      · exact h0'
  have : Subsingleton ((geometricCompactSupportPadicCohomology B X ℓ f j kbar i).obj
      (LAdicSheaf.padicLevel B X ℓ F n)) := ModuleCat.subsingleton_of_isZero hz
  exact Subsingleton.elim _ _

end DirichletWeylBound.CharSum.PV
