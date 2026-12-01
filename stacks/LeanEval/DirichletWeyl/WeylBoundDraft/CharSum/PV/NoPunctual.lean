module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekPunctualSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportDegreeZeroNoPunctual

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# PV-b: `H⁰_c(T', R¹π_! 𝓛) = 0` (no punctual sections; BLUEPRINT-CS-L1.md §5, leaf)

For a family `g : U ⟶ W` over a connected, non-proper curve `W` over `k` and an ℓ-adic sheaf `G` on `U`,
the rational group `H⁰_c(W_k̄, R^r g_! G)` vanishes as soon as the `H⁰_c` of the levels of the flat-model
tower `n ↦ R^r g_! G'_n` vanish:

* `isZero_geometricCompactlySupportedCohomology_higherDirectImageShriek` (the limit of the levels
  of `R^r g_! G` is zero, via `LAdicSheaf.isZero_compactSupportSheafCohomology_padicLevel_higherDirectImageShriek`);
* `subsingleton_rationalGeometricCompactlySupportedCohomology_higherDirectImageShriek` (rational form).

The remaining input `hT` (levels of the tower have no `H⁰_c`, from the lisse generic locus and
injectivity of the unit into `j_* j⁻¹`, fibres `𝔸¹ ∖ {0, 1, 1/r}`) is isolated as the sorried
`isZero_H0c_lowerShriekTower` — a separate task.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower Opposite AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {U W : B.Scheme} [IsNoetherian U.1] [IsNoetherian W.1] (g : U ⟶ W)
  (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
  {k : Type u} [Field k] [Fintype k] (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
  [QuasiCompact fW] [IsSeparated fW] (jW : CompactificationOf (Over.mk fW))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

variable [IsAlgClosure k kbar]

/-- The levels of the flat-model tower of `R^r g_! G` have no `H⁰_c` on the non-proper curve `W`,
given a dense connected open `i : V₀ ⟶ W_k̄` of the geometric curve over which every level (pulled
back to `W_k̄`) is locally constant (lisse locus, `Lisse.lean`) and the unit `T_n → i_* i⁻¹ T_n` is
injective (every stalk of `R^r g_!` injects into the generic one: fibres `𝔸¹ ∖ {0, 1, 1/r}` all have
`dim H¹_c = 2`/).  The hypotheses are stated over `k̄`, since geometric
connectedness of `W` and base change of the unit are not automatic over `k`.  Proof: bridge
`compactSupportSheafCohomology` to `H⁰` of `Rf_!` over `k̄`
(`compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup`) and apply
`Stacks.EtaleCohomology.isZero_homology_zero_derivedLowerShriek_of_mono_unit`. -/
theorem isZero_H0c_lowerShriekTower
    (hj : ¬ IsClosed (Set.range
      (compactificationFieldBaseChange fW jW kbar).immersion))
    (G : LAdicSheaf B U ℓ) (r : ℕ)
    (Q : ModuleCat.{u + 1} ℤ_[ℓ] → Prop) {V₀ : Scheme.{u}}
    (i : V₀ ⟶ pullback fW (Stacks.Frobenius.specAlgebraMap k kbar)) [IsOpenImmersion i]
    [ConnectedSpace V₀] (hd : Dense (Set.range i))
    (hlc : ∀ n, Stacks.ConstantSheaf.IsLocallyConstantWith ℤ_[ℓ] V₀.smallEtaleTopology Q
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] i).obj
        ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
          (pullback.fst fW (Stacks.Frobenius.specAlgebraMap k kbar))).obj
        (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n))))
    (hmono : ∀ n, Mono ((etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] i).unit.app
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
          (pullback.fst fW (Stacks.Frobenius.specAlgebraMap k kbar))).obj
        (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n))))
    (n : ℕ) :
    IsZero ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar 0).obj
      (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n)) := by
  have : IsSepClosed kbar := by have := IsAlgClosure.isAlgClosed k (K := kbar); infer_instance
  have : HasLimitsOfSize.{0, u} (ModuleCat.{u + 1} ℤ_[ℓ]) := ModuleCat.hasLimitsOfSize.{0, u, u + 1}
  have := Stacks.EtaleCohomology.isZero_homology_zero_derivedLowerShriek_of_mono_unit ℤ_[ℓ] Q kbar
    (pullback.snd fW (Stacks.Frobenius.specAlgebraMap k kbar))
    (compactificationFieldBaseChange fW jW kbar) hj i hd _ (hlc n) (hmono n)
  have hΓ := Functor.map_isZero (etaleModuleGlobalSections.{u, 0} ℤ_[ℓ] (Spec (.of kbar))) this
  have hG : HasSheafify (Spec (.of kbar)).smallEtaleTopology (ModuleCat.{u + 1} ℤ_[ℓ]) :=
    hasSheafifyEtale.{u, 0} (Spec (.of kbar)) ℤ_[ℓ]
  refine IsZero.of_iso ?_ (compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup ℤ_[ℓ]
    fW jW kbar _ 0)
  exact hΓ.of_iso ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso _ 0).app _)

/-- The limit `H⁰_c(W_k̄, R^r g_! G) = lim_n H⁰_c(W_k̄, (R^r g_! G)_n)` vanishes. -/
theorem isZero_geometricCompactlySupportedCohomology_higherDirectImageShriek [Finite k]
    (G : LAdicSheaf B U ℓ) (r : ℕ)
    (hT : ∀ n, IsZero ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar 0).obj
      (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n))) :
    IsZero (LAdicSheaf.geometricCompactlySupportedCohomology B W ℓ fW jW kbar
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r) 0) :=
  (IsZero.iff_id_eq_zero _).2 (limit.hom_ext fun n =>
    (LAdicSheaf.isZero_compactSupportSheafCohomology_padicLevel_higherDirectImageShriek B ℓ g jg
      fW jW kbar G r hT n.unop).eq_of_tgt _ _)

/-- **PV-b** (rational form): `H⁰_c(W_k̄, R^r g_! G ⊗ ℚ_ℓ) = 0`, given the generic-lisse /
injective-unit input for the levels of the tower on a dense connected open of `W_k̄`. -/
theorem subsingleton_rationalGeometricCompactlySupportedCohomology_higherDirectImageShriek
    [Finite k] (hj : ¬ IsClosed (Set.range
      (compactificationFieldBaseChange fW jW kbar).immersion))
    (G : LAdicSheaf B U ℓ) (r : ℕ)
    (Q : ModuleCat.{u + 1} ℤ_[ℓ] → Prop) {V₀ : Scheme.{u}}
    (i : V₀ ⟶ pullback fW (Stacks.Frobenius.specAlgebraMap k kbar)) [IsOpenImmersion i]
    [ConnectedSpace V₀] (hd : Dense (Set.range i))
    (hlc : ∀ n, Stacks.ConstantSheaf.IsLocallyConstantWith ℤ_[ℓ] V₀.smallEtaleTopology Q
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] i).obj
        ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
          (pullback.fst fW (Stacks.Frobenius.specAlgebraMap k kbar))).obj
        (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n))))
    (hmono : ∀ n, Mono ((etaleModuleInverseImageAdj.{u, 0} ℤ_[ℓ] i).unit.app
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ]
          (pullback.fst fW (Stacks.Frobenius.specAlgebraMap k kbar))).obj
        (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) n)))) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B W ℓ fW jW kbar
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r) 0) := by
  have h := isZero_geometricCompactlySupportedCohomology_higherDirectImageShriek B ℓ g jg fW jW kbar
    G r (fun n => isZero_H0c_lowerShriekTower B ℓ g jg fW jW kbar hj G r Q i hd hlc hmono n)
  exact ModuleCat.isZero_iff_subsingleton.1
    (Functor.map_isZero (ModuleCat.extendScalars.{0, 0, u + 1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])) h)

end DirichletWeylBound.CharSum.PV
