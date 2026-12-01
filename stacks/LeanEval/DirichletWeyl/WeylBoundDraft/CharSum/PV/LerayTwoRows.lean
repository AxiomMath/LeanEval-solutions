module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.LerayDegenerate
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLeray
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LerayFrobeniusComparisonDischarge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekPunctualSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportCompactificationIndependence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leray with a single nonvanishing row

If `R^r g_! G = 0` for all `r ≠ 1`, then `H^i_c(U_k̄, G ⊗ ℚ_ℓ) ≃ H^{i-1}_c(W_k̄, R^1 g_! G ⊗ ℚ_ℓ)`.
The proof goes through `LAdicSheaf.lerayGradedTowerIso` / `lerayCompactSupportTowerIso`.
-/

@[expose] public noncomputable section

open CategoryTheory Stacks.EtaleCohomology AlgebraicGeometry AlgebraicGeometry.SmallEtale

universe u

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {B : BigEtaleSite.{u}} {ℓ : ℕ} [Fact ℓ.Prime]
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
  [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
  [IsSeparated (B.inclusion.map g)] (jg : CompactificationOf (Over.mk (B.inclusion.map g)))
  {k : Type u} [Field k] [Fintype k] (fW : W.1 ⟶ Spec (.of k)) [LocallyOfFiniteType fW]
  [QuasiCompact fW] [IsSeparated fW] (jW : CompactificationOf (Over.mk fW))
  (jU : CompactificationOf (Over.mk (B.inclusion.map g ≫ fW)))
  (kbar : Type u) [Field kbar] [Algebra k kbar]

omit [Fintype k] in
/-- If `ℓ ^ N` kills every level of a tower of `ℤ_ℓ`-modules, its rational limit is trivial. -/
theorem subsingleton_rationalLim_of_smul_id_eq_zero (A : ℕᵒᵖ ⥤ ModuleCat.{u + 1} ℤ_[ℓ]) (N : ℕ)
    (hA : ∀ m, ((ℓ ^ N : ℤ_[ℓ])) • 𝟙 (A.obj m) = 0) :
    Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj A) := by
  have hlim : ((ℓ ^ N : ℤ_[ℓ])) • 𝟙 (Limits.lim.obj A) = 0 := by
    apply Limits.limit.hom_ext
    intro m
    rw [Linear.smul_comp, Category.id_comp, Limits.zero_comp, ← Category.comp_id (Limits.limit.π A m),
      ← Linear.comp_smul]
    have := hA m
    rw [this, Limits.comp_zero]
  have hx : ∀ x : (Limits.lim.obj A : ModuleCat.{u + 1} ℤ_[ℓ]), ((ℓ ^ N : ℤ_[ℓ])) • x = 0 := by
    intro x
    have := congrArg (fun φ => φ.hom x) hlim
    simp only [ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_zero, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply] at this
    exact this
  have hne : ((ℓ : ℚ_[ℓ]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)
  change Subsingleton (TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Limits.lim.obj A : ModuleCat.{u + 1} ℤ_[ℓ]))
  refine ⟨fun a b => ?_⟩
  suffices ∀ t : TensorProduct ℤ_[ℓ] ℚ_[ℓ] (Limits.lim.obj A : ModuleCat.{u + 1} ℤ_[ℓ]), t = 0 by
    rw [this a, this b]
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul q x =>
    have : q ⊗ₜ[ℤ_[ℓ]] x = (q / (ℓ : ℚ_[ℓ]) ^ N) ⊗ₜ[ℤ_[ℓ]] (((ℓ ^ N : ℤ_[ℓ])) • x) := by
      rw [← TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def]
      simp only [map_pow, eq_natCast]
      exact (mul_div_cancel₀ q hne).symm
    rw [this, hx, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

omit [Fintype k] in
/-- `Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` does not depend (up to linear equivalence) on the compactification. -/
theorem LAdicSheaf.nonempty_rationalGeometric_equiv_of_compactification
    {X : B.Scheme} [IsNoetherian X.1] {k' : Type u} [Field k'] [Fintype k']
    (f : X.1 ⟶ Spec (.of k')) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j₁ j₂ : CompactificationOf (Over.mk f)) (kbar' : Type u) [Field kbar'] [Algebra k' kbar']
    (F : LAdicSheaf B X ℓ) (i : ℤ) :
    Nonempty (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₁ kbar' F i ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j₂ kbar' F i) :=
  ⟨((LAdicSheaf.rationalGeometricCompactlySupportedCohomologyHomIso B ℓ f
      (IsCofiltered.minToLeft j₁ j₂) kbar' F i).symm ≪≫
    LAdicSheaf.rationalGeometricCompactlySupportedCohomologyHomIso B ℓ f
      (IsCofiltered.minToRight j₁ j₂) kbar' F i).toLinearEquiv⟩

/-- **Leray with one row** : if `R^r g_! G = 0` for `r ≠ 1`, then
`H^i_c(U_k̄, G) ≃ H^{i-1}_c(W_k̄, R^1 g_! G)` (rational coefficients).  Here `k̄` is an algebraic
closure of the finite field `k` of characteristic `p ≠ ℓ`. -/
theorem LAdicSheaf.nonempty_rational_leray_one_row_of_torsion {p q : ℕ} [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q) [IsAlgClosure k kbar] (hℓ : ℓ ≠ p) (G : LAdicSheaf B U ℓ)
    (h : ∀ r : ℕ, r ≠ 1 → ∃ N : ℕ, ∀ m : ℕᵒᵖ, ((ℓ ^ N : ℤ_[ℓ])) •
      𝟙 ((LAdicSheaf.padicTower B W ℓ (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r)).obj m) = 0)
    (i : ℤ) :
    Nonempty (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ
        (B.inclusion.map g ≫ fW) jU kbar G i ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B W ℓ fW jW kbar
        (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 1) (i - 1)) := by
  classical
  have hT : LowerShriekConstructibilityInput B := lowerShriekConstructibilityInput B
  have hfinT := LAdicSheaf.torsionCompactSupportFinitenessInput B ℓ k kbar p q hcard hℓ W fW jW
  obtain ⟨jU', C, ψ, φ, -⟩ :=
    LAdicSheaf.lerayFrobeniusComparison B ℓ g jg fW jW kbar p q hcard
  have hcond : ∀ r : ℕ, LAdicSheaf.HigherDirectImageShriekCondition B ℓ g jg G r := fun r =>
    LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput B ℓ g jg hT G r
  have hsub : ∀ (r : ℕ) (a : ℤ), r ≠ 1 → Subsingleton ((rationalLim.{u + 1} (ℓ := ℓ)).obj
      (LAdicSheaf.lowerShriekTower B ℓ g jg G r ⋙
        compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a)) := by
    intro r a hr
    obtain ⟨N, hN⟩ := h r hr
    have hadd := Stacks.EtaleCohomology.compactSupportSheafCohomology_additive ℤ_[ℓ] fW jW kbar a
    have hpz : (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_additive _
    have hlin := Stacks.EtaleCohomology.compactSupportSheafCohomology_linear ℤ_[ℓ] fW jW kbar a
    have hz : ∀ m : ℕᵒᵖ, ((ℓ ^ N : ℤ_[ℓ])) • 𝟙 ((LAdicSheaf.padicTower B W ℓ
        (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r) ⋙
          compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).obj m) = 0 := fun m => by
      have := (Functor.linear_iff (R := ℤ_[ℓ]) _).mp hlin
        ((LAdicSheaf.padicTower B W ℓ (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r)).obj m)
        ((ℓ ^ N : ℤ_[ℓ]))
      have h0 := congrArg (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).map
        (hN m)
      rw [Functor.map_zero] at h0
      have h1 : (compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).map
          (((ℓ ^ N : ℤ_[ℓ])) • 𝟙 ((LAdicSheaf.padicTower B W ℓ
            (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r)).obj m)) =
          ((ℓ ^ N : ℤ_[ℓ])) • 𝟙 ((compactSupportSheafCohomology ℤ_[ℓ] fW jW kbar a).obj
            ((LAdicSheaf.padicTower B W ℓ
              (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r)).obj m)) := by
        rw [this]
      exact h1.symm.trans h0
    have := subsingleton_rationalLim_of_smul_id_eq_zero (ℓ := ℓ) _ N hz
    exact (LAdicSheaf.higherDirectImageShriekCohomologyIso B ℓ g jg fW jW kbar G r (hcond r)
      a).toLinearEquiv.symm.toEquiv.subsingleton
  obtain ⟨e⟩ := LAdicSheaf.nonempty_rationalLim_leray_degenerate g jg fW jW kbar hT hfinT jU' C ψ φ
    G (fun a => hsub 0 _ (by norm_num)) (fun r a hr => hsub r _ (by omega)) i
  obtain ⟨e₀⟩ := LAdicSheaf.nonempty_rationalGeometric_equiv_of_compactification (B := B) (ℓ := ℓ)
    (B.inclusion.map g ≫ fW) jU jU' kbar G i
  let e₁ := (LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B U ℓ
    (B.inclusion.map g ≫ fW) jU' kbar (LAdicSheaf.toTorsionFreeModel G (LAdicSheaf.torsionBound G))
    (LAdicSheaf.fromTorsionFreeModel G (LAdicSheaf.torsionBound G)) (LAdicSheaf.torsionBound G)
    (LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel G (LAdicSheaf.torsionBound G))
    (LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel G (LAdicSheaf.torsionBound G))
    i).toLinearEquiv
  let e₂ := ((rationalLim.{u + 1} (ℓ := ℓ)).mapIso
    (LAdicSheaf.padicTowerCohomologyIso B U ℓ (B.inclusion.map g ≫ fW) jU' kbar
      (LAdicSheaf.flatModel B ℓ G) i)).toLinearEquiv.symm
  let e₃ := ((rationalLim.{u + 1} (ℓ := ℓ)).mapIso
    (LAdicSheaf.padicTowerCohomologyIso B W ℓ fW jW kbar
      (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 1) (-1 + i))).toLinearEquiv
  let e₄ := (LAdicSheaf.higherDirectImageShriekCohomologyIso B ℓ g jg fW jW kbar G 1 (hcond 1)
    (-1 + i)).toLinearEquiv.symm
  rw [show i - 1 = -1 + i by ring]
  exact ⟨e₀.trans (e₁.trans (e₂.trans (e.trans (e₄.trans e₃))))⟩

/-- **Leray with one row** (old version): `R^r g_! G = 0` for `r ≠ 1`. -/
theorem LAdicSheaf.nonempty_rational_leray_one_row {p q : ℕ} [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q) [IsAlgClosure k kbar] (hℓ : ℓ ≠ p) (G : LAdicSheaf B U ℓ)
    (h : ∀ r : ℕ, r ≠ 1 → Limits.IsZero (LAdicSheaf.higherDirectImageShriek B ℓ g jg G r))
    (i : ℤ) :
    Nonempty (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ
        (B.inclusion.map g ≫ fW) jU kbar G i ≃ₗ[ℚ_[ℓ]]
      LAdicSheaf.rationalGeometricCompactlySupportedCohomology B W ℓ fW jW kbar
        (LAdicSheaf.higherDirectImageShriek B ℓ g jg G 1) (i - 1)) :=
  LAdicSheaf.nonempty_rational_leray_one_row_of_torsion g jg fW jW jU kbar hcard hℓ G
    (fun r hr => ⟨0, fun m => by
      have h0 := Stacks.CategoryTheory.isZero_equivalence_functor_obj
        (SmallEtale.sheafEquiv B W.1 W.2 (ModuleCat.{u + 1} ℤ_[ℓ]))
        (LAdicSheaf.isZero_padicLevel_of_isZero B ℓ (h r hr) m.unop)
      have e := h0.eq_of_src (𝟙 _) 0
      rw [pow_zero, one_smul]
      exact e⟩) i

end DirichletWeylBound.CharSum.Sheaf
