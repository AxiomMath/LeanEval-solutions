module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.LevelReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.GeometricVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseEtaleSheafMonodromy

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Vanishing of `H^i_c(X_k̄, 𝓛)` below the middle degree for smooth affine `X`

**General theorem** (Poincaré duality + Artin vanishing): for `X` smooth of relative dimension `d`,
affine, integral, Noetherian, separated of finite type over a finite field `k` of characteristic
`p ≠ ℓ`, and `𝓛 = 𝓕_ρ` the lisse `ℓ`-adic sheaf of a continuous `ρ : π₁(X, x) → GL_r(ℚ_ℓ)`,
`H^i_c(X_k̄, 𝓛) ⊗ ℚ = 0` for `i < d`.

Proof route (each step a sorried leaf, tasks posted under):
1. level reduction: rational vanishing ⇐ vanishing at level `0` of the flat model
   (`LAdicSheaf.isZero_compactSupportSheafCohomology_padicTower`, pattern of
   `laumonFamilyFlatLevelVanishingInput'_of_levelZero'`);
2. Ext bridge `H^i_c = Ext^i_{X̄}(Λ, j_!F)`;
3. duality `Ext^i(Λ, j_!F) ≅ Hom(Ext^{2d-i}(j_!F, j_!Λ), Λ)` (`lisseDualityOfUnitInput`);
4. `Ext^{2d-i}_{X̄}(j_!F, j_!Λ) ≅ Ext^{2d-i}_{X'}(F, Λ)`;
5. Artin vanishing `Ext^q_{X'_k̄}(F, Λ) = 0` for `q > d`, `X` affine.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale

namespace DirichletWeylBound.CharSum.PV

/-- Shortcut for the instance search `IrreducibleSpace → ConnectedSpace` on `X.1`. -/
local instance (priority := 10000) connectedSpace_of_irreducibleSpace_scheme
    (Y : Type*) [TopologicalSpace Y] [IrreducibleSpace Y] : ConnectedSpace Y :=
  IrreducibleSpace.connectedSpace Y

/-- **Artin vanishing on the bottom level** (leaf): the level-zero (mod `ℓ`) lisse sheaf of the
integral model of `ρ` has `H^i_c(X_k̄, -) = 0` for `i < d`, `X` smooth affine of dimension `d`.
Proof: Poincaré duality + Artin vanishing with `ℤ/ℓ`-coefficients (steps 2–5 of the module doc). -/
theorem isZero_levelZero_of_lt_dim_affine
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
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    [IsAffine X.1] [IrreducibleSpace X.1]
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ) (hi : i < d)
    [IsNoetherian X.1] :
    CategoryTheory.Limits.IsZero ((compactSupportSheafCohomology ℤ_[ℓ] f j kbar i).obj
      ((etaleModuleRestrictScalars (PadicInt.toZModPow (0 + 1)) X.1).obj
        ((Stacks.EtaleCohomology.lisseEtaleSheaf B X x (ZMod (ℓ ^ (0 + 1)))).obj
          (Stacks.EtaleCohomology.levelModule.{1, 1} (Stacks.EtaleCohomology.integralModel ρ hρ)
            (Stacks.EtaleCohomology.continuous_integralModel ρ hρ) (0 + 1))))) := by
  have hAC : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hchar : CharP kbar p := charP_of_injective_algebraMap (algebraMap k kbar).injective p
  have hunit : IsUnit (ℓ : kbar) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff kbar p]
    intro h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 h).symm
  have : NeZero (ℓ ^ (0 + 1)) := ⟨by simp [(Fact.out : ℓ.Prime).ne_zero]⟩
  have hX : ConnectedSpace X.1 := IrreducibleSpace.connectedSpace X.1
  let P := Stacks.EtaleCohomology.levelModule.{1, 1} (Stacks.EtaleCohomology.integralModel ρ hρ)
    (Stacks.EtaleCohomology.continuous_integralModel ρ hρ) (0 + 1)
  have hG := Stacks.EtaleCohomology.isFiniteTypeLocallyConstant_lisseEtaleSheaf B X x P
  have h1 := subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_of_eq ℓ (ℓ ^ (0 + 1))
    (by simp) kbar hunit f j d _ hG i hi
  have h2 := subsingleton_compactSupportSheafCohomology_restrictScalars
    (PadicInt.toZModPow (0 + 1) : ℤ_[ℓ] →+* ZMod (ℓ ^ (0 + 1))) f j kbar _ i h1
  exact ModuleCat.isZero_of_subsingleton _

/-- **Poincaré duality + Artin vanishing** (general form).  For `X` smooth of relative dimension `d`,
affine, integral and Noetherian, separated of finite type over a finite field `k` with `ℓ ≠ p`, and
`𝓛 = 𝓕_ρ` lisse, `H^i_c(X_k̄, 𝓛) ⊗ ℚ_ℓ = 0` for `i < d`. -/
theorem subsingleton_rationalGeometricCompactlySupportedCohomology_of_lt_dim_affine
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
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (X : B.Scheme) [IsNoetherian X.1]
    [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
    (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    [IsAffine X.1] [IrreducibleSpace X.1]
    (x : GeometricPoint X.1) {r : ℕ} (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ) (hi : i < d)
    [IsNoetherian X.1] :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar
      (LAdicSheaf.representationSheaf B X x ρ hρ) i) :=
  subsingleton_rationalGeometricCompactlySupportedCohomology_of_levelZero B ℓ X kbar f j x ρ hρ i
    (isZero_levelZero_of_lt_dim_affine B ℓ kbar p q hcard hℓ X f j d x ρ hρ i hi)

end DirichletWeylBound.CharSum.PV
