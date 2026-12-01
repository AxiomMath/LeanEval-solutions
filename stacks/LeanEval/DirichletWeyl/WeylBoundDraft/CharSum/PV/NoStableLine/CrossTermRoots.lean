module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsCharpoly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssemblyAbsIrrCharNe
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.KummerClassMapStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroFirstProjectionProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFourierLineLatticeInputProof

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Roots of `Res_b` of a scalar, realizability and the unconditional weight bound

* `isRoot_charpoly_restrictScalarsMatrix_scalar`: a root along `ι : ℚ_ℓ → ℂ` of the
  characteristic polynomial of `Res_b (a · 1₁)` is `ι'' a` for an embedding `ι''` of `E` over `ι`.
* `isIotaRealizable_of_norm_eq_one`: pointwise unit weight gives `ι`-realizability
  (witness: the contragredient).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

section Scalar

/-- The characteristic polynomial of a scalar endomorphism. -/
lemma charpoly_scalar {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (c : K) :
    (c • (1 : Module.End K V)).charpoly = (Polynomial.X - Polynomial.C c) ^ Module.finrank K V := by
  have h := LinearMap.charpoly_sub_smul (c • (1 : Module.End K V)) c
  rw [show (c • (1 : Module.End K V)) - c • 1 = 0 from sub_self _, LinearMap.charpoly_zero] at h
  have h2 := congrArg (fun q => q.comp (Polynomial.X - Polynomial.C c)) h
  simp only [Polynomial.comp_assoc] at h2
  have e : (Polynomial.X + Polynomial.C c).comp (Polynomial.X - Polynomial.C c) = Polynomial.X := by
    simp
  rw [e, Polynomial.comp_X] at h2
  rw [← h2]
  simp

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E] {d : ℕ}

/-- A root, along `ι : ℚ_ℓ → ℂ`, of the `ℚ_ℓ`-characteristic polynomial of `Res_b (a · 1₁)` is the
image of `a` under an embedding `ι''` of `E` extending `ι`. -/
theorem isRoot_charpoly_restrictScalarsMatrix_scalar (b : Module.Basis (Fin d) ℚ_[ℓ] E) (a : E)
    (ι : ℚ_[ℓ] →+* ℂ) (z : ℂ)
    (hz : ((restrictScalarsMatrix b (Matrix.scalar (Fin 1) a : Matrix (Fin 1) (Fin 1)
        E)).charpoly.map
      ι).IsRoot z) :
    ∃ ι'' : E →+* ℂ, (∀ c, ι'' (algebraMap ℚ_[ℓ] E c) = ι c) ∧ z = ι'' a := by
  let e : Fin (1 * d) ≃ Fin d := finCongr (one_mul d)
  have hmat : restrictScalarsMatrix b (Matrix.scalar (Fin 1) a : Matrix (Fin 1) (Fin 1) E) =
      Matrix.reindex e.symm e.symm (Algebra.leftMulMatrix b a) := by
    ext p q
    have h1 : (finProdFinEquiv.symm p).1 = 0 := Subsingleton.elim _ _
    have h2 : (finProdFinEquiv.symm q).1 = 0 := Subsingleton.elim _ _
    have h3 : (finProdFinEquiv.symm p).2 = e p := by
      apply Fin.ext
      simp [e, finProdFinEquiv, Nat.mod_eq_of_lt (by simpa using p.2 : (p : ℕ) < d)]
    have h4 : (finProdFinEquiv.symm q).2 = e q := by
      apply Fin.ext
      simp [e, finProdFinEquiv, Nat.mod_eq_of_lt (by simpa using q.2 : (q : ℕ) < d)]
    simp only [restrictScalarsMatrix, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [h1, h2, h3, h4]
    simp [e]
  have hcp : (restrictScalarsMatrix b (Matrix.scalar (Fin 1) a :
      Matrix (Fin 1) (Fin 1) E)).charpoly =
      ((LinearMap.mulLeft E a).restrictScalars ℚ_[ℓ]).charpoly := by
    rw [hmat, Matrix.charpoly_reindex, ← LinearMap.charpoly_toMatrix _ b]
    congr 1
  rw [hcp] at hz
  obtain ⟨ι'', hι'', hroot⟩ := (isRoot_charpoly_restrictScalars_map_iff (LinearMap.mulLeft E a) ι
      z).1 hz
  refine ⟨ι'', hι'', ?_⟩
  have hc : (LinearMap.mulLeft E a).charpoly = Polynomial.X - Polynomial.C a := by
    have : LinearMap.mulLeft E a = a • (1 : Module.End E E) := by ext; simp
    rw [this, charpoly_scalar, Module.finrank_self, pow_one]
  rw [hc] at hroot
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hroot
  exact sub_eq_zero.1 hroot

end Scalar

section Realizable

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
  {K : Type*} [Field K] {r : ℕ}

/-- **Unit weight at every closed point gives `ι`-realizability** (witness: the contragredient):
the argument of `HasDeligneConclusions.isIotaRealizable`, which only uses the unit absolute value
of the Frobenius eigenvalues. -/
theorem isIotaRealizable_of_norm_eq_one [TopologicalSpace K] [CharZero K] {ι : K →+* ℂ}
    {ρ : EtaleFundamentalGroup X x →* GL (Fin r) K} (hρ : Continuous ρ)
    (hnorm : ∀ (y : closedPoints X) (z : ℂ),
      (((ρ (geometricFrobeniusFamily f x y) : GL (Fin r) K) :
        Matrix (Fin r) (Fin r) K).charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    IsIotaRealizable f x ι ρ := by
  refine ⟨r, Stacks.EtaleCohomology.contragredient ρ, continuous_contragredient hρ, fun y n => ?_⟩
  set P := ((ρ (geometricFrobeniusFamily f x y) : GL (Fin r) K) :
    Matrix (Fin r) (Fin r) K).charpoly
  rw [charpoly_contragredient, ← Polynomial.coeff_map, Polynomial.map_mul, ← dualCharpoly_map]
  have hmonic : (P.map ι).Monic := (Matrix.charpoly_monic _).map ι
  have hsplit : ((P.map ι).roots.map fun a => Polynomial.X - Polynomial.C a).prod = P.map ι :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      IsAlgClosed.card_roots_eq_natDegree
  have hconj := map_conj_prod_mul_dualCharpoly (P.map ι).roots fun z hz =>
    hnorm y z ((Polynomial.mem_roots hmonic.ne_zero).1 hz)
  rw [hsplit] at hconj
  have hc := congrArg (fun Q => Q.coeff n) hconj
  simp only [Polynomial.coeff_map] at hc
  obtain ⟨c, hc'⟩ := Complex.conj_eq_iff_real.1 hc
  exact ⟨c, hc'.symm⟩

end Realizable

section Bound

attribute [local instance] HasDerivedCategory.standard

variable (B : BigEtaleSite.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{0 + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{0 + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{0 + 1} (ZMod (ℓ ^ (n + 1))))]

/-- **The weight bound of Weil II for lisse sheaves, unconditionally**, on every scheme separated
of finite type over a finite field (`LAdicSheaf.satisfiesWeightBound_of_laumonInputs` with its
inputs discharged as in `LAdicSheaf.weightBound`). -/
theorem satisfiesWeightBound_unconditional
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosure k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
    (hℓ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ) (X : B.Scheme) [IsNoetherian X.1] (f : X.1 ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    LAdicSheaf.SatisfiesWeightBound B ℓ kbar p q hcard ι X f :=
  LAdicSheaf.satisfiesWeightBound_of_laumonInputs
    (laumonFibrePurityInput_of_absIrr'.{0} laumonFourierLineAbsIrrInput'.{0}
      laumonFourierLineLatticeInput.{0})
    (laumonDegenerationFamilyInput_of_noPunctualSections
      (laumonFamilyNoPunctualSectionsInput'_of_levelZero'
        (laumonFamilyFlatLevelZeroVanishingInput'_of_firstProjection
          laumonFamilyFirstProjectionVanishingInput')))
    (Purity.relativeCurvePurityInput_of_isIsoStalksOver B ℓ
      (Purity.twistNegOneTowerInverseImageInput B ℓ) Purity.purityClassMapStalkIsoInput)
    kbar p q hcard hℓ ι X f

end Bound

end DirichletWeylBound.CharSum.NoStableLine
