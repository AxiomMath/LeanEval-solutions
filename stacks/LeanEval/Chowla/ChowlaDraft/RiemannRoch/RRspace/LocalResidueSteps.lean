module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.RRspace.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/

/-!
# Local residue maps for Riemann–Roch spaces

One-step local residue maps `finiteLocalResidueMap` and `infiniteLocalResidueMap` with their
kernels, giving `finrankRRspaceDiff` bounds for adding a single place, and finite-dimensionality
of `L(D + n·v)`.
-/

@[expose] public section

open scoped nonZeroDivisors Polynomial RatFunc WithZero

noncomputable section

namespace FunctionField.Chart

variable (k K : Type*) [Field k] [Field K]

variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- The classical decidable equality on `k(X)` used by the coordinate places. -/
local instance instDecidableEqRatFuncRRspaceRes : DecidableEq k⟮X⟯ := Classical.decEq _

/-- The rank of the quotient `L(D') / L(D)` (with intersection semantics when unordered). -/
noncomputable def finrankRRspaceDiff (D D' : DivisorA k K) : ℕ := by
  letI : AddCommGroup (RRspace k K D') := Submodule.addCommGroup _
  letI : Module k (RRspace k K D') := Submodule.module _
  exact Module.finrank k <|
    (RRspace k K D') ⧸
      Submodule.comap (RRspace k K D').subtype (RRspace k K D)

/-- One-step local residue map at a finite coordinate place. -/
noncomputable def finiteLocalResidueMap (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    RRspace k K (D + Finsupp.single (Sum.inl v) 1) →ₗ[k] v.asIdeal.ResidueField := by
  let A := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v
  letI : Algebra k A :=
    ((algebraMap (ringOfIntegers k K) A).comp
      (algebraMap k (ringOfIntegers k K))).toAlgebra
  letI : IsScalarTower k (ringOfIntegers k K) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let π : K := Classical.choose (v.valuation_exists_uniformizer K)
  let n : ℤ := D (Sum.inl v) + 1
  let toA : RRspace k K (D + Finsupp.single (Sum.inl v) 1) → A := fun f =>
    ⟨π ^ n * (f : K), by
      change π ^ n * (f : K) ∈
        IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v
      rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
        Valuation.mem_valuationSubring_iff]
      have hπpow : v.valuation K (π ^ n) = WithZero.exp (-1) ^ n := by
        rw [map_zpow₀, Classical.choose_spec (v.valuation_exists_uniformizer K)]
      rw [map_mul, hπpow]
      have hf : v.valuation K (f : K) ≤ WithZero.exp n := by
        simpa [placeValuation, n] using f.property (Sum.inl v)
      calc
        WithZero.exp (-1) ^ n * v.valuation K (f : K)
            ≤ WithZero.exp (-1) ^ n * WithZero.exp n := mul_le_mul_right hf _
        _ = 1 := by
          rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
          convert WithZero.exp_zero
          simp⟩
  exact
    { toFun := fun f =>
        IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v (toA f)
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [toA, mul_add]
      map_smul' := fun c f => by
        have hz : toA (c • f) = algebraMap k A c * toA f := by
          apply Subtype.ext
          simp only [toA, Submodule.coe_smul_of_tower, Algebra.smul_def]
          change π ^ n * (algebraMap k K c * (f : K)) =
            (↑(algebraMap k A c) : K) * (π ^ n * (f : K))
          have hcA : (↑(algebraMap k A c) : K) = algebraMap k K c := by
            calc
              (↑(algebraMap k A c) : K) =
                  ↑(algebraMap (ringOfIntegers k K) A
                    (algebraMap k (ringOfIntegers k K) c)) := by
                rw [IsScalarTower.algebraMap_apply k (ringOfIntegers k K) A]
              _ = algebraMap (ringOfIntegers k K) K
                  (algebraMap k (ringOfIntegers k K) c) := rfl
              _ = algebraMap k K c :=
                (IsScalarTower.algebraMap_apply k (ringOfIntegers k K) K c).symm
          rw [hcA]
          ring
        rw [hz, map_mul]
        rw [Algebra.smul_def]
        congr 1
        rw [IsScalarTower.algebraMap_apply k (ringOfIntegers k K) A]
        rw [IsDedekindDomain.HeightOneSpectrum.residueHom, IsLocalization.lift_eq]
        exact (IsScalarTower.algebraMap_apply k (ringOfIntegers k K)
          v.asIdeal.ResidueField c).symm }

theorem finiteLocalResidueMap_ker (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    (finiteLocalResidueMap k K D v).ker =
      Submodule.comap (RRspace k K (D + Finsupp.single (Sum.inl v) 1)).subtype
        (RRspace k K D) := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    mem_RRspace_iff]
  change IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v
      ⟨(Classical.choose (v.valuation_exists_uniformizer K)) ^
          (D (Sum.inl v) + 1) * (f : K), _⟩ = 0 ↔
    ∀ w, placeValuation k K w (f : K) ≤ WithZero.exp (D w)
  rw [IsDedekindDomain.HeightOneSpectrum.residueHom_eq_zero_iff]
  have hπ := Classical.choose_spec (v.valuation_exists_uniformizer K)
  rw [map_mul, map_zpow₀, hπ]
  rw [← WithZero.exp_zsmul]
  have hnsmul : (D (Sum.inl v) + 1) • (-1 : ℤ) = -(D (Sum.inl v) + 1) := by
    simp
  rw [hnsmul]
  have hlocal : WithZero.exp (-(D (Sum.inl v) + 1)) * v.valuation K (f : K) < 1 ↔
      v.valuation K (f : K) ≤ WithZero.exp (D (Sum.inl v)) := by
    simpa using exp_neg_mul_lt_one_iff_le
      (v.valuation K (f : K)) (D (Sum.inl v) + 1)
  rw [hlocal]
  constructor
  · intro hv w
    by_cases hw : w = Sum.inl v
    · subst w
      exact hv
    · have hf := f.property w
      simpa [placeValuation, hw] using hf
  · intro hf
    simpa [placeValuation] using hf (Sum.inl v)

theorem finrankRRspaceDiff_single_finite_le (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (ringOfIntegers k K)) :
    finrankRRspaceDiff k K D (D + Finsupp.single (Sum.inl v) 1) ≤
      placeDegree k K (Sum.inl v) := by
  let f := finiteLocalResidueMap k K D v
  let e : (ringOfIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
    LinearEquiv.ofBijective
      ((Algebra.linearMap (ringOfIntegers k K ⧸ v.asIdeal)
        v.asIdeal.ResidueField).restrictScalars k)
      (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
  let : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
  have hker := finiteLocalResidueMap_ker k K D v
  rw [finrankRRspaceDiff, ← hker, f.quotKerEquivRange.finrank_eq]
  calc
    Module.finrank k f.range ≤ Module.finrank k v.asIdeal.ResidueField :=
      f.range.finrank_le
    _ = Module.finrank k (ringOfIntegers k K ⧸ v.asIdeal) := by
      exact e.finrank_eq.symm
    _ = placeDegree k K (Sum.inl v) := rfl

/-- One-step local residue map at an infinite coordinate place. -/
noncomputable def infiniteLocalResidueMap (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    RRspace k K (D + Finsupp.single (Sum.inr v) 1) →ₗ[k] v.asIdeal.ResidueField := by
  let A := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v
  letI : Algebra k A :=
    ((algebraMap (infiniteIntegers k K) A).comp
      (algebraMap k (infiniteIntegers k K))).toAlgebra
  letI : IsScalarTower k (infiniteIntegers k K) A :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let π : K := Classical.choose (v.valuation_exists_uniformizer K)
  let n : ℤ := D (Sum.inr v) + 1
  let toA : RRspace k K (D + Finsupp.single (Sum.inr v) 1) → A := fun f =>
    ⟨π ^ n * (f : K), by
      change π ^ n * (f : K) ∈
        IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K v
      rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
        Valuation.mem_valuationSubring_iff]
      have hπpow : v.valuation K (π ^ n) = WithZero.exp (-1) ^ n := by
        rw [map_zpow₀, Classical.choose_spec (v.valuation_exists_uniformizer K)]
      rw [map_mul, hπpow]
      have hf : v.valuation K (f : K) ≤ WithZero.exp n := by
        simpa [placeValuation, n] using f.property (Sum.inr v)
      calc
        WithZero.exp (-1) ^ n * v.valuation K (f : K)
            ≤ WithZero.exp (-1) ^ n * WithZero.exp n := mul_le_mul_right hf _
        _ = 1 := by
          rw [← WithZero.exp_zsmul, ← WithZero.exp_add]
          convert WithZero.exp_zero
          simp⟩
  exact
    { toFun := fun f =>
        IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v (toA f)
      map_add' := fun f g => by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [toA, mul_add]
      map_smul' := fun c f => by
        have hz : toA (c • f) = algebraMap k A c * toA f := by
          apply Subtype.ext
          simp only [toA, Submodule.coe_smul_of_tower, Algebra.smul_def]
          change π ^ n * (algebraMap k K c * (f : K)) =
            (↑(algebraMap k A c) : K) * (π ^ n * (f : K))
          have hcA : (↑(algebraMap k A c) : K) = algebraMap k K c := by
            calc
              (↑(algebraMap k A c) : K) =
                  ↑(algebraMap (infiniteIntegers k K) A
                    (algebraMap k (infiniteIntegers k K) c)) := by
                rw [IsScalarTower.algebraMap_apply k (infiniteIntegers k K) A]
              _ = algebraMap (infiniteIntegers k K) K
                  (algebraMap k (infiniteIntegers k K) c) := rfl
              _ = algebraMap k K c :=
                (IsScalarTower.algebraMap_apply k (infiniteIntegers k K) K c).symm
          rw [hcA]
          ring
        rw [hz, map_mul]
        rw [Algebra.smul_def]
        congr 1
        rw [IsScalarTower.algebraMap_apply k (infiniteIntegers k K) A]
        rw [IsDedekindDomain.HeightOneSpectrum.residueHom, IsLocalization.lift_eq]
        exact (IsScalarTower.algebraMap_apply k (infiniteIntegers k K)
          v.asIdeal.ResidueField c).symm }

theorem infiniteLocalResidueMap_ker (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    (infiniteLocalResidueMap k K D v).ker =
      Submodule.comap (RRspace k K (D + Finsupp.single (Sum.inr v) 1)).subtype
        (RRspace k K D) := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    mem_RRspace_iff]
  change IsDedekindDomain.HeightOneSpectrum.residueHom (K := K) v
      ⟨(Classical.choose (v.valuation_exists_uniformizer K)) ^
          (D (Sum.inr v) + 1) * (f : K), _⟩ = 0 ↔
    ∀ w, placeValuation k K w (f : K) ≤ WithZero.exp (D w)
  rw [IsDedekindDomain.HeightOneSpectrum.residueHom_eq_zero_iff]
  have hπ := Classical.choose_spec (v.valuation_exists_uniformizer K)
  rw [map_mul, map_zpow₀, hπ]
  rw [← WithZero.exp_zsmul]
  have hnsmul : (D (Sum.inr v) + 1) • (-1 : ℤ) = -(D (Sum.inr v) + 1) := by
    simp
  rw [hnsmul]
  have hlocal : WithZero.exp (-(D (Sum.inr v) + 1)) * v.valuation K (f : K) < 1 ↔
      v.valuation K (f : K) ≤ WithZero.exp (D (Sum.inr v)) := by
    simpa using exp_neg_mul_lt_one_iff_le
      (v.valuation K (f : K)) (D (Sum.inr v) + 1)
  rw [hlocal]
  constructor
  · intro hv w
    by_cases hw : w = Sum.inr v
    · subst w
      exact hv
    · have hf := f.property w
      simpa [placeValuation, hw] using hf
  · intro hf
    simpa [placeValuation] using hf (Sum.inr v)

theorem finrankRRspaceDiff_single_infinite_le (D : DivisorA k K)
    (v : IsDedekindDomain.HeightOneSpectrum (infiniteIntegers k K)) :
    finrankRRspaceDiff k K D (D + Finsupp.single (Sum.inr v) 1) ≤
      placeDegree k K (Sum.inr v) := by
  let f := infiniteLocalResidueMap k K D v
  let e : (infiniteIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
    LinearEquiv.ofBijective
      ((Algebra.linearMap (infiniteIntegers k K ⧸ v.asIdeal)
        v.asIdeal.ResidueField).restrictScalars k)
      (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
  let : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
  have hker := infiniteLocalResidueMap_ker k K D v
  rw [finrankRRspaceDiff, ← hker, f.quotKerEquivRange.finrank_eq]
  calc
    Module.finrank k f.range ≤ Module.finrank k v.asIdeal.ResidueField :=
      f.range.finrank_le
    _ = Module.finrank k (infiniteIntegers k K ⧸ v.asIdeal) := by
      exact e.finrank_eq.symm
    _ = placeDegree k K (Sum.inr v) := rfl

theorem finiteDimensional_add_single_one (D : DivisorA k K) (v : PlaceA k K)
    [FiniteDimensional k (RRspace k K D)] :
    FiniteDimensional k (RRspace k K (D + Finsupp.single v 1)) := by
  classical
  have hle : RRspace k K D ≤ RRspace k K (D + Finsupp.single v 1) := by
    apply RRspace_mono k K
    intro w
    simp only [Finsupp.add_apply]
    exact le_add_of_nonneg_right (by
      simp only [Finsupp.single_apply]
      split <;> omega)
  let p := Submodule.comap (RRspace k K (D + Finsupp.single v 1)).subtype
    (RRspace k K D)
  let : Module.Finite k p :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  rcases v with v | v
  · let f := finiteLocalResidueMap k K D v
    let e : (ringOfIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
      LinearEquiv.ofBijective
        ((Algebra.linearMap (ringOfIntegers k K ⧸ v.asIdeal)
          v.asIdeal.ResidueField).restrictScalars k)
        (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
    let : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
    let : Module.Finite k f.range := inferInstance
    have hqker : Module.Finite k
        (RRspace k K (D + Finsupp.single (Sum.inl v) 1) ⧸ f.ker) :=
      Module.Finite.equiv f.quotKerEquivRange.symm
    have hqp : Module.Finite k
        (RRspace k K (D + Finsupp.single (Sum.inl v) 1) ⧸ p) := by
      exact Module.Finite.equiv (Submodule.quotEquivOfEq f.ker p
        (finiteLocalResidueMap_ker k K D v))
    exact Module.Finite.of_submodule_quotient p
  · let f := infiniteLocalResidueMap k K D v
    let e : (infiniteIntegers k K ⧸ v.asIdeal) ≃ₗ[k] v.asIdeal.ResidueField :=
      LinearEquiv.ofBijective
        ((Algebra.linearMap (infiniteIntegers k K ⧸ v.asIdeal)
          v.asIdeal.ResidueField).restrictScalars k)
        (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)
    let : FiniteDimensional k v.asIdeal.ResidueField := e.finiteDimensional
    let : Module.Finite k f.range := inferInstance
    have hqker : Module.Finite k
        (RRspace k K (D + Finsupp.single (Sum.inr v) 1) ⧸ f.ker) :=
      Module.Finite.equiv f.quotKerEquivRange.symm
    have hqp : Module.Finite k
        (RRspace k K (D + Finsupp.single (Sum.inr v) 1) ⧸ p) := by
      exact Module.Finite.equiv (Submodule.quotEquivOfEq f.ker p
        (infiniteLocalResidueMap_ker k K D v))
    exact Module.Finite.of_submodule_quotient p

theorem finiteDimensional_add_single_nat (D : DivisorA k K) (v : PlaceA k K)
    (n : ℕ) [FiniteDimensional k (RRspace k K D)] :
    FiniteDimensional k (RRspace k K (D + Finsupp.single v (n : ℤ))) := by
  induction n with
  | zero =>
      have heq : D + Finsupp.single v ((0 : ℕ) : ℤ) = D := by simp
      rw [heq]
      infer_instance
  | succ n ih =>
      let : FiniteDimensional k
          (RRspace k K (D + Finsupp.single v (n : ℤ))) := ih
      have hfin := finiteDimensional_add_single_one k K
        (D + Finsupp.single v (n : ℤ)) v
      have heq : D + Finsupp.single v ((n + 1 : ℕ) : ℤ) =
          (D + Finsupp.single v (n : ℤ)) + Finsupp.single v 1 := by
        classical
        ext w
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split <;> omega
      rw [heq]
      exact hfin

theorem finrankRRspaceDiff_add_finrank_of_finite {D D' : DivisorA k K}
    (h : D ≤ D') [FiniteDimensional k (RRspace k K D')] :
    finrankRRspaceDiff k K D D' + Module.finrank k (RRspace k K D) =
      Module.finrank k (RRspace k K D') := by
  let : AddCommGroup (RRspace k K D') := Submodule.addCommGroup _
  let : Module k (RRspace k K D') := Submodule.module _
  rw [finrankRRspaceDiff,
    ← (Submodule.comapSubtypeEquivOfLe (RRspace_mono k K h)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

theorem finrankRRspaceDiff_single_one_le (D : DivisorA k K) (v : PlaceA k K) :
    finrankRRspaceDiff k K D (D + Finsupp.single v 1) ≤ placeDegree k K v := by
  rcases v with v | v
  · exact finrankRRspaceDiff_single_finite_le k K D v
  · exact finrankRRspaceDiff_single_infinite_le k K D v

theorem finrankRRspaceDiff_single_nat_le (D : DivisorA k K) (v : PlaceA k K)
    (n : ℕ) [FiniteDimensional k (RRspace k K D)] :
    finrankRRspaceDiff k K D (D + Finsupp.single v (n : ℤ)) ≤
      n * placeDegree k K v := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, Finsupp.single_zero, add_zero, zero_mul]
      rw [finrankRRspaceDiff]
      have hp : Submodule.comap (RRspace k K D).subtype (RRspace k K D) = ⊤ := by
        ext f
        simp
      rw [hp]
      have h := Submodule.finrank_quotient_add_finrank
        (⊤ : Submodule k (RRspace k K D))
      simp only [finrank_top] at h
      omega
  | succ n ih =>
      let M := D + Finsupp.single v (n : ℤ)
      let N := M + Finsupp.single v 1
      let : FiniteDimensional k (RRspace k K M) :=
        finiteDimensional_add_single_nat k K D v n
      let : FiniteDimensional k (RRspace k K N) :=
        finiteDimensional_add_single_one k K M v
      have hDM : D ≤ M := by
        intro w
        dsimp only [M]
        simp only [Finsupp.add_apply]
        exact le_add_of_nonneg_right (by
          classical
          simp only [Finsupp.single_apply]
          split <;> omega)
      have hMN : M ≤ N := by
        intro w
        dsimp only [N]
        simp only [Finsupp.add_apply]
        exact le_add_of_nonneg_right (by
          classical
          simp only [Finsupp.single_apply]
          split <;> omega)
      have hDN : D ≤ N := hDM.trans hMN
      have hsumDM := finrankRRspaceDiff_add_finrank_of_finite k K hDM
      have hsumMN := finrankRRspaceDiff_add_finrank_of_finite k K hMN
      have hsumDN := finrankRRspaceDiff_add_finrank_of_finite k K hDN
      have hstep := finrankRRspaceDiff_single_one_le k K M v
      change finrankRRspaceDiff k K D M ≤ n * placeDegree k K v at ih
      change finrankRRspaceDiff k K M N ≤ placeDegree k K v at hstep
      have htotal : finrankRRspaceDiff k K D N ≤
          n * placeDegree k K v + placeDegree k K v := by omega
      have heq : D + Finsupp.single v ((n + 1 : ℕ) : ℤ) = N := by
        classical
        ext w
        simp only [N, M, Finsupp.add_apply, Finsupp.single_apply]
        split <;> omega
      rw [heq]
      simpa [Nat.succ_mul] using htotal

end FunctionField.Chart
