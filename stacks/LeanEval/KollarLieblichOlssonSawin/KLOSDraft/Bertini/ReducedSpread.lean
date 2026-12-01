module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedSpreadDescent
public import StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre

set_option maxSynthPendingDepth 3

/-!
# From the generic hyperplane section to a nonempty open set of hyperplanes

Let `k` be an infinite field, `R` a geometrically reduced `k`-algebra of finite type, `g : ι → R`
with `g j` a unit and `ChartUnramified k g j hj`.  The universal hyperplane section is
`C := (k[Xᵢ] ⊗ R)/(∑ Xᵢ ⊗ gᵢ)`, a finite type algebra over `A := k[Xᵢ]`.  By
`KLOS.generic_hyperplane_isReduced` (applied after a base change to the algebraic closure of `k` in
an algebraic closure of any field `K ⊇ k(X)`) the generic point of `Spec A` lies in
`Algebra.geometricallyReducedFibreLocus A C`, which is constructible
(`Algebra.isConstructible_geometricallyReducedFibreLocus'`), hence contains a basic open `D(b)`,
`b ≠ 0`.  A `k`-rational point `ℓ ∈ D(b)` has fibre `C ⊗_A k_ℓ = R/(∑ ℓᵢ gᵢ)`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct

section Universal

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {ι : Type} [Fintype ι]

/-- The universal hyperplane equation `∑ Xᵢ ⊗ gᵢ ∈ k[X] ⊗[k] R`. -/
def universalHyperplane (g : ι → R) : MvPolynomial ι k ⊗[k] R :=
  ∑ i, MvPolynomial.X i ⊗ₜ[k] g i

/-- The universal hyperplane section `(k[X] ⊗[k] R)/(∑ Xᵢ ⊗ gᵢ)`, an algebra over `k[X]`. -/
abbrev UniversalSection (g : ι → R) : Type u :=
  (MvPolynomial ι k ⊗[k] R) ⧸ Ideal.span {universalHyperplane (k := k) g}

/-- The fibre of the universal hyperplane section over a point `K` of `Spec k[X]` is
`(K ⊗[k] R)/(∑ xᵢ ⊗ gᵢ)`, `xᵢ` the image of `Xᵢ`. -/
theorem isReduced_universalSection_tensor (g : ι → R) (K : Type u) [CommRing K] [Algebra k K]
    [Algebra (MvPolynomial ι k) K] [IsScalarTower k (MvPolynomial ι k) K]
    (h : IsReduced ((K ⊗[k] R) ⧸
      Ideal.span {∑ i, algebraMap (MvPolynomial ι k) K (MvPolynomial.X i) ⊗ₜ[k] g i})) :
    IsReduced (UniversalSection (k := k) g ⊗[MvPolynomial ι k] K) := by
  have ht : Algebra.TensorProduct.rTensor R (Algebra.ofId (MvPolynomial ι k) K)
      (universalHyperplane (k := k) g) =
      ∑ i, algebraMap (MvPolynomial ι k) K (MvPolynomial.X i) ⊗ₜ[k] g i := by
    simp [universalHyperplane, map_sum]
  rw [← ht] at h
  have h' := isReduced_of_injective
    (Algebra.tensorQuotientTensorEquiv K (universalHyperplane (k := k) g)).toRingEquiv.toRingHom
    (Algebra.tensorQuotientTensorEquiv K (universalHyperplane (k := k) g)).injective
  exact isReduced_of_injective
    (Algebra.TensorProduct.comm (MvPolynomial ι k) (UniversalSection (k := k) g) K).toRingHom
    (Algebra.TensorProduct.comm (MvPolynomial ι k) (UniversalSection (k := k) g) K).injective

/-- Converse of `KLOS.isReduced_universalSection_tensor`. -/
theorem isReduced_of_isReduced_universalSection_tensor (g : ι → R) (K : Type u) [CommRing K]
    [Algebra k K] [Algebra (MvPolynomial ι k) K] [IsScalarTower k (MvPolynomial ι k) K]
    (h : IsReduced (UniversalSection (k := k) g ⊗[MvPolynomial ι k] K)) :
    IsReduced ((K ⊗[k] R) ⧸
      Ideal.span {∑ i, algebraMap (MvPolynomial ι k) K (MvPolynomial.X i) ⊗ₜ[k] g i}) := by
  have ht : Algebra.TensorProduct.rTensor R (Algebra.ofId (MvPolynomial ι k) K)
      (universalHyperplane (k := k) g) =
      ∑ i, algebraMap (MvPolynomial ι k) K (MvPolynomial.X i) ⊗ₜ[k] g i := by
    simp [universalHyperplane, map_sum]
  rw [← ht]
  have h' := isReduced_of_injective
    (Algebra.TensorProduct.comm (MvPolynomial ι k) (UniversalSection (k := k) g) K).symm.toRingHom
    (Algebra.TensorProduct.comm (MvPolynomial ι k) (UniversalSection (k := k) g) K).symm.injective
  exact isReduced_of_injective
    (Algebra.tensorQuotientTensorEquiv K (universalHyperplane (k := k) g)).symm.toRingEquiv.toRingHom
    (Algebra.tensorQuotientTensorEquiv K (universalHyperplane (k := k) g)).symm.injective

end Universal

theorem exists_nonzero_poly_isGeometricallyReduced_quotient
    {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra.IsGeometricallyReduced k R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (g : ι → R) (j : ι) (hj : IsUnit (g j)) (hu : ChartUnramified k g j hj) :
    ∃ b : MvPolynomial ι k, b ≠ 0 ∧ ∀ ℓ : ι → k, MvPolynomial.eval ℓ b ≠ 0 →
      Algebra.IsGeometricallyReduced k (R ⧸ Ideal.span {hyperplaneElement k g ℓ}) := by
  -- the generic point lies in the geometrically reduced fibre locus
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial ι k)) ∈
      Algebra.geometricallyReducedFibreLocus (MvPolynomial ι k) (UniversalSection (k := k) g) := by
    intro K _ _ hker
    letI : Algebra k K := ((algebraMap (MvPolynomial ι k) K).comp (algebraMap k _)).toAlgebra
    haveI : IsScalarTower k (MvPolynomial ι k) K := .of_algebraMap_eq fun _ => rfl
    refine isReduced_universalSection_tensor g K ?_
    refine generic_hyperplane_isReduced_of_isGeometricallyReduced g j hj hu _ ?_
    rw [algebraicIndependent_iff_injective_aeval]
    have he : MvPolynomial.aeval (fun i => algebraMap (MvPolynomial ι k) K (MvPolynomial.X i)) =
        IsScalarTower.toAlgHom k (MvPolynomial ι k) K := by
      ext i; simp
    rw [he, IsScalarTower.coe_toAlgHom', ← RingHom.injective_iff_ker_eq_bot] at *
    exact hker
  obtain ⟨b, hb0, hb⟩ :=
    Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus _ _ hgen
  refine ⟨b, hb0, fun ℓ hℓ => ?_⟩
  -- the fibre at the `k`-point `ℓ`, over `K = AlgebraicClosure k`
  rw [Algebra.isGeometricallyReduced_field_iff]
  let K := AlgebraicClosure k
  letI : Algebra (MvPolynomial ι k) K :=
    (MvPolynomial.aeval fun i => algebraMap k K (ℓ i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) K := .of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]
  have hval (p : MvPolynomial ι k) :
      algebraMap (MvPolynomial ι k) K p = algebraMap k K (MvPolynomial.eval ℓ p) := by
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, ← MvPolynomial.coe_eval₂Hom,
      ← RingHom.comp_apply]
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (fun _ => by simp) (fun _ => by simp)) p
  let p : PrimeSpectrum (MvPolynomial ι k) :=
    ⟨RingHom.ker (algebraMap (MvPolynomial ι k) K), RingHom.ker_isPrime _⟩
  have hp : p ∈ PrimeSpectrum.basicOpen b := by
    simp only [PrimeSpectrum.mem_basicOpen, p, RingHom.mem_ker, hval]
    exact fun h => hℓ ((algebraMap k K).injective (by simpa using h))
  have hC := isReduced_of_isReduced_universalSection_tensor g K (hb hp K rfl)
  have hsum : ∑ i, algebraMap (MvPolynomial ι k) K (MvPolynomial.X i) ⊗ₜ[k] g i =
      Algebra.TensorProduct.includeRight (hyperplaneElement k g ℓ) := by
    simp only [hval, MvPolynomial.eval_X, hyperplaneElement, map_sum,
      Algebra.TensorProduct.includeRight_apply, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def, TensorProduct.smul_tmul]
  rw [hsum, ← Set.image_singleton, ← Ideal.map_span] at hC
  exact isReduced_of_injective
    (Algebra.TensorProduct.tensorQuotientEquiv (R := k) k R K
      (Ideal.span {hyperplaneElement k g ℓ})).toRingEquiv.toRingHom
    (Algebra.TensorProduct.tensorQuotientEquiv (R := k) k R K (Ideal.span {hyperplaneElement k g ℓ})).injective
