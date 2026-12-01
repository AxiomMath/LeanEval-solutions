module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.LocalCoordinates

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# `Pic Γ(U_i') = 0`

`U_i' = ℙ^t ∖ ⋃_{j ≠ i} H_j` lies in the affine chart `D₊(ℓ_j) ≅ 𝔸^t` (`j ≠ i`), so `Γ(U_i')` is a
localisation of a polynomial ring, hence a UFD, hence its Picard group is trivial.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft

namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

open Arrangement

/-- Invertible modules over a unique factorization domain are free. -/
lemma free_of_invertible_of_ufd (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Invertible R N] : Module.Free R N := by
  exact (CommRing.Pic.subsingleton_iff.mp inferInstance) N inferInstance

/-- The product `∏_{k ≠ i} ℓ_k/ℓ_j` as a section of the chart `D₊(ℓ_j)`. -/
noncomputable def ratioProd (i j : Fin (r + 1)) : Γ((A.chart j).toScheme, ⊤) :=
  (A.chart j).ι.appLE (A.chart j) ⊤ (fun p _ => p.2) (∏ k ∈ Finset.univ.erase i, A.ratio k j)

lemma basicOpen_ratioProd (i j : Fin (r + 1)) :
    (A.chart j).toScheme.basicOpen (A.ratioProd i j) =
      (A.chart j).ι ⁻¹ᵁ A.opensWithout i := by
  ext p
  rw [ratioProd, map_prod]
  refine Iff.trans (mem_basicOpen_finset_prod _ _ p) ?_
  have hk : ∀ k, p ∈ (A.chart j).toScheme.basicOpen
      ((A.chart j).ι.appLE (A.chart j) ⊤ (fun p _ => p.2) (A.ratio k j)) ↔ p.1 ∈ A.chart k := by
    intro k
    rw [A.basicOpen_appLE_ratio (A.chart j) j k le_rfl]
    rfl
  simp only [hk]
  change _ ↔ p.1 ∈ A.opensOf _
  rw [mem_opensOf_iff]

/-- If `U_i' ⊂ D₊(ℓ_j)` then `Γ(U_i')` is a localisation of `Γ(D₊(ℓ_j))`. -/
lemma nonempty_ringEquiv_opensWithout (i j : Fin (r + 1)) (h : A.opensWithout i ≤ A.chart j) :
    Nonempty (Γ((A.opensWithout i).toScheme, ⊤) ≃+*
      Γ((A.chart j).toScheme, (A.chart j).toScheme.basicOpen (A.ratioProd i j))) := by
  rw [A.basicOpen_ratioProd]
  have e : (A.chart j).ι ''ᵁ ((A.chart j).ι ⁻¹ᵁ A.opensWithout i) = A.opensWithout i := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 h
  refine ⟨(((A.opensWithout i).topIso ≪≫ eqToIso (by rw [e]) ≪≫
    ((A.chart j).ι.appIso _)).commRingCatIsoToRingEquiv)⟩

open AffineSpace in
/-- The ring of sections of the chart `D₊(ℓ_j) ≅ 𝔸^t` is a polynomial ring. -/
lemma nonempty_ringEquiv_chart (j : Fin (r + 1)) :
    Nonempty (Γ((A.chart j).toScheme, ⊤) ≃+* MvPolynomial (ULift.{u} (Fin t)) K) := by
  obtain ⟨ψ, hψ, -⟩ := A.exists_chartIso j (m := 0) (Nat.zero_le _) Fin.elim0
    (fun a => a.elim0) (fun a => a.elim0)
  haveI := hψ
  haveI : IsIso ψ.appTop := inferInstanceAs (IsIso (Scheme.Γ.map ψ.op))
  refine ⟨(asIso ψ.appTop).symm.commRingCatIsoToRingEquiv.trans ?_⟩
  haveI : IsIso (SpecIso (ULift.{u} (Fin t)) (.of K)).hom.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (SpecIso (ULift.{u} (Fin t)) (.of K)).hom.op))
  refine ((asIso (SpecIso (ULift.{u} (Fin t)) (.of K)).hom.appTop).symm
    |>.commRingCatIsoToRingEquiv).trans ?_
  exact (Scheme.ΓSpecIso (.of (MvPolynomial (ULift.{u} (Fin t)) K))).commRingCatIsoToRingEquiv

lemma uniqueFactorizationMonoid_chart (j : Fin (r + 1)) :
    UniqueFactorizationMonoid Γ((A.chart j).toScheme, ⊤) :=
  (A.nonempty_ringEquiv_chart j).some.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

lemma isAffine_chart (j : Fin (r + 1)) : IsAffine (A.chart j).toScheme := by
  obtain ⟨ψ, hψ, -⟩ := A.exists_chartIso j (m := 0) (Nat.zero_le _) Fin.elim0
    (fun a => a.elim0) (fun a => a.elim0)
  exact .of_isIso ψ

/-- If `U_i' ⊂ D₊(ℓ_j)`, then `Γ(U_i')` is a unique factorization monoid. -/
lemma uniqueFactorizationMonoid_opensWithout (i j : Fin (r + 1)) (h : A.opensWithout i ≤ A.chart j) :
    UniqueFactorizationMonoid Γ((A.opensWithout i).toScheme, ⊤) := by
  haveI := A.isAffine_chart j
  haveI := A.uniqueFactorizationMonoid_chart j
  haveI : IsLocalization.Away (A.ratioProd i j)
      Γ((A.chart j).toScheme, (A.chart j).toScheme.basicOpen (A.ratioProd i j)) :=
    inferInstance
  haveI := UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (A.ratioProd i j))
    Γ((A.chart j).toScheme, (A.chart j).toScheme.basicOpen (A.ratioProd i j))
  exact (A.nonempty_ringEquiv_opensWithout i j h).some.symm.toMulEquiv.uniqueFactorizationMonoid
    inferInstance

attribute [local instance] MvPolynomial.gradedAlgebra

lemma coeff_zero_of_mem_irrelevant {σ : Type*} (y : MvPolynomial σ K)
    (hy : y ∈ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ K)) :
    y.coeff 0 = 0 := by
  classical
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hy
  have := congrArg (fun z : MvPolynomial σ K => z.coeff 0) hy
  have h2 : ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ K) y) 0 :
      MvPolynomial σ K) = MvPolynomial.homogeneousComponent 0 y :=
    MvPolynomial.decomposition.decompose'_apply y 0
  rw [h2, MvPolynomial.homogeneousComponent_zero] at this
  simpa using this

/-- For `t = 0`, `ℙ^0` is covered by each `D₊(ℓ_i)`. -/
lemma mem_chart_of_eq_zero (ht : t = 0) (i : Fin (r + 1)) (x : ProjSpace K t) :
    x ∈ A.chart i := by
  subst ht
  rw [chart, Proj.mem_basicOpen]
  intro hmem
  apply x.not_irrelevant_le
  have hc : A.form i 0 ≠ 0 := by
    intro h0
    apply A.formPoly_ne_zero i
    simp [formPoly, h0]
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ∈ x.asHomogeneousIdeal.toIdeal := by
    have : (MvPolynomial.X 0 : MvPolynomial (Fin 1) K) =
        MvPolynomial.C (A.form i 0)⁻¹ * A.formPoly i := by
      simp [formPoly, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc]
    rw [this]
    exact Ideal.mul_mem_left _ _ hmem
  intro y hy
  have h0 := coeff_zero_of_mem_irrelevant y hy
  have : y ∈ Ideal.span ((MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) K) '' Set.univ) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    refine ⟨0, trivial, ?_⟩
    intro hm0
    apply (MvPolynomial.mem_support_iff.1 hm)
    have : m = 0 := by
      refine Finsupp.ext fun k => ?_
      fin_cases k; simpa using hm0
    rw [this]; exact h0
  refine Ideal.span_le.2 ?_ this
  rintro _ ⟨k, -, rfl⟩
  fin_cases k
  exact hX

/-- `Pic Γ(U_i') = 0`: invertible modules over `Γ(U_i')` are free.  (`U_i'` lies in an affine
space `𝔸^t = ℙ^t ∖ H_j`, `j ≠ i`, if `r ≥ 1`, so `Γ(U_i')` is a localisation of a polynomial ring,
a UFD; if `r = 0` then `t = 0` and `U_i' = ℙ^0 = D₊(ℓ_i)` is an affine line-free chart too.) -/
lemma free_of_invertible_opensWithout (i : Fin (r + 1))
    (N : Type u) [AddCommGroup N] [Module Γ((A.opensWithout i).toScheme, ⊤) N]
    [Module.Invertible Γ((A.opensWithout i).toScheme, ⊤) N] :
    Module.Free Γ((A.opensWithout i).toScheme, ⊤) N := by
  haveI : IsDomain Γ((A.opensWithout i).toScheme, ⊤) := by
    haveI := A.nonempty_opensWithout i
    infer_instance
  by_cases hr : r = 0
  · have ht : t = 0 := by have := A.le_r; omega
    haveI := A.uniqueFactorizationMonoid_opensWithout i i (fun x _ => A.mem_chart_of_eq_zero ht i x)
    exact free_of_invertible_of_ufd _ N
  · haveI : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    haveI := A.uniqueFactorizationMonoid_opensWithout i j (by
      rw [← A.opensOf_singleton]
      exact A.opensOf_anti (by simpa using hj))
    exact free_of_invertible_of_ufd _ N

end GenPosArrangement

end ChowlaDraft
