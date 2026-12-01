module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Smooth.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadCore

set_option maxSynthPendingDepth 3

/-!
# Spreading out points over a field (N1)

Spreading out for the trace argument: for `k` of characteristic `0` and `J → Spec A` locally of
finite presentation, every point `s ∈ J(A ⊗ₖ Ω)` is defined over `A ⊗ₖ R`, for a smooth
`k`-domain `R` with a `k`-algebra map `R → Ω`. Smoothness uses that a finitely generated domain in
characteristic `0` is smooth after inverting one element.

## Main results
* `KLOS.Descent.exists_smooth_away` : a finitely generated `k`-domain in characteristic `0` is
  smooth over `k` after inverting a nonzero element.
* `KLOS.Descent.spread_fg` : spreading out a point to a finitely generated subalgebra of `Ω`.
* `KLOS.Descent.exists_spreading_out_pts` : spreading out to a smooth `k`-domain `R`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Descent

open Algebra


theorem exists_smooth_away (k R : Type*) [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [IsDomain R] [Algebra.FiniteType k R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth k (Localization.Away f) := by
  have hp : (⊥ : Ideal R).IsPrime := inferInstance
  have hfp : Algebra.FinitePresentation k R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h : Algebra.IsSmoothAt k (⊥ : Ideal R) := by
    unfold Algebra.IsSmoothAt
    have : Algebra.EssFiniteType k (FractionRing R) :=
      Algebra.EssFiniteType.comp k R _
    have h1 : Algebra.FormallySmooth k (FractionRing R) := inferInstance
    have e1 : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
      ext x; simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    haveI : IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R) := by
      rw [e1]; infer_instance
    let e : FractionRing R ≃ₐ[k] Localization.AtPrime (⊥ : Ideal R) :=
      (IsLocalization.algEquiv (⊥ : Ideal R).primeCompl (FractionRing R) (Localization.AtPrime (⊥ : Ideal R))).restrictScalars k
    exact Algebra.FormallySmooth.of_equiv e
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal R)
  exact ⟨f, by simpa using hf, hs⟩

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct KLOS.Neron.Spec

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- `A ⊗_k R → A ⊗_k Ω` induced by `ω : R → Ω`. -/
def tensorMapHom {R Ω : Type u} [CommRing R] [Algebra k R] [CommRing Ω] [Algebra k Ω]
    (ω : R →ₐ[k] Ω) : TensorProduct k A R →+* TensorProduct k A Ω :=
  (Algebra.TensorProduct.map (AlgHom.id k A) ω).toRingHom

theorem tensorMapHom_comp_algebraMap {R Ω : Type u} [CommRing R] [Algebra k R] [CommRing Ω]
    [Algebra k Ω] (ω : R →ₐ[k] Ω) :
    (tensorMapHom (A := A) ω).comp (algebraMap A (TensorProduct k A R)) =
      algebraMap A (TensorProduct k A Ω) := by
  ext x
  simp [tensorMapHom]

/-- Spreading out a point to a finitely generated subalgebra. -/
theorem spread_fg {Ω : Type u} [Field Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [LocallyOfFinitePresentation J.hom]
    (s : PtsAt J (algebraMap A (TensorProduct k A Ω))) :
    ∃ (S : FGSub k Ω) (s' : PtsAt J (algebraMap A (TensorProduct k A S.1))),
      s = PtsAt.map J (tensorMapHom (A := A) (R := S.1) (Ω := Ω) S.1.val) (tensorMapHom_comp_algebraMap _) s' := by
  obtain ⟨i, g, h1, h2⟩ := spread_core J s
  refine ⟨i.unop, Over.homMk g h2, ?_⟩
  apply Over.OverMorphism.ext
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, Over.homMk_left, ptsHom]
  rw [← h1]
  rfl

/-- **N1 (spreading out), proved.** `k` of characteristic `0`, `J → Spec A` locally of finite
presentation. Every `s ∈ J(A ⊗_k Ω)` comes from `J(A ⊗_k R)` for a smooth `k`-domain `R` with a
`k`-algebra map `ω : R → Ω` (`R` is a localization of a finitely generated subalgebra of `Ω`). -/
theorem exists_spreading_out_pts [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [LocallyOfFinitePresentation J.hom]
    (s : PtsAt J (algebraMap A (TensorProduct k A Ω))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsDomain R) (_ : Algebra.Smooth k R)
      (ω : R →ₐ[k] Ω) (_ : Function.Injective ω)
      (s' : PtsAt J (algebraMap A (TensorProduct k A R))),
      s = PtsAt.map J (tensorMapHom (A := A) ω) (tensorMapHom_comp_algebraMap _) s' := by
  obtain ⟨S, s', hs⟩ := spread_fg J s
  haveI : IsDomain S.1 := inferInstance
  haveI : Algebra.FiniteType k S.1 := Subalgebra.fg_iff_finiteType _ |>.mp S.2
  obtain ⟨f, hf, hsm⟩ := exists_smooth_away k S.1
  let R := Localization.Away f
  have hu : IsUnit (S.1.val f) := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    exact hf (Subtype.ext (by simpa using h0))
  have hcomm : ∀ r : k, (IsLocalization.Away.lift f hu : R →+* Ω) (algebraMap k R r) =
      algebraMap k Ω r := by
    intro r
    rw [IsScalarTower.algebraMap_apply k S.1 R r, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp
  let ω : R →ₐ[k] Ω := { IsLocalization.Away.lift f hu with commutes' := hcomm }
  let ρ' : S.1 →ₐ[k] R := IsScalarTower.toAlgHom k S.1 R
  have hωρ : ω.comp ρ' = S.1.val := by
    ext x
    show (IsLocalization.Away.lift f hu : R →+* Ω) (algebraMap S.1 R x) = _
    rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
    rfl
  haveI : IsDomain R := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  have hωinj : Function.Injective ω := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers f) z
    have h1 : ω (z * algebraMap S.1 R y) = ω (algebraMap S.1 R x) := by rw [hxy]
    have h2 : ω (algebraMap S.1 R x) = S.1.val x := by
      change (IsLocalization.Away.lift f hu : R →+* Ω) (algebraMap S.1 R x) = _
      rw [IsLocalization.Away.lift, IsLocalization.lift_eq]; rfl
    rw [map_mul, hz, zero_mul, h2] at h1
    have hx : x = 0 := Subtype.ext (by simpa using h1.symm)
    have h3 : z * algebraMap S.1 R y = 0 := by
      rw [show (algebraMap S.1 R ↑y) = algebraMap S.1 R y from rfl] at hxy ⊢
      simp [hxy, hx]
    have hy : (algebraMap S.1 R y) ≠ 0 := by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn]
      simp only [map_pow]
      exact pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit f).ne_zero
    exact (mul_eq_zero.mp h3).resolve_right hy
  refine ⟨R, inferInstance, inferInstance, inferInstance, hsm, ω, hωinj,
    PtsAt.map J (tensorMapHom (A := A) ρ') (tensorMapHom_comp_algebraMap _) s', ?_⟩
  rw [hs, PtsAt.map_map]
  refine PtsAt.map_congr J ?_ _ _ s'
  have e := Algebra.TensorProduct.map_comp (AlgHom.id k A) (AlgHom.id k A) ω ρ'
  rw [AlgHom.comp_id] at e
  calc tensorMapHom (A := A) S.1.val = tensorMapHom (A := A) (ω.comp ρ') := by rw [hωρ]
    _ = _ := congrArg AlgHom.toRingHom e

end KLOS.Descent
end
