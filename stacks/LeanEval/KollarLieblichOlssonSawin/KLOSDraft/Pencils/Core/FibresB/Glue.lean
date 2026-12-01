module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Consts

set_option maxSynthPendingDepth 3

/-!
# Glue for `horizontal_dense` (cluster P-core)

For an affine open `U` of `X`, the local rings `𝒪_{X,x}` (`x ∈ U`) are localizations of `Γ(X, U)`,
seen inside `K(X)` through `germToFunctionField`; this translates the algebraic statement
`finite_exceptional_places` into geometry.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FibresB

variable {X : Scheme.{u}} [IsIntegral X]

/-- Membership in `𝒪_{X,x}` for `x` in an affine open `U`, in terms of `Γ(X, U)`. -/
theorem mem_range_stalk_iff {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (x : X)
    (hx : x ∈ U) (a : X.functionField) :
    a ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range ↔
      ∃ s t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        a * X.germToFunctionField U t = X.germToFunctionField U s := by
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  have hg : ∀ s : Γ(X, U), algebraMap (X.presheaf.stalk x) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk x) s) = X.germToFunctionField U s := fun s =>
    Scheme.algebraMap_germ_eq_germToFunctionField X (U := U) hx s
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl b
    refine ⟨s, t, t.2, ?_⟩
    rw [← hg, ← hg, ← map_mul, IsLocalization.mk'_spec]
  · rintro ⟨s, t, ht, h⟩
    have hu : IsUnit (algebraMap Γ(X, U) (X.presheaf.stalk x) t) :=
      IsLocalization.map_units _ (⟨t, ht⟩ : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    refine ⟨IsLocalization.mk' (X.presheaf.stalk x) s
      (⟨t, ht⟩ : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl), ?_⟩
    have ht0 : X.germToFunctionField U t ≠ 0 := by
      rw [← hg]
      exact (hu.map _).ne_zero
    apply mul_right_cancel₀ ht0
    rw [h, ← hg, ← hg, ← map_mul, IsLocalization.mk'_spec]

theorem primeIdealOf_fromSpec {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) (hp : hU.fromSpec p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec p, hp⟩ = p :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)

theorem fromSpec_mem {U : X.Opens} (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

theorem specializes_fromSpec {U : X.Opens} (hU : IsAffineOpen U) {y : X} (hy : y ∈ U)
    (p : PrimeSpectrum Γ(X, U)) (h : (hU.primeIdealOf ⟨y, hy⟩).asIdeal ≤ p.asIdeal) :
    y ⤳ hU.fromSpec p := by
  have h1 : hU.primeIdealOf ⟨y, hy⟩ ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).1 h
  have h2 := h1.map hU.fromSpec.continuous
  rwa [hU.fromSpec_primeIdealOf] at h2

end KLOS.FibresB

end
