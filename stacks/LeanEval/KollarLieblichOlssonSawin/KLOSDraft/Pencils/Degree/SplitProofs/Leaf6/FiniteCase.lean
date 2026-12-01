module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Field
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.PrimesOver
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# Fibre cardinality bound in the finite case

Part of leaf 6 of the splitting argument. For a finite dominant morphism `π : T ⟶ S` of integral
schemes with `S` affine and normal, every fibre has at most `[K(T) : K(S)]` points. Affine fibres
are identified with primes of `Γ(T, ⊤)` lying over a prime of `Γ(S, ⊤)`, and the count is
bounded by the number of primes over a prime from `PrimesOver`.

## Main results
* `KLOS.Split.L6.ncard_fibre_eq_primes` : for affine `S`, `T`, fibre cardinality equals that of the set of
  primes of `Γ(T, ⊤)` over the prime of `t`.
* `KLOS.Split.L6.ncard_fibre_le_fieldDeg_finite` : `(π ⁻¹' {t}).ncard ≤ fieldDeg π hdom`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.L6

theorem bij_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) : Function.Bijective e.hom := by
  have := (Scheme.homeoOfIso e).bijective
  rwa [Scheme.coe_homeoOfIso] at this

/-- Fibres of a morphism of affine schemes correspond to primes of `Γ(T,⊤)` over a prime. -/
theorem ncard_fibre_eq_primes {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (π : T ⟶ S) (t : S) :
    (π ⁻¹' {t}).ncard =
      {q : Ideal Γ(T, ⊤) | q.IsPrime ∧
        q.comap π.appTop.hom = (S.isoSpec.hom t).asIdeal}.ncard := by
  have key : ∀ x : T, S.isoSpec.hom (π x) =
      PrimeSpectrum.comap π.appTop.hom (T.isoSpec.hom x) := by
    intro x
    have := congrArg (fun g => g x) (Scheme.isoSpec_hom_naturality π)
    exact this.symm
  have hinj : Function.Injective (fun x : T => (T.isoSpec.hom x).asIdeal) := by
    intro x y hxy
    have : T.isoSpec.hom x = T.isoSpec.hom y := PrimeSpectrum.ext hxy
    exact (bij_of_iso T.isoSpec).1 this
  have himg : {q : Ideal Γ(T, ⊤) | q.IsPrime ∧
        q.comap π.appTop.hom = (S.isoSpec.hom t).asIdeal} =
      (fun x : T => (T.isoSpec.hom x).asIdeal) '' (π ⁻¹' {t}) := by
    ext q
    constructor
    · rintro ⟨hq, hqc⟩
      obtain ⟨x, hx⟩ := (bij_of_iso T.isoSpec).2 ⟨q, hq⟩
      refine ⟨x, ?_, by simp [hx]⟩
      have h1 := key x
      rw [hx] at h1
      have h2 : S.isoSpec.hom (π x) = S.isoSpec.hom t := by
        rw [h1]; exact PrimeSpectrum.ext hqc
      exact (bij_of_iso S.isoSpec).1 h2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(T.isoSpec.hom x).isPrime, ?_⟩
      have h1 := key x
      have : π x = t := hx
      rw [this] at h1
      rw [h1]; rfl
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- Finite integral case: the fibres of a finite dominant morphism of integral schemes onto a
normal affine integral scheme have at most `[K(T):K(S)]` points. -/
theorem ncard_fibre_le_fieldDeg_finite {S T : Scheme.{u}} [IsIntegral S] [IsIntegral T]
    [IsNormal S] [IsAffine S] (π : T ⟶ S) [IsFinite π]
    (hdom : π (genericPoint T) = genericPoint S) (t : S) :
    (π ⁻¹' {t}).ncard ≤ fieldDeg π hdom := by
  haveI : IsAffine T := isAffine_of_isAffineHom π
  rw [ncard_fibre_eq_primes π t]
  haveI : IsDomain Γ(S, ⊤) := IsIntegral.component_integral ⊤
  haveI : IsDomain Γ(T, ⊤) := IsIntegral.component_integral ⊤
  haveI : IsIntegrallyClosed Γ(S, ⊤) :=
    (isNormal_iff_forall_affineOpen_normal S).mp ‹_› ⟨⊤, isAffineOpen_top S⟩ inferInstance
  letI : Algebra Γ(S, ⊤) Γ(T, ⊤) := π.appTop.hom.toAlgebra
  haveI : Module.Finite Γ(S, ⊤) Γ(T, ⊤) := π.finite_appTop
  haveI : IsFractionRing Γ(S, ⊤) S.functionField :=
    functionField_isFractionRing_of_isAffineOpen S ⊤ (isAffineOpen_top S)
  haveI : IsFractionRing Γ(T, ⊤) T.functionField :=
    functionField_isFractionRing_of_isAffineOpen T ⊤ (isAffineOpen_top T)
  letI : Algebra S.functionField T.functionField := (fieldHom π hdom).toAlgebra
  letI : Algebra Γ(S, ⊤) T.functionField :=
    ((fieldHom π hdom).comp (algebraMap Γ(S, ⊤) S.functionField)).toAlgebra
  haveI : IsScalarTower Γ(S, ⊤) S.functionField T.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : Nonempty (π ⁻¹ᵁ (⊤ : S.Opens)) := nonempty_preimage_of_dominant π hdom ⊤ (by simp)
  haveI : IsScalarTower Γ(S, ⊤) Γ(T, ⊤) T.functionField :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      exact fieldHom_germToFunctionField π hdom ⊤ a)
  haveI : FaithfulSMul Γ(S, ⊤) Γ(T, ⊤) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    have h1 : Function.Injective (algebraMap Γ(S, ⊤) T.functionField) :=
      (fieldHom π hdom).injective.comp (IsFractionRing.injective Γ(S, ⊤) S.functionField)
    rw [IsScalarTower.algebraMap_eq Γ(S, ⊤) Γ(T, ⊤) T.functionField] at h1
    exact Function.Injective.of_comp h1
  haveI : (S.isoSpec.hom t).asIdeal.IsPrime := (S.isoSpec.hom t).isPrime
  exact ncard_primesOver_le_finrank (K := S.functionField) (L := T.functionField)
    (S.isoSpec.hom t).asIdeal

end KLOS.Split.L6

end
