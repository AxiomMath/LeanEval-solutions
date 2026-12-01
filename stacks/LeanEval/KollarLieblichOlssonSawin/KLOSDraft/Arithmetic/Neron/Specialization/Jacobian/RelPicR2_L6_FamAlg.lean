module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL4AuxAlg

set_option maxSynthPendingDepth 3

/-!
# L6 (family): a field point of a ring étale over a regular domain factors through a regular domain

Generalisation of `exists_domain_factor` (Dedekind base) to a regular domain base `A₀`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.Neron.Spec.R2.L4Aux in
theorem exists_domain_factor_reg {A₀ : Type u} [CommRing A₀] [IsDomain A₀] [IsRegularRing A₀]
    (R : Type u) [CommRing R] [Algebra A₀ R] [Algebra.Etale A₀ R] {L : Type u} [Field L]
    (γ : R →+* L) :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsRegularRing D) (_ : Algebra A₀ D)
      (_ : Algebra.FiniteType A₀ D) (q : R →ₐ[A₀] D) (γ' : D →+* L),
      Function.Surjective q ∧ γ'.comp q.toRingHom = γ ∧ Function.Injective (algebraMap A₀ D) := by
  haveI : IsRegularRing R := Algebra.isRegularRing_of_smooth A₀ R
  haveI : (RingHom.ker γ).IsPrime := RingHom.ker_isPrime γ
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ RingHom.ker γ)
  haveI : 𝔭.IsPrime := h𝔭.1.1
  haveI : Algebra.FiniteType A₀ R := inferInstance
  have hflat : Module.Flat A₀ R := inferInstance
  have hcomap : 𝔭.comap (algebraMap A₀ R) = ⊥ := by
    haveI : 𝔭.LiesOver (𝔭.under A₀) := ⟨rfl⟩
    obtain ⟨P, hP, hPp, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := A₀) (S := R)
      (p := ⊥) (q := 𝔭.under A₀) 𝔭 bot_le
    have h2 : 𝔭 ≤ P := h𝔭.2 ⟨hPp, (bot_le : (⊥ : Ideal R) ≤ P)⟩ hP
    have h3 : P.under A₀ = ⊥ := hPo.over.symm
    exact le_bot_iff.1 (h3 ▸ Ideal.comap_mono h2)
  refine ⟨R ⧸ 𝔭, inferInstance, Ideal.Quotient.isDomain 𝔭, isRegularRing_quotient_minimalPrime R 𝔭 h𝔭,
    inferInstance, Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A₀ 𝔭) Ideal.Quotient.mk_surjective,
    Ideal.Quotient.mkₐ A₀ 𝔭, Ideal.Quotient.lift 𝔭 γ (fun x hx => hle hx), Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · ext x
    exact Ideal.Quotient.lift_mk (I := 𝔭) (f := γ) (H := fun x hx => hle hx) (a := x)
  · intro x y hxy
    have : algebraMap A₀ R (x - y) ∈ 𝔭 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.2 hxy
    have h4 : x - y ∈ 𝔭.comap (algebraMap A₀ R) := this
    rw [hcomap] at h4
    exact sub_eq_zero.1 h4

end KLOS.Neron.Spec.R2.L6

end
