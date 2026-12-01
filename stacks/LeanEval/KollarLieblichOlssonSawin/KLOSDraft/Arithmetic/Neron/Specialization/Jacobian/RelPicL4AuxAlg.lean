module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Gen

set_option maxSynthPendingDepth 3

/-!
# Algebra lemmas for `RelPicL4Aux`: regular quotients by minimal primes and field points of étale algebras
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct

universe u

namespace KLOS.Neron.Spec.R2.L4Aux

section Alg

/-- **(Algebra, sub-lemma)** For a regular ring `R` and a minimal prime `𝔭`, `R/𝔭` is regular
(`R_Q` is a regular local ring, hence a domain, so `𝔭 R_Q = 0` and `(R/𝔭)_Q = R_Q`). -/
theorem isRegularRing_quotient_minimalPrime (R : Type u) [CommRing R] [IsRegularRing R]
    (𝔭 : Ideal R) (h𝔭 : 𝔭 ∈ minimalPrimes R) : haveI := h𝔭.1.1; IsRegularRing (R ⧸ 𝔭) := by
  haveI : 𝔭.IsPrime := h𝔭.1.1
  haveI : IsNoetherianRing (R ⧸ 𝔭) := inferInstance
  refine ⟨fun q hq => ?_⟩
  set Q : Ideal R := q.comap (Ideal.Quotient.mk 𝔭) with hQ
  haveI hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have h𝔭Q : 𝔭 ≤ Q := fun x hx => by
    show Ideal.Quotient.mk 𝔭 x ∈ q
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact q.zero_mem
  haveI := IsRegularRing.isRegularLocalRing_localization Q
  haveI : IsDomain (Localization.AtPrime Q) := IsRegularLocalRing.isDomain _
  -- `𝔭` dies in `R_Q`
  have hdie : ∀ r ∈ 𝔭, ∃ t : R, t ∉ Q ∧ t * r = 0 := by
    intro r hr
    set P₀ : Ideal R := (⊥ : Ideal (Localization.AtPrime Q)).comap (algebraMap R _) with hP₀
    haveI : P₀.IsPrime := Ideal.comap_isPrime _ _
    have h1 : P₀ ≤ 𝔭 := by
      intro x hx
      have hx' : algebraMap R (Localization.AtPrime Q) x = 0 := hx
      obtain ⟨⟨t, ht⟩, hxt⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl
        (Localization.AtPrime Q) x).1 hx'
      have ht𝔭 : t ∉ 𝔭 := fun h => ht (h𝔭Q h)
      have : t * x ∈ 𝔭 := by simp only at hxt; rw [hxt]; exact 𝔭.zero_mem
      exact ((Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left ht𝔭)
    have h2 : 𝔭 ≤ P₀ := h𝔭.2 ⟨inferInstance, bot_le⟩ h1
    have := h2 hr
    have hx' : algebraMap R (Localization.AtPrime Q) r = 0 := this
    obtain ⟨⟨t, ht⟩, hxt⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl
        (Localization.AtPrime Q) r).1 hx'
    exact ⟨t, ht, hxt⟩
  letI : Algebra R (Localization.AtPrime q) :=
    ((algebraMap (R ⧸ 𝔭) (Localization.AtPrime q)).comp (Ideal.Quotient.mk 𝔭)).toAlgebra
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) Q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      exact IsLocalization.map_units (Localization.AtPrime q)
        (⟨Ideal.Quotient.mk 𝔭 s, hs⟩ : q.primeCompl)
    · intro z
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective b.1
      have hsQ : s ∈ Q.primeCompl := by
        have := b.2; rw [← hs] at this; exact this
      refine ⟨(r, ⟨s, hsQ⟩), ?_⟩
      have := IsLocalization.mk'_spec (Localization.AtPrime q) (Ideal.Quotient.mk 𝔭 r) b
      rw [← hs] at this
      exact this
    · intro x y hxy
      have hxy' : algebraMap (R ⧸ 𝔭) (Localization.AtPrime q) (Ideal.Quotient.mk 𝔭 x) =
          algebraMap (R ⧸ 𝔭) (Localization.AtPrime q) (Ideal.Quotient.mk 𝔭 y) := hxy
      obtain ⟨⟨c, hc⟩, hcxy⟩ := (IsLocalization.eq_iff_exists q.primeCompl
        (Localization.AtPrime q)).1 hxy'
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsQ : s ∉ Q := hc
      have : s * (x - y) ∈ 𝔭 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, mul_sub, map_sub, map_mul, map_mul]
        exact sub_eq_zero.2 hcxy
      have hxy𝔭 : x - y ∈ 𝔭 :=
        (Ideal.IsPrime.mem_or_mem inferInstance this).resolve_left (fun h => hsQ (h𝔭Q h))
      obtain ⟨t, ht, htxy⟩ := hdie _ hxy𝔭
      exact ⟨⟨t, ht⟩, by simpa [mul_sub, sub_eq_zero] using htxy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime q)).toRingEquiv

/-- **(Algebra)** A field point of a ring `R` étale over a Dedekind domain `A₀` factors through
`D = R/𝔭`, `𝔭` a minimal prime: a regular domain of finite type over `A₀` into which `A₀` injects. -/
theorem exists_domain_factor {A₀ : Type u} [CommRing A₀] [IsDedekindDomain A₀]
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

end Alg

end KLOS.Neron.Spec.R2.L4Aux

end
