module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A criterion for `B / 𝔭 B` to be a field (helper for node HG, `Hilbert.lean`)

Let `A` be a `k`-algebra with a `k`-point `φ : A →ₐ[k] k` (`𝔭 = ker φ`) and `B` an integral
`A`-algebra, faithful over `A`.  If `θ ∈ B` and `d ∈ A` with `φ d ≠ 0` satisfy `d • B ⊆ A[θ]`, and
`Q ∈ A[Y]` annihilates `θ` with `φ(Q) ∈ k[Y]` irreducible, then `𝔭 B` is a maximal ideal of `B`.
(The fibre `B/𝔭B` is a quotient of the field `k[Y]/(φ Q)`, and it is nonzero by lying over.)
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Neron.Spec.Proofs

theorem map_ker_isMaximal {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] (φ : A →ₐ[k] k) (θ : B) (d : A)
    (hd : φ d ≠ 0) (hdB : ∀ b : B, d • b ∈ Algebra.adjoin A {θ}) (Q : A[X])
    (hQθ : Polynomial.aeval θ Q = 0) (hQ : Irreducible (Q.map φ.toRingHom)) :
    (Ideal.map (algebraMap A B) (RingHom.ker φ.toRingHom)).IsMaximal := by
  set I := Ideal.map (algebraMap A B) (RingHom.ker φ.toRingHom) with hI
  have hker : ∀ α : A, α - algebraMap k A (φ α) ∈ RingHom.ker φ.toRingHom := by
    intro α
    simp [RingHom.mem_ker]
  have hmk : ∀ α : A, Ideal.Quotient.mk I (algebraMap A B α) =
      Ideal.Quotient.mk I (algebraMap A B (algebraMap k A (φ α))) := by
    intro α
    rw [Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem (algebraMap A B) (hker α)
  have hprime : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hne : I ≠ ⊤ := by
    have hinj : (⊥ : Ideal B).under A ≤ RingHom.ker φ.toRingHom := by
      intro a ha
      have : algebraMap A B a = 0 := by simpa [Ideal.under] using ha
      have : a = 0 := (FaithfulSMul.algebraMap_injective A B) (by simpa using this)
      simp [this]
    obtain ⟨Q', -, hQ'prime, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (RingHom.ker φ.toRingHom) (⊥ : Ideal B) hinj
    intro htop
    have : I ≤ Q' := by
      rw [hI, Ideal.map_le_iff_le_comap]
      exact hQ'.ge
    exact hQ'prime.ne_top (top_le_iff.mp (htop ▸ this))
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  let c : k →+* B ⧸ I :=
    (Ideal.Quotient.mk I).comp ((algebraMap A B).comp (algebraMap k A))
  let Φ : k[X] →+* B ⧸ I := Polynomial.eval₂RingHom c (Ideal.Quotient.mk I θ)
  have hΦ : ∀ g : A[X], Ideal.Quotient.mk I (Polynomial.aeval θ g) = Φ (g.map φ.toRingHom) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
        Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      rw [show Ideal.Quotient.mk I (algebraMap A B a) = c (φ a) from hmk a]
      rfl
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, hg⟩ := (Algebra.adjoin_singleton_eq_range_aeval A θ ▸ hdB b : d • b ∈
      (Polynomial.aeval θ : A[X] →ₐ[A] B).range)
    have h1 : Ideal.Quotient.mk I (d • b) = c (φ d) * Ideal.Quotient.mk I b := by
      rw [Algebra.smul_def, map_mul, hmk d]; rfl
    refine ⟨Polynomial.C (φ d)⁻¹ * g.map φ.toRingHom, ?_⟩
    rw [map_mul, ← hΦ, show (Polynomial.aeval θ) g = d • b from hg, h1, ← mul_assoc]
    have : Φ (Polynomial.C (φ d)⁻¹) = c (φ d)⁻¹ := by simp [Φ]
    rw [this, ← map_mul]
    simp [hd]
  have hker0 : Φ (Q.map φ.toRingHom) = 0 := by rw [← hΦ, hQθ, map_zero]
  have hmax : (Ideal.span {Q.map φ.toRingHom}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hQ
  have hle : Ideal.span {Q.map φ.toRingHom} ≤ RingHom.ker Φ := by
    rw [Ideal.span_le]; simpa [RingHom.mem_ker] using hker0
  have hkerne : RingHom.ker Φ ≠ ⊤ := RingHom.ker_ne_top Φ
  have heq : RingHom.ker Φ = Ideal.span {Q.map φ.toRingHom} :=
    ((hmax.eq_of_le hkerne hle)).symm
  have hkmax : (RingHom.ker Φ).IsMaximal := heq ▸ hmax
  have hfield : IsField (B ⧸ I) := by
    have e := RingHom.quotientKerEquivOfSurjective hsurj
    exact e.symm.toMulEquiv.isField (Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mp hkmax)
  exact Ideal.Quotient.maximal_of_isField I hfield

end KLOS.Neron.Spec.Proofs

end
