module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Primes of `κ ⊗_{𝔽_p} 𝔽_{p²}` (algebraic core of `baseChange_fibre`)

For a finite field `κ` over `𝔽_p`, the ring `A = κ ⊗_{𝔽_p} 𝔽_{p²}` has exactly two primes, each with
residue field `κ`, if `2 ∣ [κ : 𝔽_p]`, and exactly one prime, with residue field of degree `2`
over `κ` (namely `A` itself), otherwise.
-/

@[expose] public noncomputable section

open TensorProduct Module

namespace DirichletWeylBound.CharSum.NoStableLine

variable (p : ℕ) [Fact p.Prime] (κ : Type*) [Field κ] [Algebra (ZMod p) κ] [Finite κ]

/-- `κ ⊗_{𝔽_p} 𝔽_{p²}`. -/
abbrev TA : Type _ := κ ⊗[ZMod p] GaloisField p 2

instance : Module.Finite (ZMod p) κ := Module.Finite.of_finite

theorem finrank_TA : finrank κ (TA p κ) = 2 := by
  rw [Module.finrank_baseChange]; exact GaloisField.finrank p two_ne_zero

variable {p κ}

theorem TA_quot_finrank_le (P : Ideal (TA p κ)) : finrank κ (TA p κ ⧸ P) ≤ 2 := by
  have h := LinearMap.finrank_range_le (Ideal.Quotient.mkₐ κ P).toLinearMap
  have h2 := finrank_TA p κ
  have hs : LinearMap.range (Ideal.Quotient.mkₐ κ P).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective κ P)
  rw [hs, finrank_top] at h
  omega

theorem TA_isMaximal (P : Ideal (TA p κ)) [P.IsPrime] : P.IsMaximal := by
  haveI : Module.Finite κ (TA p κ ⧸ P) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ κ P).toLinearMap (Ideal.Quotient.mkₐ_surjective κ P)
  haveI : Finite (TA p κ ⧸ P) := Module.finite_of_finite κ
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

theorem TA_two_dvd (P : Ideal (TA p κ)) [P.IsPrime] :
    2 ∣ finrank (ZMod p) κ * finrank κ (TA p κ ⧸ P) := by
  haveI : Module.Finite κ (TA p κ ⧸ P) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ κ P).toLinearMap (Ideal.Quotient.mkₐ_surjective κ P)
  haveI : Finite (TA p κ ⧸ P) := Module.finite_of_finite κ
  haveI : P.IsMaximal := TA_isMaximal P
  letI : Field (TA p κ ⧸ P) := Ideal.Quotient.field P
  let g : GaloisField p 2 →ₐ[ZMod p] (TA p κ ⧸ P) :=
    (Ideal.Quotient.mkₐ (ZMod p) P).comp Algebra.TensorProduct.includeRight
  have h := (FiniteField.nonempty_algHom_iff_finrank_dvd (F := ZMod p) (K := GaloisField p 2)
    (L := TA p κ ⧸ P)).mp ⟨g⟩
  rwa [GaloisField.finrank p two_ne_zero, ← Module.finrank_mul_finrank (ZMod p) κ] at h

theorem TA_quot_finrank_pos (P : Ideal (TA p κ)) [P.IsPrime] : 0 < finrank κ (TA p κ ⧸ P) := by
  haveI : Module.Finite κ (TA p κ ⧸ P) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ κ P).toLinearMap (Ideal.Quotient.mkₐ_surjective κ P)
  haveI : P.IsMaximal := TA_isMaximal P
  letI : Field (TA p κ ⧸ P) := Ideal.Quotient.field P
  exact Module.finrank_pos

theorem TA_eq_bot_of_finrank_eq_two (P : Ideal (TA p κ)) (h : finrank κ (TA p κ ⧸ P) = 2) :
    P = ⊥ := by
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (Ideal.Quotient.mkₐ κ P).toLinearMap) (by rw [h, finrank_TA])).mpr
    (Ideal.Quotient.mkₐ_surjective κ P)
  rw [eq_bot_iff]
  intro x hx
  exact hinj (a₁ := x) (a₂ := 0) (by simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hx))

/-- Odd degree: `κ ⊗ 𝔽_{p²}` has a single prime `⊥`, residue degree `2`. -/
theorem TA_odd (hd : ¬ 2 ∣ finrank (ZMod p) κ) :
    Nat.card (PrimeSpectrum (TA p κ)) = 1 ∧
      ∀ P : PrimeSpectrum (TA p κ), finrank κ (TA p κ ⧸ P.asIdeal) = 2 := by
  have key : ∀ P : PrimeSpectrum (TA p κ), finrank κ (TA p κ ⧸ P.asIdeal) = 2 := by
    intro P
    have h1 := TA_two_dvd P.asIdeal
    have h2 := TA_quot_finrank_le P.asIdeal
    have h3 := TA_quot_finrank_pos P.asIdeal
    have h4 : 2 ∣ finrank κ (TA p κ ⧸ P.asIdeal) :=
      ((Nat.prime_two.dvd_mul).mp h1).resolve_left hd
    have := Nat.le_of_dvd h3 h4
    omega
  refine ⟨?_, key⟩
  haveI : Nontrivial (TA p κ) := Module.nontrivial_of_finrank_pos (R := κ)
    (by rw [finrank_TA]; norm_num)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TA p κ)
  haveI : Nonempty (PrimeSpectrum (TA p κ)) := ⟨⟨m, hm.isPrime⟩⟩
  haveI : Subsingleton (PrimeSpectrum (TA p κ)) :=
    ⟨fun P Q => PrimeSpectrum.ext
      ((TA_eq_bot_of_finrank_eq_two _ (key P)).trans (TA_eq_bot_of_finrank_eq_two _ (key Q)).symm)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- Even degree: `κ ⊗ 𝔽_{p²} ≅ κ × κ`. -/
theorem TA_equivProd (hd : 2 ∣ finrank (ZMod p) κ) : Nonempty (TA p κ ≃ₐ[κ] κ × κ) := by
  have hdvd : finrank (ZMod p) (GaloisField p 2) ∣ finrank (ZMod p) κ := by
    rwa [GaloisField.finrank p two_ne_zero]
  have hcard : Nat.card (GaloisField p 2 →ₐ[ZMod p] κ) = 2 :=
    (FiniteField.natCard_algHom_of_finrank_dvd hdvd).trans (GaloisField.finrank p two_ne_zero)
  haveI : Finite (GaloisField p 2 →ₐ[ZMod p] κ) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Nontrivial (GaloisField p 2 →ₐ[ZMod p] κ) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g1, g2, hne⟩ := exists_pair_ne (GaloisField p 2 →ₐ[ZMod p] κ)
  obtain ⟨b, hb⟩ : ∃ b, g1 b ≠ g2 b := by
    by_contra h
    push Not at h
    exact hne (AlgHom.ext h)
  have hb' : g1 b - g2 b ≠ 0 := sub_ne_zero.mpr hb
  let φ1 : TA p κ →ₐ[κ] κ := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id κ κ) g1
  let φ2 : TA p κ →ₐ[κ] κ := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id κ κ) g2
  let Φ : TA p κ →ₐ[κ] κ × κ := φ1.prod φ2
  have hsurj : Function.Surjective Φ := by
    rintro ⟨u, v⟩
    refine ⟨((u - v) / (g1 b - g2 b)) • ((1 : κ) ⊗ₜ[ZMod p] b) +
      (u - (u - v) / (g1 b - g2 b) * g1 b) • (1 : TA p κ), ?_⟩
    have h1 : φ1 ((1 : κ) ⊗ₜ[ZMod p] b) = g1 b := by simp [φ1]
    have h2 : φ2 ((1 : κ) ⊗ₜ[ZMod p] b) = g2 b := by simp [φ2]
    refine Prod.ext ?_ ?_
    · show φ1 _ = u
      simp only [map_add, map_smul, h1, map_one, smul_eq_mul]
      ring
    · show φ2 _ = v
      simp only [map_add, map_smul, h2, map_one, smul_eq_mul]
      field_simp
      ring
  have hfr : finrank κ (TA p κ) = finrank κ (κ × κ) := by
    rw [finrank_TA]; simp [Module.finrank_prod]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hfr).mpr hsurj
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩

/-- Even degree: `κ ⊗ 𝔽_{p²}` has two primes, each with residue field `κ`. -/
theorem TA_even (hd : 2 ∣ finrank (ZMod p) κ) :
    Nat.card (PrimeSpectrum (TA p κ)) = 2 ∧
      ∀ P : PrimeSpectrum (TA p κ), finrank κ (TA p κ ⧸ P.asIdeal) = 1 := by
  obtain ⟨e⟩ := TA_equivProd hd
  have key : ∀ P : PrimeSpectrum (TA p κ), finrank κ (TA p κ ⧸ P.asIdeal) = 1 := by
    intro P
    have h2 := TA_quot_finrank_le P.asIdeal
    have h3 := TA_quot_finrank_pos P.asIdeal
    by_contra hne
    have hbot := TA_eq_bot_of_finrank_eq_two P.asIdeal (by omega)
    have hprime := P.isPrime
    rw [hbot] at hprime
    have hmul : e.symm (1, 0) * e.symm (0, 1) ∈ (⊥ : Ideal (TA p κ)) := by
      rw [← map_mul, Ideal.mem_bot]
      simp
    rcases hprime.mem_or_mem hmul with h | h
    · have := e.symm.injective ((Ideal.mem_bot.mp h).trans (map_zero e.symm).symm)
      simp at this
    · have := e.symm.injective ((Ideal.mem_bot.mp h).trans (map_zero e.symm).symm)
      simp at this
  refine ⟨?_, key⟩
  have h1 : Nat.card (PrimeSpectrum (TA p κ)) = Nat.card (PrimeSpectrum (κ × κ)) :=
    Nat.card_congr (PrimeSpectrum.comapEquiv e.toRingEquiv).toEquiv
  rw [h1, Nat.card_congr (PrimeSpectrum.primeSpectrumProd κ κ), Nat.card_sum]
  simp

end DirichletWeylBound.CharSum.NoStableLine
