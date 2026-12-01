module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalAlg.Loc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalAlg.Support
public import Mathlib.RingTheory.LocalRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Length multiplicativity in a local ring

Let `R` be a Noetherian local ring, `J` an ideal with prime radical `P ≠ 𝔪`, and `g ∈ 𝔪` a
nonzerodivisor on `R/J`. If `R/(P, g)` has finite length, then
`ℓ(R/(J, g)) = ℓ(R_P/J R_P) · ℓ(R/(P, g))`. This local algebra is the core of the divisor
multiplicity computation in the numerical part of the KLOS linkage chain.

## Main results
* `KLOS.CoreProof.support_eq_of_radical` : if `√J = P` then `Supp (R/J) = V(P)`.
* `KLOS.CoreProof.length_eq_mul_of_finite` : the length formula above.
-/

@[expose] public noncomputable section

open AlgebraicGeometry

namespace KLOS.CoreProof

section
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  (J : Ideal R) (g : R) (P : Ideal R) [P.IsPrime]

theorem support_eq_of_radical (hJP : J.radical = P) :
    Module.support R (R ⧸ J) = PrimeSpectrum.zeroLocus (P : Set R) := by
  rw [support_quotient_ideal, ← hJP, PrimeSpectrum.zeroLocus_radical]

/-- Key finite case. -/
theorem length_eq_mul_of_finite (hJP : J.radical = P)
    (hPm : P ≠ IsLocalRing.maximalIdeal R) (hg : IsSMulRegular (R ⧸ J) g)
    (hgm : g ∈ IsLocalRing.maximalIdeal R)
    (hfin : Module.length R (R ⧸ (P ⊔ Ideal.span {g})) ≠ ⊤) :
    Module.length R (R ⧸ (J ⊔ Ideal.span {g})) =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) *
      Module.length R (R ⧸ (P ⊔ Ideal.span {g})) := by
  classical
  have hJP' : J ≤ P := hJP ▸ Ideal.le_radical
  have hZ : PrimeSpectrum.zeroLocus (J : Set R) = PrimeSpectrum.zeroLocus (P : Set R) := by
    rw [← hJP, PrimeSpectrum.zeroLocus_radical]
  have hQ : Module.supportDim R (QuotSMulTop g (R ⧸ J)) ≤ 0 := by
    have hs : Module.support R (QuotSMulTop g (R ⧸ J)) ⊆
        Module.support R (R ⧸ (P ⊔ Ideal.span {g})) := by
      rw [(quotSMulTopQuotientEquiv g J).support_eq, support_quotient_ideal,
        support_quotient_ideal, PrimeSpectrum.zeroLocus_sup,
        PrimeSpectrum.zeroLocus_sup, hZ]
      exact fun q hq => ⟨hq.2, hq.1⟩
    exact (supportDim_le_of_support_subset hs).trans
      (supportDim_quotient_le_zero_of_length_ne_top _ hfin)
  have hM1 : Module.supportDim R (R ⧸ J) ≤ 1 := by
    refine (Module.supportDim_le_supportDim_quotSMulTop_succ hgm).trans ?_
    calc _ ≤ (0 : WithBot ℕ∞) + 1 := by gcongr
      _ = 1 := by simp
  haveI : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hJP')
  have hmem : (⟨P, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R (R ⧸ J) := by
    rw [support_eq_of_radical J P hJP]; exact fun x hx => hx
  have hne : (⟨P, inferInstance⟩ : PrimeSpectrum R) ≠ IsLocalRing.closedPoint R := fun h =>
    hPm (congrArg PrimeSpectrum.asIdeal h)
  have hS : {q : PrimeSpectrum R | q ∈ Module.support R (R ⧸ J) ∧ q ≠ IsLocalRing.closedPoint R} =
      {⟨P, inferInstance⟩} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hqne⟩
      have hPq : P ≤ q.asIdeal := by
        have := hq; rw [support_eq_of_radical J P hJP] at this; exact this
      by_contra hqP
      have h1 : (⟨P, inferInstance⟩ : PrimeSpectrum R) < q :=
        lt_of_le_of_ne hPq (fun h => hqP h.symm)
      have h2 : q < IsLocalRing.closedPoint R :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal q.isPrime.ne_top) hqne
      have hcl : IsLocalRing.closedPoint R ∈ Module.support R (R ⧸ J) :=
        IsLocalRing.closedPoint_mem_support R _
      let a : Module.support R (R ⧸ J) := ⟨_, hmem⟩
      let b : Module.support R (R ⧸ J) := ⟨q, hq⟩
      let c : Module.support R (R ⧸ J) := ⟨_, hcl⟩
      have hab : a < b := h1
      have hbc : b < c := h2
      let p : LTSeries (Module.support R (R ⧸ J)) :=
        ⟨2, ![a, b, c], fun i => by fin_cases i <;> simpa⟩
      have := Order.LTSeries.length_le_krullDim p
      have hp : p.length = 2 := rfl
      have h3 : (2 : WithBot ℕ∞) ≤ Module.supportDim R (R ⧸ J) := by
        rw [hp] at this; simpa [Module.supportDim] using this
      have := h3.trans hM1
      exact absurd this (by decide)
    · rintro rfl; exact ⟨hmem, hne⟩
  have key := periodicLength_mul_eq_finsum_support (M := R ⧸ J) g hM1 hQ
  rw [periodicLength_mul_eq_length_quotSMulTop g hg, hS, finsum_mem_singleton] at key
  have hL1 : Module.length R (QuotSMulTop g (R ⧸ J)) = Module.length R (R ⧸ (J ⊔ Ideal.span {g})) :=
    ((quotSMulTopQuotientEquiv g J).length_eq).trans (by rw [sup_comm])
  have hord : Ring.ord (R ⧸ P) (Ideal.Quotient.mk P g) = Module.length R (R ⧸ (P ⊔ Ideal.span {g})) := by
    rw [ord_quotient_eq_length, sup_comm]
  have hloc : Module.length (Localization.AtPrime P)
      (LocalizedModule P.primeCompl (R ⧸ J)) = Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) :=
    (localizedQuotientIdealEquiv J P).length_eq
  have hLfin : Module.length R (R ⧸ (J ⊔ Ideal.span {g})) ≠ ⊤ := by
    rw [← hL1]
    exact Module.length_ne_top_iff.mpr (finite_length_of_supportDim_le_zero hQ)
  have hlocfin : Module.length (Localization.AtPrime P)
      (LocalizedModule P.primeCompl (R ⧸ J)) ≠ ⊤ := by
    refine localized_length_ne_top (M := R ⧸ J) ⟨P, inferInstance⟩ ⟨hmem, fun q hq _ => ?_⟩
    rw [support_eq_of_radical J P hJP] at hq
    exact hq
  rw [hL1, hord, hloc] at key
  rw [hloc] at hlocfin
  lift Module.length R (R ⧸ (J ⊔ Ideal.span {g})) to ℕ using hLfin with a ha
  lift Module.length R (R ⧸ (P ⊔ Ideal.span {g})) to ℕ using hfin with b hb
  lift Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) to ℕ using hlocfin
    with c hc
  simp only [ENat.toNat_coe] at key
  rw [← ENat.coe_mul, mul_comm]
  exact_mod_cast key

end

end KLOS.CoreProof
end
