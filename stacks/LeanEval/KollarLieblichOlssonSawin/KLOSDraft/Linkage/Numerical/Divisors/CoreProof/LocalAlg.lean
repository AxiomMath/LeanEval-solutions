module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.RegularSequence
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalAlg.Main

set_option maxSynthPendingDepth 3

/-!
# Associativity formula for the length of `R/(J, g)` (pure commutative algebra)

Let `(R, 𝔪)` be a Noetherian local ring, `J` an ideal with `√J = P` prime, `P ≠ 𝔪` (so `R/J` is
one-dimensional), and `g ∈ 𝔪` a nonzerodivisor on `R/J`.  Then

  `ℓ(R / (J + (g))) = ℓ_{R_P}(R_P / J R_P) · ℓ(R / (P + (g)))`.

Proof: StacksDraft `periodicLength_mul_eq_length_quotSMulTop` /
`periodicLength_mul_eq_finsum_support` (`StacksDraft.AlgebraicGeometry.Chow.CalculationMultiplicities.Multiplication`)
applied to the module `R/J` and the element `g`: the only non-closed point of `Supp (R/J) = V(P)`
is `P`, its contribution is `ord_{R/P}(g) · ℓ((R/J)_P)` and `ord_{R/P}(g) = ℓ(R/(P + (g)))`
(`ord_quotient_eq_length`).
-/

@[expose] public noncomputable section

namespace KLOS.CoreProof

theorem length_quotient_sup_span_eq_mul {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (J : Ideal R) (g : R) (P : Ideal R) [P.IsPrime] (hJP : J.radical = P)
    (hPm : P ≠ IsLocalRing.maximalIdeal R) (hg : IsSMulRegular (R ⧸ J) g) :
    Module.length R (R ⧸ (J ⊔ Ideal.span {g})) =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) *
      Module.length R (R ⧸ (P ⊔ Ideal.span {g})) :=
  by
  by_cases hu : IsUnit g
  · have : Ideal.span {g} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
    rw [this]
    simp [Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
  have hgm : g ∈ IsLocalRing.maximalIdeal R := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  by_cases hfin : Module.length R (R ⧸ (P ⊔ Ideal.span {g})) = ⊤
  · have hJP' : J ≤ P := hJP ▸ Ideal.le_radical
    have hle : Module.length R (R ⧸ (P ⊔ Ideal.span {g})) ≤
        Module.length R (R ⧸ (J ⊔ Ideal.span {g})) :=
      Module.length_le_of_surjective
        (Submodule.factor (sup_le_sup_right hJP' _)) (Submodule.factor_surjective _)
    have hc : Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) ≠ 0 := by
      have : Nontrivial (Localization.AtPrime P ⧸ J.map (algebraMap R (Localization.AtPrime P))) := by
        rw [Ideal.Quotient.nontrivial_iff]
        intro h
        have := Ideal.map_mono (f := algebraMap R (Localization.AtPrime P)) hJP'
        rw [Localization.AtPrime.map_eq_maximalIdeal, h] at this
        exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp this)
      exact (Module.length_pos).ne'
    rw [hfin, ENat.mul_top hc]
    rw [hfin] at hle
    exact top_le_iff.mp hle
  · exact length_eq_mul_of_finite J g P hJP hPm hg hgm hfin

end KLOS.CoreProof

end
