module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH4Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.StalkHeightOnePrime

set_option maxSynthPendingDepth 3

/-!
# `PicH4Stalk`: the stalk of an effective Cartier divisor supported on one prime divisor near `x`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

/-- On an integral locally noetherian scheme with factorial local rings, an effective Cartier divisor
`I` whose only prime divisors through `x` in its support is `Z0` (with `Z0 ⤳ x`) has, at `x`, the
stalk `(stalk of I_{Z0})^m` where `m` is the multiplicity of `I` along `Z0`.
Proof: `I_x = (a)`, `I_{Z0,x} = (e)` is a principal prime ideal; every prime factor `q` of `a`
gives a height-one prime of the stalk, hence (`exists_primeDivisor_stalk_eq_of_height_eq_one`)
a prime divisor `Z` through `x` with `a ∈ I_{Z,x}`, so `Z ∈ supp I`, so `Z = Z0`; hence
`a = e^k * unit` (`exists_eq_pow_mul_unit_of_forall_prime_dvd`); `k = m` by localizing at `Z0`
(`Stacks.Chow.idealStalk_eq_map_stalkSpecializes`, the local ring at `Z0` is a DVR). -/
theorem stalk_eq_pow_of_support_subsingleton {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNoetherian X]
    (hX : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    (I : X.IdealSheafData) (hI : Stacks.Divisors.IsEffectiveCartierDivisor I)
    (Z0 : PrimeDivisor X) (x : X) (hx : Z0.genericPoint ⤳ x)
    (hsupp : ∀ Z : PrimeDivisor X, Z.genericPoint ⤳ x → Z.genericPoint ∈ I.support → Z = Z0) :
    IdealSheafData.stalk I x =
      IdealSheafData.stalk Z0.idealSheaf x ^ (effectiveCartierMultiplicity I Z0).toNat := by
  have hdom : ∀ y : X, IsDomain (X.presheaf.stalk y) := fun y => inferInstance
  haveI := hdom x
  haveI := hX x
  obtain ⟨a, haI, hareg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hI x
  have hZ0 := PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hX Z0
  obtain ⟨e, heI, hereg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hZ0 x
  have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hareg
  have he0 : e ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hereg
  have hZ0x : IdealSheafData.stalk Z0.idealSheaf x =
      KLOS.divisorIdealAt x Z0.genericPoint hx :=
    PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt Z0 hx
  have hprimeI : (Ideal.span {e}).IsPrime := by
    rw [← heI, hZ0x, KLOS.divisorIdealAt]
    exact Ideal.comap_isPrime _ _
  have he : Prime e := (Ideal.span_singleton_prime he0).mp hprimeI
  have hq : ∀ q : X.presheaf.stalk x, Prime q → q ∣ a → e ∣ q := by
    intro q hqp hqa
    have hq0 : q ≠ 0 := hqp.ne_zero
    have hqprime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq0).mpr hqp
    have hht : (Ideal.span {q}).height = 1 :=
      Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hq0) hqp.not_unit
    obtain ⟨Z, hZx, -, hZq, -⟩ := exists_primeDivisor_stalk_eq_of_height_eq_one X x
      (Ideal.span {q}) hht ⊤ trivial
    have hZsupp : Z.genericPoint ∈ I.support := by
      by_contra hn
      have htop := (IdealSheafData.stalk_eq_top_iff_notMem_support I Z.genericPoint).mpr hn
      rw [Stacks.Chow.idealStalk_eq_map_stalkSpecializes I hZx, haI, Ideal.map_span,
        Set.image_singleton, Ideal.span_singleton_eq_top] at htop
      have hamem : a ∈ IdealSheafData.stalk Z.idealSheaf x := by
        rw [hZq]; exact Ideal.mem_span_singleton.mpr hqa
      rw [PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt Z hZx, KLOS.divisorIdealAt,
        Ideal.mem_comap] at hamem
      exact (IsLocalRing.mem_maximalIdeal _).mp hamem htop
    have hZZ := hsupp Z hZx hZsupp
    subst hZZ
    have : q ∈ Ideal.span {e} := by
      rw [← heI, hZq]; exact Ideal.mem_span_singleton_self q
    exact Ideal.mem_span_singleton.mp this
  obtain ⟨k, u, hu, hau⟩ := exists_eq_pow_mul_unit_of_forall_prime_dvd a e ha0 he hq
  have hIx : IdealSheafData.stalk I x = IdealSheafData.stalk Z0.idealSheaf x ^ k := by
    rw [haI, heI, Ideal.span_singleton_pow, hau, Ideal.span_singleton_mul_right_unit hu]
  rw [hIx]
  congr 1
  have : IsNormal X :=
    { stalk_isDomain := fun _ => inferInstance
      stalk_normal := fun y => by have := hX y; infer_instance }
  haveI : IsDiscreteValuationRing (X.presheaf.stalk Z0.genericPoint) :=
    Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk
      (PrimeDivisor.coheight_genericPoint Z0)
  have hloc : IdealSheafData.stalk I Z0.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk Z0.genericPoint) ^ k := by
    rw [Stacks.Chow.idealStalk_eq_map_stalkSpecializes I hx, hIx, Ideal.map_pow,
      ← Stacks.Chow.idealStalk_eq_map_stalkSpecializes Z0.idealSheaf hx,
      PrimeDivisor.stalk_idealSheaf_genericPoint]
  rw [effectiveCartierMultiplicity, hloc, Int.toNat_natCast,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_coe]

end KLOS.Lsim

end
