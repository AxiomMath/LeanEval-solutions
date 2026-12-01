module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs

set_option maxSynthPendingDepth 3

/-!
# Helper for `K1c`: étaleness descends along a tower of Dedekind domains

If `A ⊆ B ⊆ C` are Dedekind domains, finite over `A`, with `C` étale over `A` and `A` of
characteristic `0`, then `B` is étale over `A`.  Proof: `C/A` unramified ⇔ trivial different ideal;
the different ideal is multiplicative in towers (`differentIdeal_eq_differentIdeal_mul_differentIdeal`).
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors

namespace KLOS.MordellWeil.Weak.Kummer

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem differentIdeal_eq_top_of_formallyUnramified (A C : Type*) [CommRing A] [CommRing C]
    [IsDedekindDomain A] [IsDedekindDomain C] [Algebra A C] [Module.Finite A C]
    [Module.IsTorsionFree A C] [Algebra.IsSeparable (FractionRing A) (FractionRing C)]
    [Algebra.FormallyUnramified A C] : differentIdeal A C = ⊤ := by
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  haveI := hP.isPrime
  have hdvd : P ∣ differentIdeal A C := Ideal.dvd_iff_le.2 hle
  exact (not_dvd_differentIdeal_iff (A := A) (B := C) (P := P)).2
    ((Algebra.formallyUnramified_iff_forall (R := A) (A := C)).1 inferInstance ⟨P, hP.isPrime⟩) hdvd

theorem formallyUnramified_of_differentIdeal_eq_top (A B : Type*) [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
    [Module.IsTorsionFree A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (h : differentIdeal A B = ⊤) : Algebra.FormallyUnramified A B := by
  rw [Algebra.formallyUnramified_iff_forall]
  rintro ⟨q, hq⟩
  haveI := hq
  refine (not_dvd_differentIdeal_iff (A := A) (B := B) (P := q)).1 ?_
  rw [h]
  intro hd
  exact hq.ne_top (top_le_iff.1 (Ideal.dvd_iff_le.1 hd))

theorem etale_of_etale_tower (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C] [CharZero A]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [FaithfulSMul A B] [FaithfulSMul B C] [Module.Finite A C] [Algebra.Etale A C] :
    Algebra.Etale A B := by
  haveI : FaithfulSMul A C := FaithfulSMul.trans A B C
  haveI : Module.IsTorsionFree A B := inferInstance
  haveI : Module.IsTorsionFree A C := inferInstance
  haveI : Module.IsTorsionFree B C := inferInstance
  haveI : IsNoetherianRing A := inferInstance
  haveI : Module.Finite A B :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom A B C).toLinearMap
      (FaithfulSMul.algebraMap_injective B C)
  haveI : Module.Finite B C := Module.Finite.of_restrictScalars_finite A B C
  haveI : FiniteDimensional (FractionRing A) (FractionRing C) := .of_isLocalization A C A⁰
  haveI : FiniteDimensional (FractionRing A) (FractionRing B) := .of_isLocalization A B A⁰
  haveI : Algebra.IsSeparable (FractionRing A) (FractionRing C) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hC : differentIdeal A C = ⊤ := differentIdeal_eq_top_of_formallyUnramified A C
  have htower := differentIdeal_eq_differentIdeal_mul_differentIdeal A B C
  rw [hC] at htower
  have hmap : (differentIdeal A B).map (algebraMap B C) = ⊤ :=
    eq_top_iff.2 (htower.le.trans Ideal.mul_le_right)
  have hB : differentIdeal A B = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨Q', hQ', hover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) Q (by
      rw [(RingHom.ker_eq_bot_iff_eq_zero _).2 fun x hx => ?_]
      · exact bot_le
      · exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective B C)).1 hx)
    have : (differentIdeal A B).map (algebraMap B C) ≤ Q' := by
      rw [Ideal.map_le_iff_le_comap]
      refine hle.trans ?_
      exact hover.ge
    rw [hmap] at this
    exact hQ'.ne_top (top_le_iff.1 this)
  haveI := formallyUnramified_of_differentIdeal_eq_top A B hB
  haveI : Algebra.FiniteType A B := inferInstance
  haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Module.Flat A B := inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

end KLOS.MordellWeil.Weak.Kummer

end
