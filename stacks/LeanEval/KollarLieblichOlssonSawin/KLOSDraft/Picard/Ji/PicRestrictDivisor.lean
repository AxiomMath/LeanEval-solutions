module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictBase

set_option maxSynthPendingDepth 3

/-!
# The class of the pullback of a prime divisor of the base (helper for `pic_restrict_ker_torsion`)

Generalisation of `KLOS.Neron.exists_pullback_class_eq_nsmul` from closed points to arbitrary
prime divisors `P` of the base with irreducible preimage `π⁻¹ P`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace KLOS.Neron

universe u

namespace KLOS.Ji

variable {T U : Scheme.{u}}

attribute [local instance] schemePicardGroupAddCommGroup

theorem exists_pullback_class_eq_nsmul' [IsIntegral T] [IsNoetherian T] [IsIntegral U] [IsLocallyNoetherian U]
    (π : T ⟶ U) [Flat π]
    (P : PrimeDivisor U) [hD : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf] (hirr : IsIrreducible (π.base ⁻¹' (P.support : Set U)))
    (hη : (P.support : Set U) ≠ Set.univ) (hθ : π.base (genericPoint T) = genericPoint U)
    (Z : PrimeDivisor T) (hZ : π.base Z.genericPoint ∈ (P.support : Set U)) :
    ∃ m : ℕ, 0 < m ∧
      weilDivisorClassOfPicardClass T
        (Stacks.SheafOfModules.pullbackPicardHom π (Stacks.Divisors.picardClass P.idealSheaf)) =
      m • ((Z.toWeilDivisor : WeilDivisor T) : weilDivisorClassGroup T) := by
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor (P.idealSheaf.comap π) :=
    Stacks.Divisors.isPullbackDefined_of_flat π P.idealSheaf hD
  have h1 : Stacks.SheafOfModules.pullbackPicardHom π (Stacks.Divisors.picardClass P.idealSheaf) =
      Stacks.Divisors.picardClass (P.idealSheaf.comap π) :=
    (pullbackPicardHom_eq_schemePullbackClass π _).trans
      (Stacks.Divisors.schemePullbackClass_picardClass π P.idealSheaf)
  have h2 : weilDivisorClassOfPicardClass T (Stacks.Divisors.picardClass (P.idealSheaf.comap π)) =
      ((effectiveCartierWeilDivisor (P.idealSheaf.comap π) hE : WeilDivisor T) :
        weilDivisorClassGroup T) :=
    (weilDivisorClassOfPicardClass_picardClass T
      (Stacks.Divisors.modulesInvertibleSheaf (P.idealSheaf.comap π))).trans
      (KLOS.Neron.weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf _)
  rw [h1, h2]
  have hsupp : ((P.idealSheaf.comap π).support : Set T) = π.base ⁻¹' (P.support : Set U) := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have hSclosed : IsClosed (π.base ⁻¹' (P.support : Set U)) := by
    have : IsClosed (P.support : Set U) := P.idealSheaf.support.isClosed
    exact this.preimage π.base.hom.continuous
  have hSproper : π.base ⁻¹' (P.support : Set U) ≠ Set.univ := by
    intro h
    have h1 : genericPoint T ∈ π.base ⁻¹' (P.support : Set U) := h ▸ Set.mem_univ _
    have h2 : genericPoint U ∈ (P.support : Set U) := by
      have := h1; rw [Set.mem_preimage, hθ] at this; exact this
    apply hη
    refine Set.eq_univ_of_univ_subset ?_
    rw [← genericPoint_closure (α := U)]
    exact closure_minimal (Set.singleton_subset_iff.mpr h2) P.idealSheaf.support.isClosed
  have hsuppEq : ∀ Z' : PrimeDivisor T, π.base Z'.genericPoint ∈ (P.support : Set U) →
      π.base ⁻¹' (P.support : Set U) = Z'.support := fun Z' hZ' =>
    PrimeDivisor.support_eq_of_isIrreducible Z' hSclosed hirr (subset_refl _) hZ' hSproper
  have key : ∀ Z' : PrimeDivisor T, Z'.genericPoint ∈ (P.idealSheaf.comap π).support → Z' = Z := by
    intro Z' hZ'
    have hZ'' : π.base Z'.genericPoint ∈ (P.support : Set U) := by
      have : Z'.genericPoint ∈ ((P.idealSheaf.comap π).support : Set T) := hZ'
      rw [hsupp] at this
      exact this
    exact PrimeDivisor.eq_of_support_eq ((hsuppEq Z' hZ'').symm.trans (hsuppEq Z hZ))
  have hzE : Z.genericPoint ∈ (P.idealSheaf.comap π).support := by
    have : Z.genericPoint ∈ ((P.idealSheaf.comap π).support : Set T) := by rw [hsupp]; exact hZ
    exact this
  have hm : 0 < (effectiveCartierMultiplicity (P.idealSheaf.comap π) Z).toNat := by
    have hfin := length_quotient_idealSheafStalk_ne_top hE Z
    have hne : IdealSheafData.stalk (P.idealSheaf.comap π) Z.genericPoint ≠ ⊤ :=
      fun h => ((IdealSheafData.stalk_eq_top_iff_notMem_support _ _).1 h) hzE
    have hnt : Nontrivial (T.presheaf.stalk Z.genericPoint ⧸
        IdealSheafData.stalk (P.idealSheaf.comap π) Z.genericPoint) :=
      Ideal.Quotient.nontrivial_iff.2 hne
    have hpos : Module.length (T.presheaf.stalk Z.genericPoint)
        (T.presheaf.stalk Z.genericPoint ⧸
          IdealSheafData.stalk (P.idealSheaf.comap π) Z.genericPoint) ≠ 0 := by
      rw [Ne, Module.length_eq_zero_iff]
      exact not_subsingleton _
    rw [effectiveCartierMultiplicity, Int.toNat_natCast]
    exact Nat.pos_of_ne_zero fun h0 => (ENat.toNat_eq_zero.1 h0).elim hpos hfin
  refine ⟨(effectiveCartierMultiplicity (P.idealSheaf.comap π) Z).toNat, hm, ?_⟩
  have hdiv : effectiveCartierWeilDivisor (P.idealSheaf.comap π) hE =
      (effectiveCartierMultiplicity (P.idealSheaf.comap π) Z).toNat • Z.toWeilDivisor := by
    refine Subtype.ext (funext fun Z' => ?_)
    rw [effectiveCartierWeilDivisor_apply]
    by_cases hZ' : Z' = Z
    · subst hZ'
      simp [PrimeDivisor.toWeilDivisor_val_self, effectiveCartierMultiplicity]
    · simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, PrimeDivisor.toWeilDivisor_val_of_ne hZ',
        smul_zero]
      exact effectiveCartierMultiplicity_eq_zero_of_notMem_support _ _ fun h => hZ' (key Z' h)
  rw [hdiv]
  exact map_nsmul (QuotientAddGroup.mk' (principalWeilDivisors T)) _ _

end KLOS.Ji

end
