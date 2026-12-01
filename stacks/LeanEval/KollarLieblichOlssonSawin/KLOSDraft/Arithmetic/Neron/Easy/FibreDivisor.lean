module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.Horizontal
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CanonicalSectionOrder
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective
public import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

set_option maxSynthPendingDepth 3

/-!
# The class of the pullback of a closed point of the base (helper for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Neron

variable {T U : Scheme.{u}}

/-! The following two lemmas are copied from
`StacksDraft/AlgebraicGeometry/Curves/LinearSystemScheme/WeilDivisorClass.lean`
(AxiomMath/stacks-project, same license), to avoid importing that heavy module. -/

section Copied

variable {X : Scheme.{u}}

theorem ord_algebraMap_eq_length_quotient [IsLocallyNoetherian X] [IsIntegral X]
    (Z : PrimeDivisor X) {c : X.presheaf.stalk Z.genericPoint}
    (hc : c ∈ nonZeroDivisors (X.presheaf.stalk Z.genericPoint)) :
    X.ord (algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField c) Z.genericPoint =
      ((Module.length (X.presheaf.stalk Z.genericPoint)
        ((X.presheaf.stalk Z.genericPoint) ⧸ Ideal.span {c})).toNat : ℤ) := by
  have hz : Order.coheight Z.genericPoint = 1 := PrimeDivisor.coheight_genericPoint Z
  have : Ring.KrullDimLE 1 (X.presheaf.stalk Z.genericPoint) :=
    krullDimLE_of_coheight_le hz.le
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hc)
  have hne : algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField c ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  rw [Scheme.ord_eq_iff hz hne]
  show Ring.ordFrac _ _ = _
  rw [Ring.ordFrac_eq_ord _ hc0, Ring.ordMonoidWithZeroHom_eq_coe _ hc hn.symm]
  have hlen : (Module.length (X.presheaf.stalk Z.genericPoint)
      ((X.presheaf.stalk Z.genericPoint) ⧸ Ideal.span {c})).toNat = n := by
    show (Ring.ord (X.presheaf.stalk Z.genericPoint) c).toNat = n
    rw [← hn, ENat.toNat_natCast]
  rw [hlen]

theorem weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf [IsNoetherian X] [IsIntegral X]
    (D : X.IdealSheafData) [hD : Stacks.Divisors.IsEffectiveCartierDivisor D] :
    weilDivisorClassOfInvertibleSheaf X (Stacks.Divisors.modulesInvertibleSheaf D) =
      (effectiveCartierWeilDivisor D hD : weilDivisorClassGroup X) := by
  refine weilDivisorClassOfInvertibleSheaf_eq_of_forall_ord D _ fun Z c hc => ?_
  obtain ⟨g, hg, hgreg⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor hD Z.genericPoint
  have hassoc : Associated c g := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hc, hg]
  have hcreg : c ∈ nonZeroDivisors (X.presheaf.stalk Z.genericPoint) := by
    obtain ⟨u, rfl⟩ := hassoc.symm
    exact mul_mem_nonZeroDivisors.mpr ⟨hgreg, u.isUnit.mem_nonZeroDivisors⟩
  rw [effectiveCartierWeilDivisor_apply_of_stalk_eq_span D hD Z c hc,
    ord_algebraMap_eq_length_quotient Z hcreg]

end Copied

/-- On Picard groups, the pullback homomorphism `pullbackPicardHom` agrees with
`Stacks.Picard.schemePullbackClass`. -/
theorem pullbackPicardHom_eq_schemePullbackClass (f : T ⟶ U) (y : U.picardGroup) :
    Stacks.SheafOfModules.pullbackPicardHom f y = Stacks.Picard.schemePullbackClass f y := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq U.presheaf U.ringCatIsSheaf y
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass f L hL).trans
    (Stacks.Picard.pullbackClass_classOf f.toLRSHom.toShHom L hL).symm

/-- **The pullback of a closed point of the base is a multiple of the vertical prime divisor
over it.** Let `π : T ⟶ U` be flat with `T`, `U` integral and `U` with unique factorization local
rings, `P` a prime divisor of `U` which is a closed point whose fibre `π⁻¹(P)` is irreducible.
Then the Weil divisor class of `π^* 𝒪_U(P)` is a positive multiple of the class of any prime
divisor `Z` of `T` lying over `P`. -/
theorem exists_pullback_class_eq_nsmul [IsIntegral T] [IsNoetherian T] [IsIntegral U] [IsLocallyNoetherian U]
    (π : T ⟶ U) [Flat π]
    (P : PrimeDivisor U) [hD : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf] (hP : (P.support : Set U) = {P.genericPoint})
    (hirr : IsIrreducible (π.base ⁻¹' {P.genericPoint}))
    (hη : P.genericPoint ≠ genericPoint U) (hθ : π.base (genericPoint T) = genericPoint U)
    (Z : PrimeDivisor T) (hZ : π.base Z.genericPoint = P.genericPoint) :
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
      (weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf _)
  rw [h1, h2]
  have hsupp : ((P.idealSheaf.comap π).support : Set T) = π.base ⁻¹' {P.genericPoint} := by
    rw [Scheme.IdealSheafData.support_comap]
    show π.base ⁻¹' ((P.idealSheaf.support : Closeds U) : Set U) = _
    rw [show ((P.idealSheaf.support : Closeds U) : Set U) = {P.genericPoint} from hP]
  have hSclosed : IsClosed (π.base ⁻¹' {P.genericPoint}) := by
    have : IsClosed (P.support : Set U) := P.idealSheaf.support.isClosed
    rw [hP] at this
    exact this.preimage π.base.hom.continuous
  have hSproper : π.base ⁻¹' {P.genericPoint} ≠ Set.univ := by
    intro h
    have : genericPoint T ∈ π.base ⁻¹' {P.genericPoint} := h ▸ Set.mem_univ _
    exact hη ((hθ.symm.trans this).symm)
  have hsuppEq : ∀ Z' : PrimeDivisor T, π.base Z'.genericPoint = P.genericPoint →
      π.base ⁻¹' {P.genericPoint} = Z'.support := fun Z' hZ' =>
    PrimeDivisor.support_eq_of_isIrreducible Z' hSclosed hirr (subset_refl _) hZ' hSproper
  have key : ∀ Z' : PrimeDivisor T, Z'.genericPoint ∈ (P.idealSheaf.comap π).support → Z' = Z := by
    intro Z' hZ'
    have hZ'' : π.base Z'.genericPoint = P.genericPoint := by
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

end KLOS.Neron

end
