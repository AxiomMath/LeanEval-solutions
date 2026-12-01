module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinCompletedCap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FibreDivisor
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Reduced

set_option maxSynthPendingDepth 3

/-!
# `EtaClass`: pulling back the class of a prime divisor that meets a curve transversally

If `Y` is locally factorial, `η` a codimension-one point of `Y` and `ψ : C ⟶ Y` a morphism from a
regular integral curve such that the inverse image of the ideal sheaf of the prime divisor `closure η`
is the ideal sheaf of the point `q` of `C`, then any line bundle `y` on `Y` with `c₁ y = [η]` pulls
back to a line bundle with `c₁ (ψ^* y) = [q]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

/-- The prime divisor attached to its own (Cartier) ideal sheaf is itself. -/
theorem primeDivisor_ofEffectiveCartier_idealSheaf {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (P : PrimeDivisor X)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf) :
    @PrimeDivisor.ofEffectiveCartier X _ P.idealSheaf P.integral hE = P := by
  have := P.integral
  refine (eq_ofEffectiveCartier_of_genericPoint_mem hE P ?_).symm
  rw [← Scheme.IdealSheafData.range_subschemeι P.idealSheaf]
  exact ⟨_, rfl⟩

/-- `c₁ O(P) = [P]` for a prime divisor whose ideal sheaf is Cartier. -/
theorem picardToWeil_picardClass_idealSheaf {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (P : PrimeDivisor X)
    (hE : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf) :
    picardToWeilDivisorClassGroup X (@Stacks.Divisors.picardClass X P.idealSheaf hE) =
      ((P.toWeilDivisor : WeilDivisor X) : weilDivisorClassGroup X) := by
  have := P.integral
  refine (weilDivisorClassOfPicardClass_picardClass X
    (Stacks.Divisors.modulesInvertibleSheaf P.idealSheaf)).trans ?_
  refine (weilDivisorClassOfInvertibleSheaf_eq_toWeilDivisor P.idealSheaf).trans ?_
  rw [primeDivisor_ofEffectiveCartier_idealSheaf P hE]

/-- **Transversal pullback of a prime divisor class.**  (Intended proof: `y ≅ O_Y(η)` locally
factorial; locally near `ψ q`, `η` is cut out by one equation `f` with `(f) = I_η`, so the
pullback of the Cartier divisor is cut out by `ψ^♯ f`, which generates the ideal of `q`, i.e. is a
uniformizer at `q`; away from `ψ⁻¹(closure η)` the pullback is trivial.) -/
theorem picard_pullback_eq_ptClass {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    (hY : ∀ x : Y, UniqueFactorizationMonoid (Y.presheaf.stalk x))
    (ψ : C ⟶ Y) (η : CodimOne Y) (q : CodimOne C)
    (h : (codimOneEquivPrimeDivisor Y η).idealSheaf.comap ψ =
      (codimOneEquivPrimeDivisor C q).idealSheaf)
    (y : Y.picardGroup) (hy : picardToWeilDivisorClassGroup Y y = ptClass η) :
    picardToWeilDivisorClassGroup C (pullbackPicardHom ψ y) = ptClass q := by
  set P := codimOneEquivPrimeDivisor Y η with hP
  set Q := codimOneEquivPrimeDivisor C q with hQ
  have := P.integral
  have hcodim : codimension (IrreducibleCloseds.closureSingleton
      (P.idealSheaf.subschemeι (_root_.genericPoint P.idealSheaf.subscheme))) = 1 :=
    P.codimension_one
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor P.idealSheaf :=
    isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid
      P.idealSheaf hcodim (fun x _ => hY x)
  -- the pullback of `P` is defined
  have hpb : Stacks.Divisors.IsPullbackDefined ψ P.idealSheaf := by
    refine Stacks.Divisors.isPullbackDefined_of_notMem_support_of_weaklyAssociated ψ _ hD ?_
    intro x hx hxs
    rw [weaklyAssociatedPointsOfScheme_eq_genericPoints C] at hx
    have hx0 : Order.coheight x = 0 := (Stacks.Chow.mem_genericPoints_iff_coheight_eq_zero x).1 hx
    have hxs' : x ∈ (P.idealSheaf.comap ψ).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp hxs
    rw [h] at hxs'
    have hxs'' : x ∈ closure ({Q.genericPoint} : Set C) := by
      rw [← PrimeDivisor.support_eq_closure_genericPoint Q]; exact hxs'
    have hle : x ≤ q.1 := by
      rw [Scheme.le_iff_specializes]
      have : Q.genericPoint = q.1 := genericPoint_codimOneEquivPrimeDivisor q
      rw [← this]
      exact specializes_iff_mem_closure.mpr hxs''
    have : Order.coheight q.1 = 0 := by
      rw [Order.coheight_eq_zero] at hx0
      exact Order.coheight_eq_zero.mpr fun y hy => (hx0 (hle.trans hy)).trans hle
    exact absurd (q.2.symm.trans this) one_ne_zero
  have hQ' : Stacks.Divisors.IsEffectiveCartierDivisor Q.idealSheaf := by
    have : Stacks.Divisors.IsEffectiveCartierDivisor (P.idealSheaf.comap ψ) := hpb
    rwa [h] at this
  have hinj := (picardToWeilDivisorClassGroup_bijective_of_forall_uniqueFactorizationMonoid
    Y hY).1
  have hy' : y = @Stacks.Divisors.picardClass Y P.idealSheaf hD := by
    refine hinj ?_
    rw [hy, picardToWeil_picardClass_idealSheaf P hD]
    rfl
  have h1 : pullbackPicardHom ψ (@Stacks.Divisors.picardClass Y P.idealSheaf hD) =
      @Stacks.Divisors.picardClass C Q.idealSheaf hQ' := by
    refine ((KLOS.Neron.pullbackPicardHom_eq_schemePullbackClass ψ _).trans
      (@Stacks.Divisors.schemePullbackClass_picardClass _ _ ψ P.idealSheaf hD hpb)).trans ?_
    exact @Stacks.Divisors.picardClass_congr C _ _ h hpb hQ'
  rw [hy', h1, picardToWeil_picardClass_idealSheaf Q hQ']
  rfl

/-- A scheme smooth over a field (in particular a smooth curve over `K`) that is integral is normal
(smooth over a field implies regular implies normal). -/
theorem isNormal_of_smooth_field {C : Scheme.{u}} {K : Type u} [Field K] (f : C ⟶ Spec (.of K))
    [IsIntegral C] (h : Smooth f) : IsNormal C := by
  have := h
  exact isNormal_of_isRegular C (isRegular_of_smooth_over_regular (R := K) f)

end KLOS.Lsim

end
