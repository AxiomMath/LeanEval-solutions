module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClassPullback
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor

set_option maxSynthPendingDepth 3

/-!
# Pulling back a Cartier divisor on a factorial scheme to an integral subscheme (core of 8.4.7 / 8.5.11)

`Y` integral locally noetherian with factorial local rings (e.g. the regular locus of a normal
variety), `g : C ⟶ Y` a closed immersion of an integral (compact) scheme not contained in the
divisors involved.  For `D = Σ_{b ∈ S} n_b [b]` the line bundle `𝒪_Y(D)` (the element `y` of
`Pic Y` with `c₁(y) = [D]`) pulls back to a line bundle on `C` whose `c₁` is the Weil divisor
`Σ_Z (Σ_b n_b i_{Z}(b, C)) [Z]`, with `i` the local intersection multiplicity `intersMult`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

/-- **Core pullback formula.** -/
theorem core_pullback {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [CompactSpace C]
    (g : C ⟶ Y) [IsClosedImmersion g]
    (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ)
    (hS : ∀ b ∈ S, g (genericPoint C) ∉ closure {b.genericPoint}) :
    ∃ y : Y.picardGroup,
      picardToWeilDivisorClassGroup Y y =
        ((∑ b ∈ S, (n b : ℤ) • b.toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) ∧
      ∃ W : WeilDivisor C, (∀ Z : PrimeDivisor C,
          W.val Z = ∑ b ∈ S, (n b : ℤ) *
            ((KLOS.intersMult g Z.genericPoint b.genericPoint).toNat : ℤ)) ∧
        picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom g y) =
          (W : weilDivisorClassGroup C) := by
  classical
  haveI : IsNoetherian C := ⟨⟩
  haveI hE : Stacks.Divisors.IsEffectiveCartierDivisor (∏ b ∈ S, b.idealSheaf ^ n b) :=
    isEffectiveCartierDivisor_prod_idealSheaf hY S n
  haveI hpb : Stacks.Divisors.IsPullbackDefined g (∏ b ∈ S, b.idealSheaf ^ n b) :=
    isPullbackDefined_prod_idealSheaf hY g S n hS
  haveI hEC : Stacks.Divisors.IsEffectiveCartierDivisor
      ((∏ b ∈ S, b.idealSheaf ^ n b).comap g) := hpb
  refine ⟨Stacks.Divisors.picardClass (∏ b ∈ S, b.idealSheaf ^ n b), ?_,
    effectiveCartierWeilDivisor ((∏ b ∈ S, b.idealSheaf ^ n b).comap g) hEC, ?_, ?_⟩
  · exact (weilDivisorClassOfPicardClass_picardClass Y _).trans
      (weilDivisorClass_prod_idealSheaf hY S n)
  · intro Z
    choose f hf using fun b : PrimeDivisor Y =>
      exists_stalk_eq_span_of_isEffectiveCartierDivisor
        (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY b) (g Z.genericPoint)
    rw [effectiveCartierWeilDivisor_apply_of_stalk_eq_span _ hEC Z _
      (stalk_comap_prod_idealSheaf g S n _ f fun b => (hf b).1)]
    have : Ring.KrullDimLE 1 (C.presheaf.stalk Z.genericPoint) :=
      krullDimLE_of_coheight_le (PrimeDivisor.coheight_genericPoint Z).le
    refine (ord_finsetProd_pow_toNat S _ n fun b hb =>
      stalkMap_ne_zero_of_notMem g _ b (hS b hb) _ (hf b).1).trans ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intersMult_eq_ord g _ b _ (hf b).1]
  · rw [pullbackPicardHom_eq_schemePullbackClass, Stacks.Divisors.schemePullbackClass_picardClass]
    exact (weilDivisorClassOfPicardClass_picardClass C _).trans
      (weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf _)

theorem intersMult_pos_Y {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) {C : Scheme.{u}} [IsIntegral C]
    [IsLocallyNoetherian C] (g : C ⟶ Y) [IsClosedImmersion g] (b : PrimeDivisor Y)
    (hb : g (genericPoint C) ∉ closure {b.genericPoint}) (c : C) (hc : Order.coheight c = 1)
    (h : b.genericPoint ⤳ g c) :
    KLOS.intersMult g c b.genericPoint ≠ ⊤ ∧ 1 ≤ (KLOS.intersMult g c b.genericPoint).toNat := by
  obtain ⟨f, hf, -⟩ := exists_stalk_eq_span_of_isEffectiveCartierDivisor
    (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY b) (g c)
  rw [intersMult_eq_ord g c b f hf]
  have : Ring.KrullDimLE 1 (C.presheaf.stalk c) := krullDimLE_of_coheight_le hc.le
  have hnz : (g.stalkMap c).hom f ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_of_ne_zero (stalkMap_ne_zero_of_notMem g c b hb f hf)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  rw [← hk]
  refine ⟨ENat.coe_ne_top k, ?_⟩
  rw [ENat.toNat_coe, Nat.one_le_iff_ne_zero]
  rintro rfl
  have hfu : ¬ IsUnit f := by
    have hmem : f ∈ IdealSheafData.stalk b.idealSheaf (g c) :=
      hf ▸ Ideal.mem_span_singleton_self f
    rw [PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt b h, KLOS.divisorIdealAt,
      Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact fun hu => hmem (hu.map _)
  apply hfu
  rw [← isUnit_map_iff (g.stalkMap c).hom f, ← Ideal.span_singleton_eq_top,
    ← Ideal.Quotient.subsingleton_iff, ← Module.length_eq_zero_iff (R := C.presheaf.stalk c)]
  exact hk.symm

end KLOS.Lsim

end
