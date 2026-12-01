module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Core

set_option maxSynthPendingDepth 3

/-!
# `PicDiv`: pulling back a prime divisor along a dominant morphism of integral schemes

For `g : C ⟶ Y` between integral locally noetherian schemes, `Y` with factorial local rings, and a
prime divisor `b` of `Y` whose generic point is not in the closure of ... i.e. `g(generic C) ∉ b`,
the ideal sheaf of `b` pulls back to an effective Cartier divisor of `C`, whose Weil divisor is
`pullbackDiv`, and `c₁(g^* 𝒪(b)) = [pullbackDiv]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsIntegral C]
  [IsLocallyNoetherian C] [IsNoetherian C]
  (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (g : C ⟶ Y)

include hY in
theorem isEffectiveCartier_comap_prod (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ)
    (hS : ∀ b ∈ S, g (genericPoint C) ∉ closure {b.genericPoint}) :
    Stacks.Divisors.IsEffectiveCartierDivisor ((∏ b ∈ S, b.idealSheaf ^ n b).comap g) := by
  have hpb := isPullbackDefined_prod_idealSheaf hY g S n hS
  exact hpb

include hY in
/-- **`c₁` of the pullback of an effective combination of prime divisors.** -/
theorem c1_pullback_prod (S : Finset (PrimeDivisor Y)) (n : PrimeDivisor Y → ℕ)
    (hS : ∀ b ∈ S, g (genericPoint C) ∉ closure {b.genericPoint}) :
    ∃ y : Y.picardGroup, picardToWeilDivisorClassGroup Y y =
        ((∑ b ∈ S, (n b : ℤ) • b.toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) ∧
      picardToWeilDivisorClassGroup C (Stacks.SheafOfModules.pullbackPicardHom g y) =
        (effectiveCartierWeilDivisor ((∏ b ∈ S, b.idealSheaf ^ n b).comap g)
          (isEffectiveCartier_comap_prod hY g S n hS) : weilDivisorClassGroup C) := by
  classical
  haveI hE : Stacks.Divisors.IsEffectiveCartierDivisor (∏ b ∈ S, b.idealSheaf ^ n b) :=
    isEffectiveCartierDivisor_prod_idealSheaf hY S n
  haveI hpb : Stacks.Divisors.IsPullbackDefined g (∏ b ∈ S, b.idealSheaf ^ n b) :=
    isPullbackDefined_prod_idealSheaf hY g S n hS
  haveI hEC : Stacks.Divisors.IsEffectiveCartierDivisor
      ((∏ b ∈ S, b.idealSheaf ^ n b).comap g) := hpb
  refine ⟨Stacks.Divisors.picardClass (∏ b ∈ S, b.idealSheaf ^ n b), ?_, ?_⟩
  · exact (weilDivisorClassOfPicardClass_picardClass Y _).trans
      (weilDivisorClass_prod_idealSheaf hY S n)
  · rw [pullbackPicardHom_eq_schemePullbackClass, Stacks.Divisors.schemePullbackClass_picardClass]
    exact (weilDivisorClassOfPicardClass_picardClass C _).trans
      (weilDivisorClassOfInvertibleSheaf_modulesInvertibleSheaf _)

end

end KLOS.Lsim

end
