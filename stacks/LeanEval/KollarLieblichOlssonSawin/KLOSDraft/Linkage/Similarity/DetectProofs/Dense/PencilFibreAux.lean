module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicV

set_option maxSynthPendingDepth 3

/-!
# The class of an invertible sheaf with a section vanishing along prime divisors

On an integral Noetherian scheme with factorial stalks, an invertible module `M` with a nonzero
global section `t` whose zero scheme is `∏ (D i).idealSheaf ^ n i` has Weil divisor class
`Σ n i [D i]` (`M ≅ 𝒪(Z(t))`).  Used for `PencilData.fibre_class`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]

/-- **Class of an invertible module with a section.**  If the zero scheme of the nonzero section
`t` of the invertible module `M` is `∏ (D i).idealSheaf ^ n i` (distinct prime divisors `D i`) then
`c₁(M) = Σ n i [D i]` in `Cl(Y)`. -/
theorem weilDivisorClass_of_zeroScheme_eq_prod
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    {ι : Type*} [DecidableEq ι] (D : ι → PrimeDivisor Y) (hD : Function.Injective D) (S : Finset ι)
    (n : ι → ℕ) (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (h : Stacks.Divisors.zeroScheme Y M t = ∏ i ∈ S, (D i).idealSheaf ^ n i) :
    weilDivisorClassOfInvertibleSheaf Y M =
      ((∑ i ∈ S, (n i : ℤ) • (D i).toWeilDivisor : WeilDivisor Y) : weilDivisorClassGroup Y) := by
  classical
  have hE := isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := Y) M t ht
  have hreg : ∀ U : Y.Opens, Function.Injective fun r : Γ(Y, U) =>
      r • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t := by
    have hst : (Stacks.Divisors.sectionsOfTop M t).eval (op ⊤) = t :=
      Stacks.Divisors.sectionsOfTop_eval_top M t
    have hne : (Stacks.Divisors.sectionsOfTop M t).eval (op ⊤) ≠ 0 := by rw [hst]; exact ht
    have h := injective_smul_res_of_isRegularSection M (Stacks.Divisors.sectionsOfTop M t)
      (isRegularSection_of_eval_top_ne_zero M (Stacks.Divisors.sectionsOfTop M t) hne)
    rwa [hst] at h
  have e := invertibleSheafIsoZeroScheme M t hreg
  let n' : PrimeDivisor Y → ℕ := Function.extend D n 0
  have hn' : ∀ i, n' (D i) = n i := fun i => hD.extend_apply n 0 i
  have hprod : ∏ i ∈ S, (D i).idealSheaf ^ n i =
      ∏ b ∈ S.image D, b.idealSheaf ^ n' b := by
    rw [Finset.prod_image (fun i _ j _ hij => hD hij)]
    exact Finset.prod_congr rfl fun i _ => by rw [hn']
  have hsum : ∑ i ∈ S, (n i : ℤ) • (D i).toWeilDivisor =
      ∑ b ∈ S.image D, (n' b : ℤ) • b.toWeilDivisor := by
    rw [Finset.sum_image (fun i _ j _ hij => hD hij)]
    exact Finset.sum_congr rfl fun i _ => by rw [hn']
  rw [hsum]
  have hZ : Stacks.Divisors.zeroScheme Y M t = ∏ b ∈ S.image D, b.idealSheaf ^ n' b := h.trans hprod
  have e' : M ≅ Stacks.Divisors.modulesInvertibleSheaf (∏ b ∈ S.image D, b.idealSheaf ^ n' b) := by
    rw [← hZ]; exact e
  letI := isEffectiveCartierDivisor_prod_idealSheaf hY (S.image D) n'
  rw [weilDivisorClassOfInvertibleSheaf_congr M _ e']
  exact weilDivisorClass_prod_idealSheaf hY (S.image D) n'

end KLOS.Lsim.Dense

end
