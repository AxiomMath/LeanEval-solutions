module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegree
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Restriction of a power divisor to a curve

If the zero scheme of a section `σ` has support in `closure {g}` and equals the `m`-th power of the
integral component at `g` at regular points, then its restriction to the integral curve
`closure {c}` is the `m`-th power of the restricted component at `g`. This is the scheme-theoretic
counterpart of the multiplicity count `deg (N|_C) = m · #(C ∩ G)` in the curve-side numerical
argument of the KLOS linkage chain.

## Main results
* `KLOS.comap_zeroSchemeOfSection_eq_pow` : the comap of the zero scheme of `σ` to `C` is
  `(G ∩ C)^m`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]


variable (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
  (σ : Γ(N, ⊤)) (g : X) (m : ℕ)

/-- The zero scheme of the restriction of `σ` to `C` is `m` times the scheme-theoretic
intersection `C ∩ G` (stalkwise, using the hypotheses at regular points). -/
theorem comap_zeroSchemeOfSection_eq_pow
    (h1 : ((Stacks.Chow.zeroSchemeOfSection X N σ).support : Set X) ⊆ closure {g})
    (h2 : ∀ z ∈ closure {g}, IsRegPt z →
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N σ) z =
        (IdealSheafData.stalk (Stacks.Chow.integralComponentAt g) z) ^ m)
    (c : X) (hreg : ∀ x ∈ closure {c} ∩ closure {g}, IsRegPt x) :
    (Stacks.Chow.zeroSchemeOfSection X N σ).comap (Stacks.Chow.integralComponentAt c).subschemeι =
      ((Stacks.Chow.integralComponentAt g).comap
        (Stacks.Chow.integralComponentAt c).subschemeι) ^ m := by
  set ι := (Stacks.Chow.integralComponentAt c).subschemeι
  refine IdealSheafData.eq_of_stalk_eq _ _ fun x => ?_
  rw [IdealSheafData.stalk_pow, IdealSheafData.stalk_comap, IdealSheafData.stalk_comap,
    ← Ideal.map_pow]
  have hxc : ι.base x ∈ closure ({c} : Set X) := by
    rw [← Stacks.Chow.coe_support_integralComponentAt,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨x, rfl⟩
  by_cases hxg : ι.base x ∈ closure ({g} : Set X)
  · rw [h2 _ hxg (hreg _ ⟨hxc, hxg⟩)]
  · have hI : IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N σ) (ι.base x) = ⊤ :=
      (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr fun h => hxg (h1 h)
    have hJ : IdealSheafData.stalk (Stacks.Chow.integralComponentAt g) (ι.base x) = ⊤ :=
      (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr fun h => hxg
        (by rwa [← Stacks.Chow.coe_support_integralComponentAt])
    rw [hI, hJ, Ideal.top_pow]

end KLOS

end
