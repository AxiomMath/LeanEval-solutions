module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PowerDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ComapPow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.OfPow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.FinrankPts
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk

set_option maxSynthPendingDepth 3

/-!
# The degree of a section along a curve (book 8.9.5 (2) ⇒ (1))

Let `σ` be a global section of an invertible `N` on `X` whose zero scheme is supported on
`closure {g}` and equals `(I_g)^m` at every regular point of `closure {g}`. If `C = closure {c}`
is a curve with `C ⊄ closure {g}`, `C ∩ closure {g}` consisting of regular points and the scheme
theoretic intersection reduced, then `deg (N|_C) = m · Σ_{z ∈ C ∩ G} [κ(z) : k]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]


/-- **Degree of the restriction of `N` to a curve.** -/
theorem invertibleCurveDegree_eq_of_section
    (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N]
    (σ : Γ(N, ⊤)) (g : X) (m : ℕ) (hm : 1 ≤ m)
    (h1 : ((Stacks.Chow.zeroSchemeOfSection X N σ).support : Set X) ⊆ closure {g})
    (h2 : ∀ z ∈ closure {g}, IsRegPt z →
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N σ) z =
        (IdealSheafData.stalk (Stacks.Chow.integralComponentAt g) z) ^ m)
    (c : X) (hdim : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ 1)
    [IsProper ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f)]
    [SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj N)]
    (hpr : ¬ closure {c} ⊆ closure {g})
    (hreg : ∀ x ∈ closure {c} ∩ closure {g}, IsRegPt x)
    (hred : IsReducedInter c g) :
    invertibleCurveDegree k ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f) hdim
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj N) =
      m * ptsDeg f (closure {c} ∩ closure {g}) := by
  haveI : IsIntegral (Stacks.Chow.integralComponentAt c).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt c
  haveI : IsLocallyNoetherian (Stacks.Chow.integralComponentAt c).subscheme :=
    isLocallyNoetherian_of_isClosedImmersion (Stacks.Chow.integralComponentAt c).subschemeι
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N := ‹_›
  set ι := (Stacks.Chow.integralComponentAt c).subschemeι with hι
  set J := (Stacks.Chow.integralComponentAt g).comap ι with hJ
  have hpow := comap_zeroSchemeOfSection_eq_pow N σ g m h1 h2 c hreg
  have hZ := Stacks.Divisors.zeroScheme_pullback ι N σ
  set M := (Scheme.Modules.pullback ι).obj N
  set τ := AlgebraicGeometry.pullbackGlobalSections ι N σ
  have hZτ : Stacks.Divisors.zeroScheme _ M τ = J ^ m := hZ.trans hpow
  have hτ : τ ≠ 0 := by
    intro h0
    have hbot : Stacks.Divisors.zeroScheme _ M τ = ⊥ := by
      rw [h0]
      ext U : 2
      rw [Stacks.Divisors.zeroScheme_ideal]
      change _ = (⊥ : _root_.Ideal _)
      rw [eq_bot_iff, Ideal.span_le]
      rintro _ ⟨φ, rfl⟩
      simp
    have hc' : c ∈ Set.range ι.base := by
      rw [hι, Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
      exact subset_closure rfl
    obtain ⟨y, hy⟩ := hc'
    have hy' : y ∈ ((Stacks.Divisors.zeroScheme _ M τ).support : Set _) := by
      rw [hbot]; trivial
    rw [hZ, Scheme.IdealSheafData.support_comap] at hy'
    exact hpr (closure_minimal (by simpa [hy] using h1 hy') isClosed_closure)
  set s := (Stacks.NonvanishingSpelling.sectionsEquiv _ M).symm τ with hsdef
  have hev : s.eval (Opposite.op ⊤) = τ := (Stacks.NonvanishingSpelling.sectionsEquiv _ M).apply_symm_apply τ
  have hs : s.eval (Opposite.op ⊤) ≠ 0 := by rw [hev]; exact hτ
  haveI hcart : Stacks.Divisors.IsEffectiveCartierDivisor (J ^ m) := by
    have := Stacks.Divisors.isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero _ M s hs
    rwa [hev, hZτ] at this
  haveI := isEffectiveCartierDivisor_of_pow J m hm
  have hdeg := invertibleCurveDegree_eq_finrank_globalSections_zeroScheme_of_dim_le_one k
    (ι ≫ f) hdim M s hs (J ^ m) (by rw [hev]; exact hZτ)
  have hpd := finrank_globalSections_pow (ι ≫ f) hdim J m
  haveI := isFinite_divisorSubscheme k (ι ≫ f) hdim J
  have hpt := finrank_globalSections_comap_eq_ptsDeg (f := f) g c hred
  rw [hdeg]
  letI := idealSubschemeAlgebra (ι ≫ f) J
  letI := idealSubschemeAlgebra (ι ≫ f) (J ^ m)
  have : Module.finrank k Γ((J ^ m).subscheme, ⊤) = m * ptsDeg f (closure {c} ∩ closure {g}) := by
    rw [← hpt]; exact hpd
  exact_mod_cast this

end KLOS

end
