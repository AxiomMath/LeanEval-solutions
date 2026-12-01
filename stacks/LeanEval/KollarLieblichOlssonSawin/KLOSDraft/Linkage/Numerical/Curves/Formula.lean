module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide
public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic
public import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Unconditional
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafRank

set_option maxSynthPendingDepth 3

/-!
# The degree formula along a divisor `G ~ m' H` (book 8.9.5 (2) ⇒ (1), Gap G3)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **Degree formula.** `m' · deg_L(C) = m · Σ_{z ∈ C ∩ G} [κ(z):k]` for a curve `C` meeting `G`
only in regular points, reducedly, where `L ~ mH` and `G ~ m'H`. -/
theorem cycleDegree_formula (hX : NPVar X k f) (H : CodimOne X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ)
    (hm : 1 ≤ m) (hL : HasDivClass L (m • primeDiv H)) (G : CodimOne X) (m' : ℕ)
    (hG : LinEquiv X (primeDiv G) (m' • primeDiv H)) (c : X) (hc : height c = 1)
    (hpr : ¬ closure {c} ⊆ closure {G.1})
    (hreg : ∀ x ∈ closure {c} ∩ closure {G.1}, IsRegPt x)
    (hred : IsReducedInter c G.1) :
    (m' : ℤ) * cycleDegree k f L c = m * ptsDeg f (closure {c} ∩ closure {G.1}) := by
  obtain ⟨σ, h1, h2⟩ := exists_section_of_linEquiv hX H L m hL G m' hG
  have hdimC : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ 1 := by
    have h := topologicalKrullDim_closure_singleton_eq_height c
    have h2 := Stacks.AlgebraicGeometry.ComponentDegrees.topologicalKrullDim_range_eq
      (Stacks.Chow.integralComponentAt c).subschemeι
    rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt, h,
      hc] at h2
    exact h2.symm.le.trans (by simp)
  haveI : IsProper ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f) := inferInstance
  haveI hLc : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ L
  have hd : (height c).toNat = 1 := by rw [hc]; rfl
  have hcd : cycleDegree k f L c = invertibleCurveDegree k
      ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f) hdimC
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
    have key : ∀ (d : ℕ) (h : topologicalKrullDim (Stacks.Chow.integralComponentAt c).subscheme ≤ d)
        (hd : d = 1), intersectionNumber k f (Stacks.Chow.integralComponentAt c).subschemeι d h
          (fun _ => L) = invertibleCurveDegree k
            ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f) hdimC
            ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj L) := by
      rintro d h rfl
      exact intersectionNumber_one_eq_invertibleCurveDegree k f _ hdimC L
    unfold cycleDegree
    rw [dif_pos (hd ▸ hdimC)]
    exact key _ _ hd
  haveI hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf X.ringCatSheaf.2 L m'
  haveI : SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt c).subscheme.presheaf
      (Stacks.Chow.integralComponentAt c).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt c).subschemeι).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ))) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback _ _
  have hB := invertibleCurveDegree_eq_of_section (f := f)
    (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ))
    σ G.1 m hm h1 h2 c hdimC hpr hreg hred
  have hT := invertibleCurveDegree_pullback_tensorPower (k := k)
    (Stacks.Chow.integralComponentAt c).subschemeι
    ((Stacks.Chow.integralComponentAt c).subschemeι ≫ f) hdimC L (m' : ℤ)
  rw [hcd, ← hT]
  exact hB

end KLOS

end
