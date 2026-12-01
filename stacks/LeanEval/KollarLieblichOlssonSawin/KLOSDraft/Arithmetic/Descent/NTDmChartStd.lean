module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart

set_option maxSynthPendingDepth 3

/-!
# The standard chart `Spec k[X] ⟶ ℙ¹` of `Stacks` agrees with `KLOS.Ji.chart k 1`

`Stacks.Curves.InseparableGenus.lineChart k = Spec.map (uniqueAlgEquiv) ≫ KLOS.Ji.chart k 1`
(auxiliary for `NTDmInductionAux`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- The `k`-algebra map `k[x] → k[X]_f`, `x ↦ X`. -/
def chartRho (f : k[X]) : MvPolynomial (Fin 1) k →+* Localization.Away f :=
  (MvPolynomial.aeval (fun _ : Fin 1 => algebraMap k[X] (Localization.Away f) Polynomial.X) :
    MvPolynomial (Fin 1) k →ₐ[k] Localization.Away f).toRingHom

theorem chartRho_eq (f : k[X]) :
    chartRho f = (algebraMap k[X] (Localization.Away f)).comp
      (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simpa [chartRho] using IsScalarTower.algebraMap_apply k k[X] (Localization.Away f) r
  · simp [chartRho, Subsingleton.elim i (0 : Fin 1)]

theorem lineChart_eq_chart (k : Type u) [Field k] :
    Stacks.Curves.InseparableGenus.lineChart k =
      Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toRingHom) ≫
        KLOS.Ji.chart k 1 := by
  unfold Stacks.Curves.InseparableGenus.lineChart Stacks.Curves.InseparableGenus.lineChartIso
    KLOS.Ji.chart Stacks.Curves.InseparableGenus.lineChartRingEquiv KLOS.Ji.chartRingEquiv
  rw [← Category.assoc]
  congr 1
  erw [← Scheme.Spec.map_comp]
  rfl

/-- Standard chart on `D(f)`: `Spec.map alg ≫ lineChart = Spec.map chartRho ≫ chart k 1`. -/
theorem map_alg_lineChart (f : k[X]) :
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f))) ≫
        Stacks.Curves.InseparableGenus.lineChart k =
      Spec.map (CommRingCat.ofHom (chartRho f)) ≫ KLOS.Ji.chart k 1 := by
  rw [lineChart_eq_chart, ← Category.assoc, ← Spec.map_comp, chartRho_eq]
  rfl

end KLOS.Descent

end
