module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertDiffFinite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDmChartStd

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Hilbert-set form of `good_points` (auxiliary for `NTDmInduction`)

`good_points` (`NTD.lean`) produces an *infinite* set of good rational points.  Its proof actually
produces a Hilbert set (`neronGood_hilbertSet` over `k₁` + `hilbertSet_restrict`) from which a
finite set is removed.  Here we record this: `IsHilbertSet.diff_finite` and `good_points_hilbert`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {f : k[X]}
  {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

/-- Hilbert-set version of `good_points_of_trace`. -/
theorem good_points_of_trace_hilbert [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hf : f ≠ 0)
    [IsCommMonObj J] [IsAbelianScheme J] (Tr : TraceData f J) (hgen : GenericKernelFinite Tr)
    (hdec : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : Tr.k₁ →ₐ[k] Ω)
      (s : Sec f J Ω), ∃ (x : PtsAt Tr.B ι.toRingHom) (g : Sec f J Tr.k₁),
        s = Tr.τSec Ω ι.toRingHom ι.comp_algebraMap x * SecMap f J ι g) :
    ∃ N : Set k, IsHilbertSet N ∧ ∀ a ∈ N, ∃ ha : f.eval a ≠ 0,
      ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
        ∀ s : Sec f J Ω, Sp f J Ω (algebraMap k Ω a) (isUnit_aeval_algebraMap f a ha) s = 1 →
          IsOfFinOrder s := by
  classical
  obtain ⟨Z, hZ⟩ := finite_kernel_points Tr hf hgen
  haveI : CharZero Tr.k₁ := charZero_of_injective_algebraMap (algebraMap k Tr.k₁).injective
  have hk₁ : Algebra.EssFiniteType ℚ Tr.k₁ := by
    haveI : Algebra.EssFiniteType k Tr.k₁ := inferInstance
    exact Algebra.EssFiniteType.comp ℚ k Tr.k₁
  obtain ⟨H₁, hH₁, hgood⟩ := neronGood_hilbertSet (J := J) Tr.k₁ hk₁ hf
  obtain ⟨H, hH, hHH₁⟩ := hilbertSet_restrict (k := k) (k₁ := Tr.k₁) H₁ hH₁
  have hfin : ((Z : Set k) ∪ {a | f.eval a = 0}).Finite :=
    (Z.finite_toSet).union (Polynomial.finite_setOf_isRoot hf)
  refine ⟨H \ ((Z : Set k) ∪ {a | f.eval a = 0}), hH.diff_finite hfin, ?_⟩
  rintro a ⟨haH, haZ⟩
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, Finset.mem_coe] at haZ
  refine ⟨haZ.2, fun Ω _ _ _ s hs => ?_⟩
  refine torsion_at_point Tr hdec a haZ.2 (fun Ω _ _ _ θ hθ p hp h => hZ a haZ.1 Ω θ hθ p hp h)
    ?_ Ω _ s hs
  intro h s
  exact hgood _ (hHH₁ ⟨a, haH, rfl⟩) h s

/-- **Hilbert-set version of `good_points`.**  There is a Hilbert set `N ⊆ k` of points `a` of the
chart `D(f)` at which the specialization of sections of `J` has torsion kernel over every
algebraically closed `Ω ⊇ k`. -/
theorem good_points_hilbert [CharZero k] (hk : Algebra.EssFiniteType ℚ k) (hf : f ≠ 0)
    [IsCommMonObj J] [IsAbelianScheme J] :
    ∃ N : Set k, IsHilbertSet N ∧ ∀ a ∈ N, ∃ ha : f.eval a ≠ 0,
      ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
        ∀ s : Sec f J Ω, Sp f J Ω (algebraMap k Ω a) (isUnit_aeval_algebraMap f a ha) s = 1 →
          IsOfFinOrder s := by
  obtain ⟨g, hg, Tr, hgen, hdec⟩ := lnt_for_ntd (J := J) hk hf
  have hfg : f * g ≠ 0 := mul_ne_zero hf hg
  haveI : IsCommMonObj (baseChangeOver (resMap (f := f) g) J) := inferInstance
  haveI : IsAbelianScheme (baseChangeOver (resMap (f := f) g) J) :=
    isAbelianScheme_pullback _ J
  obtain ⟨N, hN, hgood⟩ := good_points_of_trace_hilbert hk hfg Tr hgen hdec
  refine ⟨N \ {a | g.eval a = 0}, hN.diff_finite (Polynomial.finite_setOf_isRoot hg), ?_⟩
  rintro a ⟨haN, hga⟩
  have hga : g.eval a ≠ 0 := hga
  obtain ⟨hfa, hJ⟩ := hgood a haN
  have ha : f.eval a ≠ 0 := fun h => hfa (by simp [h])
  refine ⟨ha, fun Ω _ _ _ s hs => ?_⟩
  exact torsion_of_restrict hf g hg a ha hga
    (fun Ω _ _ _ hu s hs => hJ Ω s hs) Ω _ s hs

section Compat

variable {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The chart `Spec k[X]_f ⟶ U` of a `Chart` is *standard*: its composite with `j : U ⟶ ℙ¹` is the
restriction of the standard affine chart `𝔸¹ = D₊(X₀) ⊆ ℙ¹` to the basic open `D(f)`. -/
def ChartCompat {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) : Prop :=
  c.ι ≫ j = Spec.map (CommRingCat.ofHom (chartRho f)) ≫ KLOS.Ji.chart k 1

/-- **Relative Jacobian model over a standard chart.**
`exists_relJacobian_model` (`RelJacobianBC.lean`) with the additional information that the chart is
standard in the sense of `ChartCompat`.  Math: the chart of `exists_chart_of_setting`
(`Neron/Specialization/Jacobian/Chart.lean`) is the preimage in `U` of a basic open `D(f₀)` of
`𝔸¹ = Spec k[X] ⊆ ℙ¹` (via `lineChart`), hence standard; the later steps only shrink the chart
(`exists_spread_away`: `c'.ι = Spec.map g ≫ c.ι`, `D(f') ⊆ D(f)`) so one has to carry along that
`g : k[X]_f → k[X]_f'` is the localization map over `k[X]` (inside `exists_spread_away`/
`exists_relAJ_of_model'`/`exists_relJacobian'` the chart `c'` is produced with `c'.ι = Spec.map g ≫
c.ι` and `g` is a `k[X]`-algebra map because both are localizations of the domain `k[X]` at
powers inside the generic point) and `lineChart` agrees with `KLOS.Ji.chart k 1` up to
`MvPolynomial.uniqueAlgEquiv`. -/
theorem exists_relJacobian_model_standard [CharZero k] [Infinite k] (h : Setting k U T j π) :
    ∃ (f : k[X]) (_ : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c),
      ChartCompat c ∧ Nonempty (∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J) := by
  obtain ⟨f, hf, c, R, hstd, hM⟩ := exists_relJacobian_std h
  exact ⟨f, hf, c, R, hstd.trans (map_alg_lineChart f), ⟨fun _ => hM.some⟩⟩

end Compat

end KLOS.Descent

end
